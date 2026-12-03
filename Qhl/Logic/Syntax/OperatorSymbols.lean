import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.Source.ScalarKraus

/-! Mathematical Kraus symbols with explicit predicate operands. These
constructors package operators, not complete assertions or program proofs. -/
namespace Qhl.Syntax
open Finset
open scoped NNReal ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

private theorem enum_image : univ.image (Fintype.equivFin L).symm = (univ : Finset L) := by
  ext x
  simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨(Fintype.equivFin L) x, (Fintype.equivFin L).symm_apply_apply x⟩

private theorem cast_family_bound {S T : Finset L} (h : S = T) {k : ℕ}
    (F : Fin k → EndM D S) (hF : ∑ i, F i ∘ₗ LinearMap.adjoint (F i) ≤ 1) :
    ∑ i, cast (congrArg (EndM D) h) (F i) ∘ₗ
      LinearMap.adjoint (cast (congrArg (EndM D) h) (F i)) ≤ 1 := by
  subst T
  exact hF

private theorem lift_cast_eq {S T : Finset L} (h : S = T) (hST : S ⊆ T)
    (A : EndM D T) : liftF D hST (cast (congrArg (EndM D) h.symm) A) = A := by
  subst T
  apply liftF_injective D hST
  exact liftF_liftF D _ _ _

namespace KrausOn
noncomputable def ofAmbient {k : ℕ} (F : σ → Fin k → EndM D univ)
    (hF : ∀ s, ∑ i, F s i ∘ₗ LinearMap.adjoint (F s i) ≤ 1) :
    KrausOn (D := D) k (fun _ : σ => univ) where
  arity := Fintype.card L
  register _ := (Fintype.equivFin L).symm
  support_le _ := subset_univ _
  op s i := cast (congrArg (EndM D) enum_image.symm) (F s i)
  bound s _ := cast_family_bound enum_image.symm (F s) (hF s)

@[simp] theorem defined_ofAmbient {k : ℕ} (F : σ → Fin k → EndM D univ)
    (hF : ∀ s, ∑ i, F s i ∘ₗ LinearMap.adjoint (F s i) ≤ 1) (s : σ) :
    (ofAmbient F hF).defined s := (Fintype.equivFin L).symm.injective

@[simp] theorem eval_ofAmbient {k : ℕ} (F : σ → Fin k → EndM D univ)
    (hF : ∀ s, ∑ i, F s i ∘ₗ LinearMap.adjoint (F s i) ≤ 1) (s : σ) (i : Fin k) :
    (ofAmbient F hF).eval s i = F s i :=
  lift_cast_eq enum_image (subset_univ _) (F s i)
end KrausOn

namespace QuantumPredicate
noncomputable def sandwich (T : σ → EndM D univ)
    (hT : ∀ s, T s ∘ₗ LinearMap.adjoint (T s) ≤ 1)
    (A : QuantumPredicate σ D (fun _ => univ)) : QuantumPredicate σ D (fun _ => univ) :=
  .kraus (KrausOn.ofAmbient (fun s (_ : Fin 1) => T s)
    (fun s => by simpa only [Fin.sum_univ_one] using hT s)) (fun _ => A)

@[simp] theorem defined_sandwich (T : σ → EndM D univ)
    (hT : ∀ s, T s ∘ₗ LinearMap.adjoint (T s) ≤ 1)
    (A : QuantumPredicate σ D (fun _ => univ)) (s : σ) :
    (sandwich T hT A).Defined s ↔ A.Defined s := by
  simp only [sandwich, Defined, KrausOn.defined_ofAmbient, forall_const, true_and]

@[simp] theorem eval_sandwich (T : σ → EndM D univ)
    (hT : ∀ s, T s ∘ₗ LinearMap.adjoint (T s) ≤ 1)
    (A : QuantumPredicate σ D (fun _ => univ)) (s : σ) :
    (sandwich T hT A).eval s = T s ∘ₗ A.eval s ∘ₗ LinearMap.adjoint (T s) := by
  simp only [sandwich, eval, KrausOn.eval_ofAmbient, Fin.sum_univ_one]

/-- Transport a projector characterization through a sandwich without exposing
adjoint bookkeeping to the assertion's caller. -/
theorem eval_sandwich_of_eval (T : σ → EndM D univ)
    (hT : ∀ s, T s ∘ₗ LinearMap.adjoint (T s) ≤ 1)
    (A : QuantumPredicate σ D (fun _ => univ)) (s : σ)
    (v : HS D univ) (hA : A.eval s = outerLM v v) :
    (sandwich T hT A).eval s = outerLM (T s v) (T s v) := by
  rw [eval_sandwich, hA]
  simpa only [LinearMap.adjoint_adjoint] using
    adjoint_comp_outerLM_comp (LinearMap.adjoint (T s)) v v

/-- Subprobability combinations retain every formula child, including zero weights. -/
noncomputable def weighted {k : ℕ} (p : σ → Fin k → ℝ≥0)
    (hp : ∀ s, ∑ i, p s i ≤ 1) (A : Fin k → QuantumPredicate σ D (fun _ => univ)) :
    QuantumPredicate σ D (fun _ => univ) :=
  .kraus (KrausOn.ofAmbient (fun s i => CQAssertion.scalarK (p s i))
    (fun s => by
      simpa only [CQAssertion.scalarK_adjoint] using
        CQAssertion.scalarK_bound (D := D) (p s) (hp s))) A

@[simp] theorem defined_weighted {k : ℕ} (p : σ → Fin k → ℝ≥0)
    (hp : ∀ s, ∑ i, p s i ≤ 1) (A : Fin k → QuantumPredicate σ D (fun _ => univ)) (s : σ) :
    (weighted p hp A).Defined s ↔ ∀ i, (A i).Defined s := by
  simp only [weighted, Defined, KrausOn.defined_ofAmbient, true_and]

@[simp] theorem eval_weighted {k : ℕ} (p : σ → Fin k → ℝ≥0)
    (hp : ∀ s, ∑ i, p s i ≤ 1) (A : Fin k → QuantumPredicate σ D (fun _ => univ)) (s : σ) :
    (weighted p hp A).eval s = ∑ i, (p s i : ℂ) • (A i).eval s := by
  simp only [weighted, eval, KrausOn.eval_ofAmbient]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [CQAssertion.scalarK_adjoint] using CQAssertion.scalarK_conj (p s i) ((A i).eval s)
end QuantumPredicate
end Qhl.Syntax
