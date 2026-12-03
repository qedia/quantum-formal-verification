import Qhl.Logic.Syntax.Indexed
import Qhl.Logic.Syntax.Reindex
import Qhl.HSpace.LocalGate

/-! A finite tensor of actual predicate children, with its operator-family
interpretation. This supports product-state invariant bridges without replacing
an entire invariant by a semantic atom. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type*}

private theorem familyUnion_zero (S : Fin 0 → Finset L) :
    (∅ : Finset L) = univ.biUnion S := by simp

private theorem familyUnion_succ {n : Nat} (S : Fin (n + 1) → Finset L) :
    S 0 ∪ univ.biUnion (fun j : Fin n => S j.succ) = univ.biUnion S := by
  ext q
  simp only [mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact ⟨0, h⟩
    · exact ⟨i.succ, h⟩
  · rintro ⟨i, h⟩
    revert h
    refine Fin.cases ?_ ?_ i
    · exact Or.inl
    · intro j hj
      exact Or.inr ⟨j, hj⟩

namespace QuantumPredicate
theorem pull_constant_cast {S T : Finset L} (h : S = T)
    (A : QuantumPredicate σ D (fun _ => S)) {τ : Type*} (f : τ → σ) :
    (cast (congrArg (QuantumPredicate σ D) (funext fun _ => h)) A).pull f =
      cast (congrArg (QuantumPredicate τ D) (funext fun _ => h)) (A.pull f) := by
  subst T
  rfl

noncomputable def finiteTensor : {n : Nat} → (S : Fin n → Finset L) →
    (∀ i, QuantumPredicate σ D (fun _ => S i)) →
    QuantumPredicate σ D (fun _ => univ.biUnion S)
  | 0, S, _ => cast (congrArg (QuantumPredicate σ D)
      (funext fun _ => familyUnion_zero S)) (.neg (.zero (fun _ => ∅)))
  | n + 1, S, A => cast (congrArg (QuantumPredicate σ D)
      (funext fun _ => familyUnion_succ S))
      (.tensor (A 0) (finiteTensor (fun j : Fin n => S j.succ) (fun j => A j.succ)))

@[simp] theorem pull_finiteTensor {n : Nat} (S : Fin n → Finset L)
    (A : ∀ i, QuantumPredicate σ D (fun _ => S i)) {τ : Type*} (f : τ → σ) :
    (finiteTensor S A).pull f = finiteTensor S (fun i => (A i).pull f) := by
  induction n with
  | zero =>
      simp only [finiteTensor]
      rw [pull_constant_cast (familyUnion_zero S)]
      rfl
  | succ n ih =>
      simp only [finiteTensor]
      rw [pull_constant_cast (familyUnion_succ S)]
      simp only [pull, ih]

private theorem operator_cast {S T : Finset L} (h : S = T) (a : EndM D S) :
    cast (congrArg (EndM D) h) a = castF D h h a := by
  subst T
  rfl

theorem eval_finiteTensor {n : Nat} (S : Fin n → Finset L)
    (A : ∀ i, QuantumPredicate σ D (fun _ => S i)) (s : σ) :
    (finiteTensor S A).eval s = tenfFamily D (fun i => (A i).eval s) := by
  induction n with
  | zero =>
    have he := eval_signature_cast (D := D)
      (S := fun _ : σ => (∅ : Finset L)) (T := fun _ => univ.biUnion S)
      (funext fun _ => familyUnion_zero S) (.neg (.zero (fun _ => ∅))) s
    simp only [eval, sub_zero, operator_cast] at he
    exact he.trans (tenfFamily_isEmpty D _ (familyUnion_zero S) (familyUnion_zero S)).symm
  | succ n ih =>
    have he := eval_signature_cast (D := D)
      (S := fun _ : σ => S 0 ∪ univ.biUnion (fun j : Fin n => S j.succ))
      (T := fun _ => univ.biUnion S) (funext fun _ => familyUnion_succ S)
      (.tensor (A 0) (finiteTensor (fun j : Fin n => S j.succ) (fun j => A j.succ))) s
    simp only [eval, ih, operator_cast] at he
    exact he.trans ((operator_cast (familyUnion_succ S) _).trans
      (tenfFamily_succ D (fun i => (A i).eval s) (familyUnion_succ S) (familyUnion_succ S)))

end QuantumPredicate

/-- A family tensor of projectors is the projector of the coherent tensor
vector, including the empty family. This is an operator identity, not a source
program theorem. -/
theorem tenfFamily_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset L} (v : ∀ i, HS D (S i)) :
    tenfFamily D (fun i => outerLM (v i) (v i)) =
      outerLM (tenvFamily D S v) (tenvFamily D S v) := by
  apply linM_ext D
  intro k
  apply PiLp.ext
  intro l
  simp only [tenfFamily_deltav, outerLM_apply, tenvFamily_apply,
    PiLp.smul_apply, smul_eq_mul, inner_deltav_right, star_prod,
    Finset.prod_mul_distrib]

/-- Actual formal-state children yield a coherent product projector. -/
theorem finiteTensor_states {n : Nat} (S : Fin n → Finset L)
    (states : ∀ i, FormalState σ D (fun _ => S i)) (s : σ) :
    (QuantumPredicate.finiteTensor S (fun i => .state (states i))).eval s =
      outerLM (tenvFamily D S (fun i => (states i).eval s))
        (tenvFamily D S (fun i => (states i).eval s)) := by
  rw [QuantumPredicate.eval_finiteTensor]
  exact tenfFamily_outer _

namespace FormalState
/-- A single-cell vector is expressed by an indexed coherent sum of basis kets.
Only the local coefficients are symbol payloads. -/
noncomputable def localVector (q : L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) : FormalState σ D (fun _ => {q}) :=
  indexedSum (fun k s => prodV D (W := {q}) (ψ s) k)
    (fun k : QIdx D {q} => .ket (fun _ => q) (fun _ => k ⟨q, mem_singleton_self q⟩))

@[simp] theorem subst_localVector (q : L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (f : σ → σ) :
    (localVector q ψ).subst f = localVector q (ψ ∘ f) := rfl

@[simp] theorem pull_localVector (q : L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) {τ : Type*} (f : τ → σ) :
    (localVector q ψ).pull f = localVector q (ψ ∘ f) := rfl

private theorem singletonIndex_reconstruct (q : L) (k : QIdx D {q}) :
    singletonIndex q (k ⟨q, mem_singleton_self q⟩) = k := by
  funext i
  obtain ⟨i, hi⟩ := i
  have he : i = q := mem_singleton.mp hi
  subst i
  simp [singletonIndex]

theorem eval_localVector (q : L) (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (localVector q ψ).eval s = prodV D (W := {q}) (ψ s) := by
  simp only [localVector, indexedSum, eval, singletonIndex_reconstruct]
  exact ((Fintype.equivFin (QIdx D {q})).symm.sum_comp
    (fun k => (prodV D (W := {q}) (ψ s)) k • deltav D k)).trans (dec_dv D _).symm

@[simp] theorem exists_localVector (q : L) (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (localVector q ψ).Exists s := by
  simp [localVector, indexedSum, Exists]

theorem defined_localVector (q : L) (ψ : σ → ∀ i, EuclideanSpace ℂ (D i))
    (hψ : ∀ s i, ‖ψ s i‖ = 1) (s : σ) : (localVector q ψ).Defined s := by
  refine ⟨exists_localVector q ψ s, ?_⟩
  rw [eval_localVector, norm_prodV]
  simp [hψ]
end FormalState

namespace QuantumPredicate
theorem defined_finiteTensor {n : Nat} (S : Fin n → Finset L)
    (A : ∀ i, QuantumPredicate σ D (fun _ => S i)) (s : σ)
    (hA : ∀ i, (A i).Defined s) (hS : Pairwise (Function.onFun Disjoint S)) :
    (finiteTensor S A).Defined s := by
  induction n with
  | zero => simp [finiteTensor, Defined]
  | succ n ih =>
    apply (defined_signature_cast (D := D)
      (S := fun _ : σ => S 0 ∪ univ.biUnion (fun j : Fin n => S j.succ))
      (T := fun _ => univ.biUnion S) (funext fun _ => familyUnion_succ S)
      (.tensor (A 0) (finiteTensor (fun j : Fin n => S j.succ) (fun j => A j.succ))) s).mpr
    refine ⟨hA 0, ih _ _ (fun i => hA i.succ)
      (fun i j hij => hS (fun h => hij (Fin.succ_injective n h))), ?_⟩
    rw [Finset.disjoint_left]
    intro q hq hrest
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hrest
    exact (Finset.disjoint_left.mp (hS (show (0 : Fin (n + 1)) ≠ i.succ from fun h => Fin.succ_ne_zero i h.symm))) hq hi
end QuantumPredicate

/-- The real local factors are kept as formal-state children of an indexed
tensor; the empty world uses the empty identity tensor. -/
noncomputable def productFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) :
    QuantumPredicate σ D
      (fun _ => univ.biUnion (fun j : Fin (Fintype.card L) =>
        {((Fintype.equivFin L).symm j)})) :=
  QuantumPredicate.finiteTensor
    (fun j => {((Fintype.equivFin L).symm j)})
    (fun j => .state (FormalState.localVector ((Fintype.equivFin L).symm j) ψ))

end Qhl.Syntax
