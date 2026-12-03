import Qhl.Logic.Syntax.Unitary
import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.Syntax.SubsetProduct
import Qhl.Logic.Source.Initialization
import Qhl.Logic.Source.RulesSoundness

/-! # Initialization for recursive quantum predicates

The reset modifier is the existing Kraus connective with local operators
`|j⟩⟨default|`, in the source predicate orientation `F A F†`. The reference
basis value is the same `Inhabited` value used by the existing reset instruction.
A fixed register covers singleton resets and fixed finite blocks without
introducing a new formula constructor or a new Hoare rule.
-/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {k : ℕ}

namespace KrausOn

/-- The source adjoint reset family on an actual fixed register. -/
noncomputable def initialization (r : Reg L k) :
    KrausOn (D := D) (Fintype.card (QIdx D r.sig)) (fun _ : σT => univ) where
  arity := k
  register := fun _ => r.toFun
  support_le _ := subset_univ _
  op _ j := outerLM (deltav D ((Fintype.equivFin (QIdx D r.sig)).symm j))
    (deltav D (default : QIdx D r.sig))
  bound _ _ := by
    change (∑ j : Fin (Fintype.card (QIdx D r.sig)),
      outerLM (deltav D ((Fintype.equivFin (QIdx D r.sig)).symm j))
        (deltav D (default : QIdx D r.sig)) ∘ₗ
      LinearMap.adjoint (outerLM (deltav D ((Fintype.equivFin (QIdx D r.sig)).symm j))
        (deltav D (default : QIdx D r.sig)))) ≤ (1 : EndM D r.sig)
    have h := initSO_complete (D := D) (S := r.sig)
    rw [← (Fintype.equivFin (QIdx D r.sig)).symm.sum_comp] at h
    simpa only [adjoint_outerLM] using h.le

@[simp] theorem defined_initialization (r : Reg L k) (σ : σT) :
    (initialization (D := D) r).defined σ := r.inj

/-- Each syntax modifier is precisely the adjoint of the program's reset Kraus operator. -/
@[simp] theorem eval_initialization (r : Reg L k) (σ : σT)
    (j : Fin (Fintype.card (QIdx D r.sig))) :
    (initialization (D := D) r).eval σ j =
      LinearMap.adjoint (initKraus D r.sig
        ((Fintype.equivFin (QIdx D r.sig)).symm j)) := by
  simp only [initialization, eval, initKraus, adjoint_liftF, adjoint_outerLM]
  rfl

end KrausOn

namespace QuantumPredicate

/-- Reset precondition as an existing recursive Kraus formula. -/
noncomputable def initializationPre (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) :
    QuantumPredicate σT D (fun _ => univ) :=
  .kraus (KrausOn.initialization r) (fun _ => A)

@[simp] theorem defined_initializationPre (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) (σ : σT) :
    (initializationPre r A).Defined σ ↔ A.Defined σ := by
  simp only [initializationPre, Defined, KrausOn.defined_initialization, true_and,
    forall_const]

/-- The literal adjoint reset sum, without any source derivation dependency. -/
theorem eval_initializationPre (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) (σ : σT) :
    (initializationPre r A).eval σ =
      ∑ j : QIdx D r.sig, LinearMap.adjoint (initKraus D r.sig j) ∘ₗ
        A.eval σ ∘ₗ initKraus D r.sig j := by
  simp only [initializationPre, eval, KrausOn.eval_initialization,
    LinearMap.adjoint_adjoint]
  exact (Fintype.equivFin (QIdx D r.sig)).symm.sum_comp
    (fun j : QIdx D r.sig => LinearMap.adjoint (initKraus D r.sig j) ∘ₗ
      A.eval σ ∘ₗ initKraus D r.sig j)

/-- Exact interpretation of reset, retaining the postformula's domain. -/
theorem toSource_initializationPre (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) (φ : σT → Prop) :
    (initializationPre r A).toSource φ =
      (A.toSource φ).initPreSource (fun _ => r.sig) := by
  classical
  dsimp only [toSource, CQAssertion.initPreSource]
  congr 1
  · funext σ
    exact propext (defined_initializationPre r A σ)
  · apply Assn.ext
    funext σ
    change (if (initializationPre r A).Defined σ then
      liftF D (subset_univ _) ((initializationPre r A).eval σ) else 0) =
      ((A.toSource φ).quantum.initPre (fun _ => r.sig)).op σ
    rw [Assn.initPre_op_eq_sum]
    by_cases hA : A.Defined σ
    · simp only [defined_initializationPre, hA, if_true, liftF_self,
        eval_initializationPre, toSource_op_of_defined A φ σ hA]
    · simp only [defined_initializationPre, hA, if_false, toSource,
        LinearMap.zero_comp, LinearMap.comp_zero, sum_const_zero]

/-- The original source reset axiom at recursively constructed endpoints. -/
theorem initializationDeriv (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) (φ : σT → Prop) :
    TotDerivable ((initializationPre r A).toSource φ)
      (.init (fun _ => r.sig)) (A.toSource φ) := by
  rw [toSource_initializationPre]
  exact TotDerivable.initProg _ _

/-- Validity uses the existing source soundness theorem. -/
theorem initializationSound (r : Reg L k)
    (A : QuantumPredicate σT D (fun _ => univ)) (φ : σT → Prop) :
    validTot ((initializationPre r A).toSource φ).toAssn
      (.init (fun _ => r.sig)) (A.toSource φ).toAssn :=
  (initializationDeriv r A φ).sound

end QuantumPredicate
/-- A fixed finite set has a canonical register enumeration. -/
noncomputable def subsetRegister (S : Finset L) : Reg L (Fintype.card ↥S) :=
  ⟨subsetCell S, subsetCell_injective S⟩

theorem subsetRegister_sig (S : Finset L) : (subsetRegister S).sig = S := by
  ext q
  simpa only [Reg.sig, subsetRegister, mem_image, mem_univ, true_and,
    mem_biUnion, mem_singleton, eq_comm] using
    Iff.of_eq (congrArg (q ∈ ·) (subsetProduct_signature S))

namespace QuantumPredicate
noncomputable abbrev initializationSetPre (S : Finset L)
    (A : QuantumPredicate σT D (fun _ => univ)) :=
  initializationPre (subsetRegister S) A

theorem toSource_initializationSetPre (S : Finset L)
    (A : QuantumPredicate σT D (fun _ => univ)) (φ : σT → Prop) :
    (initializationSetPre S A).toSource φ =
      (A.toSource φ).initPreSource (fun _ => S) := by
  rw [toSource_initializationPre, subsetRegister_sig]

theorem initializationSetDeriv (S : Finset L)
    (A : QuantumPredicate σT D (fun _ => univ)) (φ : σT → Prop) :
    TotDerivable ((initializationSetPre S A).toSource φ)
      (.init (fun _ => S)) (A.toSource φ) := by
  simpa only [subsetRegister_sig] using initializationDeriv (subsetRegister S) A φ
end QuantumPredicate

end Qhl.Syntax
