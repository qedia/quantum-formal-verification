import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.Syntax.Register
import Qhl.Logic.Source.RulesSoundness

/-! # The unitary axiom for recursive quantum predicates

The syntax transformer is the existing Kraus constructor with the singleton
modifier `{U†}`. Its interpretation agrees with the existing source transformer,
including its domain, and therefore reuses the encoded unitary axiom unchanged.
-/
namespace Qhl.Syntax.QuantumPredicate
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {S : Signature σT L}

/-- Syntactic unitary precondition, expressed using the source Kraus connective. -/
noncomputable def unitaryPre (G : GateOn (D := D) S)
    (A : QuantumPredicate σT D S) : QuantumPredicate σT D S :=
  .kraus G.preModifier (fun _ => A)

@[simp] theorem defined_unitaryPre (G : GateOn (D := D) S)
    (A : QuantumPredicate σT D S) (σ : σT) :
    (unitaryPre G A).Defined σ ↔ G.defined σ ∧ A.Defined σ := by
  simp only [unitaryPre, Defined, GateOn.defined_preModifier, forall_const]

@[simp] theorem eval_unitaryPre (G : GateOn (D := D) S)
    (A : QuantumPredicate σT D S) (σ : σT) :
    (unitaryPre G A).eval σ = LinearMap.adjoint (G.eval σ) ∘ₗ
      A.eval σ ∘ₗ G.eval σ := by
  simp only [unitaryPre, eval, Fin.sum_univ_one, GateOn.eval_preModifier,
    LinearMap.adjoint_adjoint]

/-- The syntactic precondition substitutes recursively with its gate and child. -/
@[simp] theorem subst_unitaryPre (G : GateOn (D := D) S)
    (A : QuantumPredicate σT D S) (f : σT → σT) :
    (unitaryPre G A).subst f = unitaryPre (G.subst f) (A.subst f) := rfl

theorem liftF_self (A : EndM D (univ : Finset L)) :
    liftF D (subset_univ _) A = A := by
  apply liftF_injective D (subset_univ (univ : Finset L))
  exact liftF_liftF D _ _ A

/-- The recursive transformer has exactly the existing source semantics.
Undefined formula branches remain undefined and their totalized effect is zero. -/
theorem toSource_unitaryPre (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) {k : ℕ} (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) :
    (unitaryPre (GateOn.ofRegister r U (fun _ => subset_univ _)) A).toSource φ =
      (A.toSource φ).unitaryPreSource r U := by
  classical
  dsimp only [toSource, CQAssertion.unitaryPreSource]
  congr 1
  · funext σ
    exact propext (by simp only [defined_unitaryPre, GateOn.defined_ofRegister])
  · apply Assn.ext
    funext σ
    change (if (unitaryPre (GateOn.ofRegister r U (fun _ => subset_univ _)) A).Defined σ
      then liftF D (subset_univ _) ((unitaryPre (GateOn.ofRegister r U
        (fun _ => subset_univ _)) A).eval σ) else 0) =
      ((A.toSource φ).quantum.unitaryPre r U).op σ
    by_cases hr : Function.Injective (r σ)
    · rw [Assn.unitaryPre_op_of_dist _ _ _ hr]
      by_cases hA : A.Defined σ
      · simp only [defined_unitaryPre, GateOn.defined_ofRegister, hr, hA,
          and_self, if_true, eval_unitaryPre, GateOn.eval_ofRegister_univ r U σ hr,
          toSource_op_of_defined A φ σ hA, liftF_self]
      · simp only [defined_unitaryPre, GateOn.defined_ofRegister, hr, hA,
          and_false, if_false, toSource, LinearMap.zero_comp, LinearMap.comp_zero]
    · rw [Assn.unitaryPre_op_of_not_dist _ _ _ hr]
      simp only [defined_unitaryPre, GateOn.defined_ofRegister, hr, false_and, if_false]

/-- The existing source unitary axiom, with recursive syntax at its endpoints. -/
theorem unitaryDeriv (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) {k : ℕ} (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) :
    TotDerivable
      ((unitaryPre (GateOn.ofRegister r U (fun _ => subset_univ _)) A).toSource φ)
      (.unitary k r U) (A.toSource φ) := by
  rw [toSource_unitaryPre]
  exact TotDerivable.unitary r U (A.toSource φ)

/-- Semantic validity follows from the existing source soundness theorem. -/
theorem unitarySound (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) {k : ℕ} (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) :
    validTot
      ((unitaryPre (GateOn.ofRegister r U (fun _ => subset_univ _)) A).toSource φ).toAssn
      (.unitary k r U) (A.toSource φ).toAssn :=
  (unitaryDeriv A φ r U).sound

end Qhl.Syntax.QuantumPredicate
