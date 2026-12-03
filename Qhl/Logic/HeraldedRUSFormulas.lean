import Qhl.Logic.HeraldedRUS
import Qhl.Logic.Syntax.TwoQubitState
import Qhl.Logic.Syntax.OperatorSymbols
import Qhl.Logic.Syntax.StateRules

/-! Closed RUS predicates: an unconstrained ancilla on retry, a tensor state
on success, and the independent geometric success bound. -/
namespace Qhl.HeraldedRUS
open Finset TwoQubits Syntax
open scoped NNReal
variable {σ : Type*}

/-- The quantum precondition of one attempt, built from the four existing
structural transformers. The closed invariant remains a supplied operand. -/
noncomputable def bodyPreFormula
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (B : QuantumPredicate Store D (fun _ => univ)) :
    QuantumPredicate Store D (fun _ => univ) :=
  (((B.subst incK).measureAllPre rA measA updM).unitaryPre
    (GateOn.ofRegister rAT (gateW W) (fun _ => subset_univ _))).initializationPre regA

/-- Only the supplied operand's mathematical action is needed to interpret
one attempt; no independently authored complete assertion is required. -/
theorem bodyPreFormula_eval
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (B : QuantumPredicate Store D (fun _ => univ)) (A : Assn Store D)
    (he : ∀ s, B.eval s = A.op s) (s : Store) :
    (bodyPreFormula W B).eval s = (bodyBackward W A).op s := by
  simp only [bodyPreFormula, QuantumPredicate.eval_initializationPre,
    QuantumPredicate.eval_unitaryPre, GateOn.eval_ofRegister_univ _ _ s (distAT s),
    QuantumPredicate.eval_measureAllPre _ _ _ _ s (distA s),
    QuantumPredicate.eval_subst, he, bodyBackward, Assn.initPre_op_eq_sum,
    Assn.unitaryPre_op_of_dist _ _ _ (distAT s),
    Assn.measurePre_op_of_dist _ _ _ _ (distA s), Assn.comp_op]

noncomputable abbrev successFormula (V : UnitaryOp 𝕢) (ψ : 𝕢) :
    QuantumPredicate σ D (fun _ => univ) :=
  .state (FormalState.pairState (fun _ => q0) (fun _ => (V : 𝕢 →ₗ[ℂ] 𝕢) ψ))

theorem successFormula_defined (V : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1) (s : σ) :
    (successFormula V ψ).Defined s :=
  FormalState.defined_pairState _ _ (fun _ => norm_q0)
    (fun _ => norm_unitaryOp_apply V hψ) s

theorem successFormula_eval (V : UnitaryOp 𝕢) (ψ : 𝕢) (s : σ) :
    (successFormula V ψ).eval s =
      outerLM (gv q0 ((V : 𝕢 →ₗ[ℂ] 𝕢) ψ)) (gv q0 ((V : 𝕢 →ₗ[ℂ] 𝕢) ψ)) := by
  simp only [QuantumPredicate.eval, FormalState.eval_pairState]

noncomputable def invariantFormula (V : UnitaryOp 𝕢) (ψ : 𝕢) (m : σ → Bool) :
    QuantumPredicate σ D (fun _ => univ) :=
  .sameCond (fun s => m s = true) (.dataState (fun _ => ψ)) (successFormula V ψ)

theorem invariantFormula_defined (V : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)
    (m : σ → Bool) (s : σ) : (invariantFormula V ψ m).Defined s := by
  simp only [invariantFormula, QuantumPredicate.defined_sameCond,
    QuantumPredicate.defined_dataState _ (fun _ => hψ),
    successFormula_defined V ψ hψ, and_true]
  exact Classical.em _

theorem invariantFormula_eval (V : UnitaryOp 𝕢) (ψ : 𝕢) (m : σ → Bool) (s : σ) :
    (invariantFormula V ψ m).eval s = Jop V ψ (m s, 0) := by
  simp only [invariantFormula, QuantumPredicate.eval_sameCond,
    QuantumPredicate.eval_dataState, successFormula_eval, Jop]

noncomputable def probabilityFormula (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (remaining : σ → ℕ) : QuantumPredicate σ D (fun _ => univ) :=
  .weighted (fun s (_ : Fin 1) => (⟨succFloor b (remaining s), succFloor_nonneg hb _⟩ : ℝ≥0))
    (fun s => by
      exact (Fin.sum_univ_one (fun _ : Fin 1 =>
        (⟨succFloor b (remaining s), succFloor_nonneg hb _⟩ : ℝ≥0))).le.trans
          (succFloor_le_one b (remaining s))) (fun _ => .dataState (fun _ => ψ))

theorem probabilityFormula_defined (ψ : 𝕢) (hψ : ‖ψ‖ = 1) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (remaining : σ → ℕ) (s : σ) : (probabilityFormula ψ b hb remaining).Defined s := by
  exact (QuantumPredicate.defined_weighted _ _ _ s).mpr
    (fun _ => QuantumPredicate.defined_dataState _ (fun _ => hψ) s)

theorem probabilityFormula_eval (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (remaining : σ → ℕ) (s : σ) :
    (probabilityFormula ψ b hb remaining).eval s =
      (succFloor b (remaining s) : ℂ) •
        (outerLM (gv q0 ψ) (gv q0 ψ) + outerLM (gv q1 ψ) (gv q1 ψ)) := by
  unfold probabilityFormula
  calc
    _ = ∑ _ : Fin 1, (succFloor b (remaining s) : ℂ) •
        (QuantumPredicate.dataState (fun _ : σ => ψ)).eval s :=
      QuantumPredicate.eval_weighted _ _ _ s
    _ = _ := by rw [Fin.sum_univ_one, QuantumPredicate.eval_dataState]


noncomputable def invariantQFormula (V : UnitaryOp 𝕢) (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (m : σ → Bool) (remaining : σ → ℕ) : QuantumPredicate σ D (fun _ => univ) :=
  .sameCond (fun s => m s = true) (probabilityFormula ψ b hb remaining)
    (successFormula V ψ)

theorem invariantQFormula_defined (V : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)
    (b : ℂ) (hb : ‖b‖ ≤ 1) (m : σ → Bool) (remaining : σ → ℕ) (s : σ) :
    (invariantQFormula V ψ b hb m remaining).Defined s := by
  simp only [invariantQFormula, QuantumPredicate.defined_sameCond,
    probabilityFormula_defined ψ hψ b hb, successFormula_defined V ψ hψ, and_true]
  exact Classical.em _

theorem invariantQFormula_eval (V : UnitaryOp 𝕢) (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (m : σ → Bool) (remaining : σ → ℕ) (s : σ) :
    (invariantQFormula V ψ b hb m remaining).eval s =
      JqOp V ψ b (remaining s) (m s, 0) := by
  simp only [invariantQFormula, QuantumPredicate.eval_sameCond,
    probabilityFormula_eval, successFormula_eval, JqOp, Nat.sub_zero]

end Qhl.HeraldedRUS
