import Qhl.Examples.BKTransformIntervals
import Qhl.Logic.Syntax.ProductRules

/-! Pure-state BK correctness with the independently specified interval maps. -/
namespace Qhl.BKTransformClosedSource
open Finset BravyiKitaev BKTransform
variable (x : ℕ) (ψ : HS (QubitD (2 ^ x)) univ) (hψ : ‖ψ‖ = 1)

noncomputable def stateAt (ell : ℕ) : HS (QubitD (2 ^ x)) univ :=
  (parityAt x ell : EndM (QubitD (2 ^ x)) univ) ψ

noncomputable def stateMid (ell k : ℕ) : HS (QubitD (2 ^ x)) univ :=
  (parityMid x ell k : EndM (QubitD (2 ^ x)) univ) ψ

include hψ in
theorem norm_stateAt (ell : ℕ) : ‖stateAt x ψ ell‖ = 1 :=
  norm_eq_one_of_isUnitary (parityAt x ell).isUnitary hψ

include hψ in
theorem norm_stateMid (ell k : ℕ) : ‖stateMid x ψ ell k‖ = 1 :=
  norm_eq_one_of_isUnitary (parityMid x ell k).isUnitary hψ

open Syntax
include hψ

theorem levelFormulaDeriv (φ : ClassicalFormula (ℕ × ℕ) (QubitD (2^x)))
    (hφ : ∀ s k, φ.eval ((CounterLens.snd ℕ).set s k) ↔ φ.eval s) :
    TotDerivable (stateAssertion (2^x) (fun s => stateAt x ψ s.1) φ).toSource
      (levelProg x)
      (stateAssertion (2^x) (fun s => stateAt x ψ (s.1+1)) φ).toSource := by
  refine .conseqDomain ?_
    (stateLoop (2^x) (CounterLens.snd ℕ) (fun _ => 2^x) φ hφ (fun _ _ => rfl)
      (fun k s => stateMid x ψ s.1 k) (fun k s => norm_stateMid x ψ hψ s.1 k)
      (fun _ _ _ => rfl) (rung x) ?_ ⟨trivial, trivial⟩) ?_
  · exact stateConsequence _ _ _ _ _
      (fun _ h => h) (fun s _ => by simp only [stateAt, stateMid, parityMid_zero])
  · apply TotDerivable.cond
    · have gate := stateUnitary (2^x) (regE x) (gateE x)
        (fun s => stateMid x ψ s.1 s.2) (fun s => stateMid x ψ s.1 (s.2+1))
        (.and (.and φ (ClassicalFormula.counterBelow (CounterLens.snd ℕ) (fun _ => 2^x)))
          (.boolean (bK x))) (fun s h => by
            have hl : liveG x s.1 s.2 := of_decide_eq_true h.2
            exact ⟨distE_of_live x hl, LinearMap.congr_fun (parityMid_live hl) ψ⟩)
      refine .conseqDomain ?_ gate ?_
      · apply QuantumPredicate.domainEntails_of_eval
        · intro s h
          exact ⟨h.1, h.2⟩
        · intro s h
          exact le_rfl
      · exact QuantumPredicate.domainEntails_of_eval _ _ _ _
          (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ => le_rfl)
    · refine .conseqDomain ?_ (.skip _) (CQAssertion.domainEntails_refl _)
      apply QuantumPredicate.domainEntails_of_eval
      · intro s h
        exact ⟨h.1.1, FormalState.defined_qubitVector _ _
          (fun s : ℕ × ℕ => norm_stateMid x ψ hψ s.1 (s.2+1)) s⟩
      · intro s h
        have hd : ¬ liveG x s.1 s.2 := of_decide_eq_false h.1.2
        simp only [QuantumPredicate.eval_state, FormalState.eval_qubitVector, CounterLens.snd, stateMid, parityMid_dead hd, le_refl]
  · exact stateConsequence _ _ _ _ _
      (fun _ h => h) (fun s _ => by simp only [stateAt, stateMid, parityMid_top])

theorem bkFormulaDeriv :
    TotDerivable (stateAssertion (2^x) (fun _ : ℕ × ℕ => ψ) .truth).toSource (bkProg x)
      (stateAssertion (2^x) (fun _ => (bkUnitary x : EndM (QubitD (2^x)) univ) ψ) .truth).toSource := by
  refine .conseqDomain ?_
    (stateLoop (2^x) (CounterLens.fst ℕ) (fun _ => x) .truth
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (fun k _ => stateAt x ψ k) (fun k _ => norm_stateAt x ψ hψ k)
      (fun _ _ _ => rfl) (levelProg x)
      (levelFormulaDeriv x ψ hψ
        (.and .truth (ClassicalFormula.counterBelow (CounterLens.fst ℕ) (fun _ => x)))
        (fun _ _ => Iff.rfl)) ?_) ?_
  · exact stateConsequence (2^x) (fun _ : ℕ × ℕ => ψ) (fun _ => stateAt x ψ 0) _ _
      (fun _ h => h) (fun _ _ => by simp only [stateAt, parityAt_zero, Module.End.one_apply])
  · simp [levelProg, countedProg, rung, Prog.PreservesParameters, CounterLens.fst, CounterLens.snd]
  · exact stateConsequence _ _ _ _ _ (fun _ h => h) (fun _ _ => by simp only [stateAt, parityAt_top])

theorem bkDeriv :
    TotDerivable
      (CQAssertion.ofAssn (Assn.ofState ψ hψ) (fun _ : ℕ × ℕ => True)) (bkProg x)
      (CQAssertion.ofAssn
        (Assn.ofState ((bkUnitary x : EndM (QubitD (2 ^ x)) univ) ψ)
          (norm_eq_one_of_isUnitary (bkUnitary x).isUnitary hψ)) (fun _ => True)) := by
  have h := bkFormulaDeriv x ψ hψ
  rw [stateAssertion_source _ _ (fun _ => hψ) .truth,
    stateAssertion_source _ _ (fun _ => norm_eq_one_of_isUnitary (bkUnitary x).isUnitary hψ) .truth] at h
  exact h

theorem bkValid : validTot (Assn.ofState ψ hψ) (bkProg x)
    (Assn.ofState ((bkUnitary x : EndM (QubitD (2 ^ x)) univ) ψ)
      (norm_eq_one_of_isUnitary (bkUnitary x).isUnitary hψ)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (bkDeriv x ψ hψ).sound

omit hψ in
theorem basisDeriv (f : Fin (2 ^ x) → Bool) :
    TotDerivable (CQAssertion.ofAssn (Pin x f) (fun _ => True)) (bkProg x)
      (CQAssertion.ofAssn (Qout x f) (fun _ => True)) := by
  refine .conseq (CQAssertion.entails_refl _)
    (bkDeriv x (ψIn x f) (norm_ψIn x f)) ?_
  apply CQAssertion.entails_ofAssn _ _ _ _ (fun _ h => h)
  intro σ _
  simp only [Qout, Assn.ofState_op, bkUnitary_basis]
  exact le_rfl

end Qhl.BKTransformClosedSource

#print axioms Qhl.BKTransformClosedSource.bkDeriv
#print axioms Qhl.BKTransformClosedSource.bkValid
#print axioms Qhl.BKTransformClosedSource.basisDeriv
