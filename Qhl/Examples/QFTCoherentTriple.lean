import Qhl.Examples.QFTProgramData
import Qhl.Examples.QFTCoherentFormulas

/-! Arbitrary-input QFT from closed coherent sums of tensor profiles.
The three counted loops use recursive formula operands and the common source
rules. Mathematics supplies normalization and phase-exact local gate identities. -/
namespace Qhl.QFTCoherentSource
open Finset QFTTriple QFTCoherentProfile Syntax
variable (n : ℕ) [NeZero n]
variable (ψ : HS (QubitD n) univ) (hψ : ‖ψ‖ = 1)
include hψ

/-- Complete assertions for the closed coherent profiles at the proof cuts. -/
noncomputable abbrev stageAssertion (k : ℕ × ℕ → ℕ)
    (φ : ClassicalFormula (ℕ × ℕ) (QubitD n)) : AssertionFormula (ℕ × ℕ) (QubitD n) :=
  ⟨φ, fun _ => univ, stageFormula n ψ k⟩

noncomputable abbrev ladderAssertion (k j : ℕ × ℕ → ℕ)
    (φ : ClassicalFormula (ℕ × ℕ) (QubitD n)) : AssertionFormula (ℕ × ℕ) (QubitD n) :=
  ⟨φ, fun _ => univ, ladderFormula n ψ k j⟩

noncomputable abbrev reversalAssertion (k : ℕ × ℕ → ℕ)
    (φ : ClassicalFormula (ℕ × ℕ) (QubitD n)) : AssertionFormula (ℕ × ℕ) (QubitD n) :=
  ⟨φ, fun _ => univ, reversalFormula n ψ k⟩

/-- The active outer-loop condition keeps its counter argument explicit. -/
abbrev stageGuard : ClassicalFormula (ℕ × ℕ) (QubitD n) :=
  .and .truth (ClassicalFormula.counterBelow (CounterLens.fst ℕ) (fun _ => n))

theorem qftSubFormulaDeriv {φ : ClassicalFormula (ℕ × ℕ) (QubitD n)}
    (hφ : ∀ σ v, φ.eval ((CounterLens.snd ℕ).set σ v) ↔ φ.eval σ)
    (hk : ∀ σ, φ.eval σ → σ.1 < n) :
    TotDerivable (ladderAssertion n ψ Prod.fst (fun _ => 0) φ).toSource
      (qftSub n) (stageAssertion n ψ (fun σ => σ.1+1) φ).toSource := by
  have hstep : TotDerivable
      (ladderAssertion n ψ Prod.fst Prod.snd
        (.and φ (ClassicalFormula.counterBelow (CounterLens.snd ℕ) (fun s => n-1-s.1)))).toSource
      (.unitary 2 (ladReg n) (ladGate n))
      (ladderAssertion n ψ Prod.fst (fun s => s.2+1)
        (.and φ (ClassicalFormula.counterBelow (CounterLens.snd ℕ) (fun s => n-1-s.1)))).toSource := by
    apply QuantumPredicate.unitary_stateFormula (ladReg n) (ladGate n) _ _
      (.and φ (ClassicalFormula.counterBelow (CounterLens.snd ℕ) (fun s => n-1-s.1)))
      (fun σ hσ => by
        exact (Reg.pair _ _ (ctrl_ne_tgt n (hk σ hσ.1) hσ.2)).inj)
    intro σ hσ
    simp only [FormalState.eval_productSum]
    have hne := ctrl_ne_tgt n (hk σ hσ.1) hσ.2
    rw [show ladGate n σ = pairGate (ctrl n σ) (tgt n σ) hne
        (cphase (2 * Real.pi / 2 ^ (σ.2 + 2))) from by
      simp only [ladGate]; rw [dif_pos hne]]
    exact ladder_step n ψ (hk σ hσ.1) hσ.2 hne
  have hloop := QuantumPredicate.countedClosedVar (CounterLens.snd ℕ)
    (fun σ => n-1-σ.1) φ (ladderFormula n ψ Prod.fst)
    (ladderFormula_defined n ψ hψ _)
    (hpres := by intros; simp only [profileFormula_eval]; rfl)
    (BODY := .unitary 2 (ladReg n) (ladGate n)) (hφ := hφ)
    (hN := fun _ _ => rfl) (hbody := hstep) (hrank := by trivial)
  refine .conseqDomain (CQAssertion.domainEntails_refl _) hloop ?_
  apply QuantumPredicate.state_domainEntails
  · exact fun s h => h.1
  · exact fun _ _ _ => FormalState.exists_productSum _ _ _ _
  · intro s h
    simp only [FormalState.eval_productSum]
    exact ladder_full n ψ (hk s h.1)

theorem qftIterFormulaDeriv :
    TotDerivable (stageAssertion n ψ (fun _ => 0) .truth).toSource
      (qftIter n) (stageAssertion n ψ (fun _ => n) .truth).toSource := by
  have hloop := QuantumPredicate.countedClosed (CounterLens.fst ℕ) n .truth
    (stageFormula n ψ) (by intros; simp only [profileFormula_eval])
    ((Prog.unitary 1 (hReg n) (hGate n)).seq (qftSub n)) (fun _ _ => Iff.rfl) (by
      refine .seq ?_ (qftSubFormulaDeriv n ψ hψ
        (φ := stageGuard n) (fun _ _ => Iff.rfl) (fun _ h => h.2))
      apply QuantumPredicate.unitary_stateFormula (hReg n) (hGate n) _ _
          (stageGuard n) (fun _ _ => (Reg.single _).inj)
      intro σ hσ
      simp only [FormalState.eval_productSum]
      exact hadamard_step n ψ hσ.2)
    (by simp [Prog.PreservesParameters, qftSub, countedProg, CounterLens.fst, CounterLens.snd])
    (stageFormula_defined n ψ hψ)
  exact .conseqDomain (CQAssertion.domainEntails_refl _) hloop
    (QuantumPredicate.state_domainEntails _ _ _ _ (fun _ _ => trivial)
      (fun _ _ h => h) (fun _ _ => rfl))

theorem revCircFormulaDeriv :
    TotDerivable (reversalAssertion n ψ (fun _ => 0) .truth).toSource
      (revCirc n) (reversalAssertion n ψ (fun _ => n/2) .truth).toSource := by
  have hloop := QuantumPredicate.countedClosed (CounterLens.fst ℕ) (n/2) .truth
    (reversalFormula n ψ) (by intros; simp only [profileFormula_eval])
    (.unitary 2 (swapReg n) (swapGate n)) (fun _ _ => Iff.rfl) (by
    apply QuantumPredicate.unitary_stateFormula
      (swapReg n) (swapGate n) _ _
      (.and .truth (ClassicalFormula.counterBelow (CounterLens.fst ℕ) (fun _ => n/2)))
      (fun σ hσ => by
        exact (Reg.pair _ _ (ctrl_ne_mir n (σ := σ) hσ.2)).inj)
    intro σ hσ
    simp only [FormalState.eval_productSum]
    have hne := ctrl_ne_mir n (σ := σ) hσ.2
    rw [show swapGate n σ = pairGate (ctrl n σ) (mir n σ) hne SWAP from by
      simp only [swapGate]; rw [dif_pos hne]]
    exact reversal_step n ψ hσ.2 hne) (by trivial)
    (reversalFormula_defined n ψ hψ)
  exact .conseqDomain (CQAssertion.domainEntails_refl _) hloop
    (QuantumPredicate.state_domainEntails _ _ _ _ (fun _ _ => trivial)
      (fun _ _ h => h) (fun _ _ => rfl))

/-- The literal circuit, retaining the arbitrary input's coherent coefficients. -/
theorem qftFormulaDeriv :
    TotDerivable (stageAssertion n ψ (fun _ => 0) .truth).toSource
      (qftCir n) (reversalAssertion n ψ (fun _ => n/2) .truth).toSource := by
  refine .seq (qftIterFormulaDeriv n ψ hψ)
    (.conseqDomain ?_ (revCircFormulaDeriv n ψ hψ) (CQAssertion.domainEntails_refl _))
  apply QuantumPredicate.state_domainEntails
  · exact fun _ _ => trivial
  · exact fun _ _ _ => FormalState.exists_productSum _ _ _ _
  · intro s _
    simp only [FormalState.eval_productSum]
    exact stage_full_eq_reversal_zero n ψ

/-- Public contracts use independent vector operands; the target is the Fourier
operator, not the emitted gate product. The common provider makes calls compose. -/
noncomputable def inputAssertion : AssertionFormula (ℕ × ℕ) (QubitD n) :=
  ⟨.truth, fun _ => univ, .state (FormalState.qubitVector n (fun _ => ψ))⟩

noncomputable abbrev outputAssertion : AssertionFormula (ℕ × ℕ) (QubitD n) :=
  inputAssertion n ((qftOp n : EndM (QubitD n) univ) ψ)

/-- Closed coherent profiles establish the public contract by consequence. -/
theorem qftContractDeriv :
    TotDerivable (inputAssertion n ψ).toSource (qftCir n)
      (outputAssertion n ψ).toSource := by
  refine .conseqDomain ?_ (qftFormulaDeriv n ψ hψ) ?_
  · apply QuantumPredicate.state_domainEntails
    · exact fun _ _ => trivial
    · exact fun _ _ _ => FormalState.exists_productSum _ _ _ _
    · intro s _
      simp only [FormalState.eval_productSum, FormalState.eval_qubitVector]
      exact (stage_zero n ψ).symm
  · apply QuantumPredicate.state_domainEntails
    · exact fun _ _ => trivial
    · exact fun _ _ _ => FormalState.exists_qubitVector _ _ _
    · intro s _
      simp only [FormalState.eval_productSum, FormalState.eval_qubitVector]
      exact reversal_full n ψ

/-- Semantic characterization of the canonical vector contract. -/
theorem inputAssertion_source :
    (inputAssertion n ψ).toSource =
      CQAssertion.ofAssn (Assn.ofState ψ hψ) (fun _ => True) :=
  QuantumPredicate.toSource_eq_of_eval _
    (FormalState.defined_qubitVector n _ (fun _ => hψ)) _
    (fun s => by
      change outerLM ((FormalState.qubitVector n (fun _ : ℕ × ℕ => ψ)).eval s)
        ((FormalState.qubitVector n (fun _ : ℕ × ℕ => ψ)).eval s) = outerLM ψ ψ
      rw [FormalState.eval_qubitVector]) _

/-- Interpretation recovers the independently specified Fourier target. -/
theorem qftDeriv :
    TotDerivable
      (CQAssertion.ofAssn (Assn.ofState ψ hψ) (fun _ : ℕ × ℕ => True)) (qftCir n)
      (CQAssertion.ofAssn
        (Assn.ofState ((qftOp n : EndM (QubitD n) univ) ψ)
          (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) (fun _ => True)) := by
  have h := qftContractDeriv n ψ hψ
  rw [inputAssertion_source n ψ hψ,
    inputAssertion_source n _ (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)] at h
  exact h

theorem qftValid : validTot (Assn.ofState ψ hψ) (qftCir n)
    (Assn.ofState ((qftOp n : EndM (QubitD n) univ) ψ)
      (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qftDeriv n ψ hψ).sound

end Qhl.QFTCoherentSource

#print axioms Qhl.QFTCoherentSource.qftFormulaDeriv
#print axioms Qhl.QFTCoherentSource.qftContractDeriv
#print axioms Qhl.QFTCoherentSource.qftDeriv
#print axioms Qhl.QFTCoherentSource.qftValid
