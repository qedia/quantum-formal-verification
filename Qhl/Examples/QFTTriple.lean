import Qhl.Examples.QFTCoherentTriple

/-! Basis specialization of the canonical coherent QFT proof. -/
namespace Qhl.QFTSource
open Finset QFTTriple
variable (n : ℕ) [NeZero n] (x : Fin n → Bool)

noncomputable def inputAssn : Assn (ℕ × ℕ) (QubitD n) :=
  Assn.ofState (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))
    (norm_prodV_eq_one _ fun _ => norm_qbit _)
noncomputable def outputAssn : Assn (ℕ × ℕ) (QubitD n) :=
  Assn.ofState (fourierState n x) (norm_fourierState n x)


/-- Basis calls specialize the same complete arbitrary-input contracts. -/
noncomputable abbrev inputAssertion := QFTCoherentSource.inputAssertion n
  (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))
noncomputable abbrev outputAssertion := QFTCoherentSource.outputAssertion n
  (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))

theorem qftFormulaDeriv : TotDerivable (inputAssertion n x).toSource
    (qftCir n) (outputAssertion n x).toSource :=
  QFTCoherentSource.qftContractDeriv n _ (norm_prodV_eq_one _ fun _ => norm_qbit _)

/-- A ladder preserves any classical predicate insensitive to its rung counter.
The identity quantum assertion makes this independent of the quantum input. -/
theorem qftSub_preserves {φ : ℕ × ℕ → Prop}
    (hφ : ∀ σ v, φ ((CounterLens.snd ℕ).set σ v) ↔ φ σ)
    (hk : ∀ σ, φ σ → σ.1 < n) :
    TotDerivable (CQAssertion.ofAssn (Assn.one : Assn (ℕ × ℕ) (QubitD n)) φ) (qftSub n)
      (CQAssertion.identity φ) := by
  refine TotDerivable.countedIdentity (CounterLens.snd ℕ) (fun σ => n - 1 - σ.1)
    φ hφ (fun _ _ => rfl) _ ?_ ?_
  · exact TotDerivable.unitary_identity (ladReg n) (ladGate n) _ fun σ hσ =>
      (Reg.pair _ _ (QFTTriple.ctrl_ne_tgt n (σ := σ) (hk σ hσ.1) hσ.2)).inj
  · trivial


theorem qftDeriv : TotDerivable
    (CQAssertion.ofAssn (inputAssn n x) (fun _ => True)) (qftCir n)
    (CQAssertion.ofAssn (outputAssn n x) (fun _ => True)) := by
  have h := QFTCoherentSource.qftDeriv n
    (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))
    (norm_prodV_eq_one _ fun _ => norm_qbit _)
  simpa only [inputAssn, outputAssn, prodV_qbit_eq_deltav, qftOp_deltav] using h


theorem qftValid : validTot (inputAssn n x) (qftCir n) (outputAssn n x) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qftDeriv n x).sound

end Qhl.QFTSource



#print axioms Qhl.QFTSource.qftDeriv
