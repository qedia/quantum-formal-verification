import Qhl.Logic.Syntax.ProductRules
import Qhl.Examples.QFTTriple
import Qhl.Program.StoreLens
import Qhl.Examples.QFTComplete
import Qhl.Examples.QFTUniform
import Qhl.Logic.Subroutine
import Qhl.Logic.StateApproximation
import Qhl.Logic.Source.ReadOnly

/-! # QFT with a read-only classical input array

The quantum width `n ≥ 1` is fixed externally. The classical store contains
both loop counters and an input bit array `x : Fin n → Bool`. The circuit
preserves that array, and its endpoint predicates read it from the store.
All loops are literal counted `while` programs, and all derivations use the
source counted-loop rules with joint preservation and rank decrease.
The original two-counter QFT remains available unchanged.
-/

namespace Qhl.QFTClassicalTriple
open Finset
open scoped ComplexInnerProductSpace

/-- Mutable stage/rung counters, paired with the read-only input array. -/
abbrev Store (n : ℕ) := (ℕ × ℕ) × (Fin n → Bool)

variable (n : ℕ) [NeZero n]

/-- The stage counter does not overwrite the stored input. -/
def stageCounter : CounterLens (Store n) := CounterLens.pullbackFst (CounterLens.fst ℕ)
/-- The rung counter does not overwrite the stored input. -/
def rungCounter : CounterLens (Store n) := CounterLens.pullbackFst (CounterLens.snd ℕ)

omit [NeZero n] in
@[simp] theorem stageCounter_set_input (σ : Store n) (v : ℕ) :
    ((stageCounter n).set σ v).2 = σ.2 := rfl
omit [NeZero n] in
@[simp] theorem rungCounter_set_input (σ : Store n) (v : ℕ) :
    ((rungCounter n).set σ v).2 = σ.2 := rfl

/-- Register and gate expressions read the current counters. -/
def hReg : RegExpr (Store n) (QubitL n) 1 := fun σ => QFTTriple.hReg n σ.1
noncomputable def hGate (σ : Store n) : UnitaryOp (TSpace (QubitD n) (hReg n σ)) :=
  QFTTriple.hGate n σ.1
def ladReg : RegExpr (Store n) (QubitL n) 2 := fun σ => QFTTriple.ladReg n σ.1
noncomputable def ladGate (σ : Store n) : UnitaryOp (TSpace (QubitD n) (ladReg n σ)) :=
  QFTTriple.ladGate n σ.1
def swapReg : RegExpr (Store n) (QubitL n) 2 := fun σ => QFTTriple.swapReg n σ.1
noncomputable def swapGate (σ : Store n) : UnitaryOp (TSpace (QubitD n) (swapReg n σ)) :=
  QFTTriple.swapGate n σ.1

noncomputable def qftSub : Prog (Store n) (QubitD n) :=
  countedProg (rungCounter n) (fun σ => n - 1 - σ.1.1)
    (.unitary 2 (ladReg n) (ladGate n))
noncomputable def qftIter : Prog (Store n) (QubitD n) :=
  countedProg (stageCounter n) (fun _ => n)
    ((Prog.unitary 1 (hReg n) (hGate n)).seq (qftSub n))
noncomputable def revCirc : Prog (Store n) (QubitD n) :=
  countedProg (stageCounter n) (fun _ => n / 2)
    (.unitary 2 (swapReg n) (swapGate n))
noncomputable def qftCir : Prog (Store n) (QubitD n) := (qftIter n).seq (revCirc n)

/-- Erasing the read-only component gives exactly the old program's store
transport, constructor for constructor. -/
theorem qftCir_eq_mapStore :
    qftCir n = (QFTTriple.qftCir n).mapStore StoreLens.fst := rfl

/-- Every classical update preserves the stored array, independently of any
quantum assertion or initial state. -/
theorem qftCir_preserves_input : (qftCir n).Preserves (fun σ => σ.2) := by
  simp [qftCir, qftIter, qftSub, revCirc, countedProg, Prog.Preserves,
    stageCounter, rungCounter, CounterLens.pullbackFst, CounterLens.pullback,
    StoreLens.fst, CounterLens.fst, CounterLens.snd]

noncomputable def basisState (σ : Store n) :=
  prodV (QubitD n) (W := (univ : Finset (QubitL n))) (fun i => qbit (σ.2 i))
omit [NeZero n] in
theorem norm_basisState (σ : Store n) : ‖basisState n σ‖ = 1 :=
  norm_prodV_eq_one _ fun _ => norm_qbit _

/-- Complete public endpoint formulas read the stored input array.
The inverse QFT reuses these same operands in reverse order. -/
noncomputable abbrev inputAssertion
    (φ : Syntax.ClassicalFormula (Store n) (QubitD n)) :
    Syntax.AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, Syntax.ambientProductFormula (fun s => fun i => qbit (s.2 i))⟩

noncomputable abbrev outputAssertion
    (φ : Syntax.ClassicalFormula (Store n) (QubitD n)) :
    Syntax.AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, Syntax.ambientProductFormula
    (fun s => fun i : Fin n => phaseKet (qftAngle s.2 (n-1-(i : ℕ))))⟩

/-- Formula-derived semantic views used by external operator characterizations. -/
noncomputable def inputAssn : Assn (Store n) (QubitD n) where
  op := (inputAssertion n .truth).quantum.eval
  isEffect s := (inputAssertion n .truth).quantum.isEffect_eval s
    (Syntax.defined_ambientProductFormula _ (fun _ _ => norm_qbit _) s)
noncomputable def outputAssn : Assn (Store n) (QubitD n) where
  op := (outputAssertion n .truth).quantum.eval
  isEffect s := (outputAssertion n .truth).quantum.isEffect_eval s
    (Syntax.defined_ambientProductFormula _ (fun _ _ => norm_phaseKet _) s)

omit [NeZero n] in
theorem inputAssn_eq : inputAssn n = Assn.ofStateFam (basisState n) (norm_basisState n) := by
  apply Assn.ext
  funext s
  exact Syntax.eval_ambientProductFormula _ s

omit [NeZero n] in
theorem outputAssn_eq : outputAssn n =
    Assn.ofStateFam (fun s : Store n => fourierState n s.2) (fun s => norm_fourierState n s.2) := by
  apply Assn.ext
  funext s
  change (outputAssertion n .truth).quantum.eval s = _
  rw [Syntax.eval_ambientProductFormula]
  simp only [Assn.ofStateFam_op, fourierState_eq_prodV]

theorem inputAssertion_source (φ : Syntax.ClassicalFormula (Store n) (QubitD n)) :
    (inputAssertion n φ).toSource = CQAssertion.ofAssn (inputAssn n) φ.eval :=
  Syntax.QuantumPredicate.toSource_eq_of_eval _
    (Syntax.defined_ambientProductFormula _ (fun _ _ => norm_qbit _)) _ (fun _ => rfl) _

theorem outputAssertion_source (φ : Syntax.ClassicalFormula (Store n) (QubitD n)) :
    (outputAssertion n φ).toSource = CQAssertion.ofAssn (outputAssn n) φ.eval :=
  Syntax.QuantumPredicate.toSource_eq_of_eval _
    (Syntax.defined_ambientProductFormula _ (fun _ _ => norm_phaseKet _)) _ (fun _ => rfl) _

private theorem ladder_action (σ : Store n) (hk : σ.1.1 < n)
    (hj : σ.1.2 < n - 1 - σ.1.1) :
    ∃ hinj : Function.Injective (ladReg n σ),
      regLift (D := QubitD n) ⟨ladReg n σ, hinj⟩ (ladGate n σ)
        (prodV (QubitD n) (W := univ) (qftLadderFamN n σ.2 σ.1.1 σ.1.2)) =
        prodV (QubitD n) (W := univ) (qftLadderFamN n σ.2 σ.1.1 (σ.1.2 + 1)) := by
  have hne := QFTTriple.ctrl_ne_tgt n (σ := σ.1) hk hj
  refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
  change regLift (D := QubitD n) ⟨QFTTriple.ladReg n σ.1, (Reg.pair _ _ hne).inj⟩
    (QFTTriple.ladGate n σ.1) _ = _
  rw [show QFTTriple.ladGate n σ.1 = pairGate (D := QubitD n)
      (QFTTriple.ctrl n σ.1) (QFTTriple.tgt n σ.1) hne
      (cphase (2 * Real.pi / 2 ^ (σ.1.2 + 2))) from by
    simp only [QFTTriple.ladGate]; rw [dif_pos hne]]
  exact regLift_cphase_qftLadderFamN n σ.2 hk hj hne

omit [NeZero n] in
/-- Fixing the stored array recovers the original basis-input projector. -/
theorem input_specialize (c : ℕ × ℕ) (x : Fin n → Bool) :
    (inputAssn n).op (c, x) =
      (Assn.ofState (σT := ℕ × ℕ)
        (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))
        (norm_prodV_eq_one _ fun _ => norm_qbit _)).op c := by
  rw [inputAssn_eq]
  rfl
omit [NeZero n] in
/-- Fixing the stored array recovers the original Fourier-output projector. -/
theorem output_specialize (c : ℕ × ℕ) (x : Fin n → Bool) :
    (outputAssn n).op (c, x) =
      (Assn.ofState (σT := ℕ × ℕ) (fourierState n x) (norm_fourierState n x)).op c := by
  rw [outputAssn_eq]
  rfl

omit [NeZero n] in
/-- Every classical store admits a normalized quantum input satisfying the
precondition with expectation one; the triple is not vacuous. -/
theorem input_nonvacuous (σ : Store n) :
    expectE (inputAssn n).op ⟨σ, PDensity.pure (basisState n σ)⟩ = 1 := by
  rw [inputAssn_eq, expectE_pure]
  change ENNReal.ofReal (⟪basisState n σ,
    (outerLM (basisState n σ) (basisState n σ)) (basisState n σ)⟫.re) = 1
  rw [outerLM_apply]
  simp [inner_self_eq_norm_sq_to_K, norm_basisState]

end Qhl.QFTClassicalTriple

namespace Qhl.QFTClassicalSource
open Finset QFTClassicalTriple QFTUniform
variable (n : ℕ) [NeZero n]


open Syntax

noncomputable abbrev stageAssertion (k : Store n → ℕ)
    (φ : ClassicalFormula (Store n) (QubitD n)) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun s => qftStageFam n s.2 (k s))⟩
noncomputable abbrev middleAssertion (φ : ClassicalFormula (Store n) (QubitD n)) :
    AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun s => qftStageMidN n s.2 s.1.1)⟩
noncomputable abbrev reversalAssertion (k : Store n → ℕ)
    (φ : ClassicalFormula (Store n) (QubitD n)) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun s => qftRevFamN n s.2 (k s))⟩

theorem qftSub_formula {φ : ClassicalFormula (Store n) (QubitD n)}
    (hφ : ∀ s v, φ.eval ((rungCounter n).set s v) ↔ φ.eval s)
    (hk : ∀ s, φ.eval s → s.1.1 < n) :
    TotDerivable (middleAssertion n φ).toSource (qftSub n)
      (stageAssertion n (fun s => s.1.1+1) φ).toSource := by
  refine .conseqDomain ?_
    (productLoop (rungCounter n) (fun s => n-1-s.1.1) φ hφ (fun _ _ => rfl)
      (fun k s => qftLadderFamN n s.2 s.1.1 k)
      (fun k s => norm_qftLadderFamN n s.2 s.1.1 k)
      (fun _ _ _ => rfl) (.unitary 2 (ladReg n) (ladGate n)) ?_ (by trivial)) ?_
  · apply productConsequence (D := QubitD n) (fun s : Store n => qftStageMidN n s.2 s.1.1)
      (fun s : Store n => qftLadderFamN n s.2 s.1.1 0) (fun s => norm_qftLadderFamN n s.2 s.1.1 0)
      _ _ (fun _ h => h)
    intro s _
    rw [qftLadderFamN_zero]
  · exact productUnitary (ladReg n) (ladGate n)
      (φ := .and φ (ClassicalFormula.counterBelow (rungCounter n) (fun s => n-1-s.1.1)))
      (fun s => norm_qftLadderFamN n s.2 s.1.1 (s.1.2+1))
      (fun s h => ladder_action n s (hk s h.1) h.2)
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => qftLadderFamN n s.2 s.1.1 (n-1-s.1.1))
      (fun s : Store n => qftStageFam n s.2 (s.1.1+1)) (fun s => norm_qftStageFam n s.2 (s.1.1+1))
      _ _ (fun _ h => h)
    intro s h
    rw [qftLadderFamN_full n s.2 (hk s h)]

theorem qftIter_formula :
    TotDerivable (stageAssertion n (fun _ => 0) .truth).toSource (qftIter n)
      (stageAssertion n (fun _ => n) .truth).toSource := by
  apply productLoop (stageCounter n) (fun _ => n) .truth
    (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun k s => qftStageFam n s.2 k) (fun k s => norm_qftStageFam n s.2 k)
    (fun _ _ _ => rfl) ((Prog.unitary 1 (hReg n) (hGate n)).seq (qftSub n))
  · refine .seq ?_ (qftSub_formula n
      (φ := .and .truth (ClassicalFormula.counterBelow (stageCounter n) (fun _ => n)))
      (fun _ _ => Iff.rfl) (fun _ h => h.2))
    exact productSingle (hReg n) (hGate n)
      (φ := .and .truth (ClassicalFormula.counterBelow (stageCounter n) (fun _ => n)))
      (fun s => QFTTriple.ctrl n s.1) (fun _ => H)
      (fun s => norm_qftStageMidN n s.2 s.1.1)
      (fun s _ => ⟨(Reg.single (QFTTriple.ctrl n s.1)).inj, rfl⟩)
      (fun s h => qftStageMidN_eq_update_H n s.2 h.2)
  · simp [Prog.PreservesParameters, qftSub, countedProg, CounterLens.fst, CounterLens.snd,
      stageCounter, rungCounter, CounterLens.pullbackFst, CounterLens.pullback, StoreLens.fst,
      Function.comp_def]

theorem revCirc_formula :
    TotDerivable (reversalAssertion n (fun _ => 0) .truth).toSource (revCirc n)
      (reversalAssertion n (fun _ => n/2) .truth).toSource := by
  apply productLoop (stageCounter n) (fun _ => n/2) .truth
    (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun k s => qftRevFamN n s.2 k) (fun k s => norm_qftRevFamN n s.2 k)
    (fun _ _ _ => rfl) (.unitary 2 (swapReg n) (swapGate n))
  · exact productPair (swapReg n) (swapGate n)
      (φ := .and .truth (ClassicalFormula.counterBelow (stageCounter n) (fun _ => n/2)))
      (fun s => QFTTriple.ctrl n s.1) (fun s => QFTTriple.mir n s.1)
      (fun s h => by
        simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at h
        exact QFTTriple.ctrl_ne_mir n (σ := s.1) h.2) (fun _ => SWAP)
      (fun s => norm_qftRevFamN n s.2 (s.1.1+1))
      (fun σ hσ => by
        simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hσ
        have hne := QFTTriple.ctrl_ne_mir n (σ := σ.1) hσ.2
        refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
        change regLift (D := QubitD n)
          ⟨QFTTriple.swapReg n σ.1, (Reg.pair _ _ hne).inj⟩
          (QFTTriple.swapGate n σ.1) =
          regLift (D := QubitD n)
            (Reg.pair (QFTTriple.ctrl n σ.1) (QFTTriple.mir n σ.1) hne)
            (pairGate (D := QubitD n)
              (QFTTriple.ctrl n σ.1) (QFTTriple.mir n σ.1) hne SWAP)
        rw [show QFTTriple.swapGate n σ.1 = pairGate (D := QubitD n)
            (QFTTriple.ctrl n σ.1) (QFTTriple.mir n σ.1) hne SWAP from by
          simp only [QFTTriple.swapGate]; rw [dif_pos hne]]
        rfl)
      (fun σ hσ => by
        have hk : σ.1.1 < n / 2 := hσ.2
        have hc : QFTTriple.ctrl n σ.1 = cell n σ.1.1 := rfl
        have hm : QFTTriple.mir n σ.1 = cell n (n - 1 - σ.1.1) := rfl
        exact ⟨phaseKet (qftAngle σ.2 (n - 1 - σ.1.1)),
          phaseKet (qftAngle σ.2 σ.1.1),
          by
            change (SWAP : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool)) (vpair
              (qftRevFamN n σ.2 σ.1.1 (QFTTriple.ctrl n σ.1))
              (qftRevFamN n σ.2 σ.1.1 (QFTTriple.mir n σ.1))) = _
            rw [hc, hm, qftRevFamN_left n σ.2 hk, qftRevFamN_right n σ.2 hk, SWAP_vpair],
          by rw [hc, hm]; exact qftRevFamN_step n σ.2 hk⟩)
  · trivial

/-- A ladder preserves any classical predicate insensitive to its rung counter.
The identity quantum assertion makes this independent of the quantum input. -/
theorem qftSub_preserves {φ : Store n → Prop}
    (hφ : ∀ σ v, φ ((rungCounter n).set σ v) ↔ φ σ)
    (hk : ∀ σ, φ σ → σ.1.1 < n) :
    TotDerivable (CQAssertion.ofAssn (Assn.one : Assn (Store n) (QubitD n)) φ) (qftSub n)
      (CQAssertion.identity φ) := by
  refine TotDerivable.countedIdentity (rungCounter n) (fun σ => n - 1 - σ.1.1)
    φ hφ (fun _ _ => rfl) _ ?_ ?_
  · exact TotDerivable.unitary_identity (ladReg n) (ladGate n) _ fun σ hσ =>
      (Reg.pair _ _ (QFTTriple.ctrl_ne_tgt n (σ := σ.1) (hk σ hσ.1) hσ.2)).inj
  · trivial


/-- The whole circuit preserves every predicate of the stored input array,
on every quantum input. Taking `p := fun x => x = x₀` expresses read-only `x`. -/
theorem inputPreservedDeriv (p : (Fin n → Bool) → Prop) :
    TotDerivable (CQAssertion.ofAssn (Assn.one : Assn (Store n) (QubitD n)) fun σ => p σ.2)
      (qftCir n) (CQAssertion.identity fun σ => p σ.2) := by
  have hi : TotDerivable
      (CQAssertion.ofAssn (Assn.one : Assn (Store n) (QubitD n)) fun σ => p σ.2)
      (qftIter n) (CQAssertion.identity fun σ => p σ.2) := by
    refine TotDerivable.countedIdentity (stageCounter n) (fun _ => n) _
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) _ ?_ ?_
    · refine TotDerivable.seq
        (TotDerivable.unitary_identity (hReg n) (hGate n) _
          (fun σ _ => (Reg.single (QFTTriple.ctrl n σ.1)).inj)) ?_
      exact qftSub_preserves n (fun _ _ => Iff.rfl) (fun _ h => h.2)
    · simp [Prog.PreservesParameters, qftSub, countedProg, CounterLens.fst, CounterLens.snd,
        stageCounter, rungCounter, CounterLens.pullbackFst, CounterLens.pullback, StoreLens.fst,
        Function.comp_def]
  refine TotDerivable.seq hi ?_
  refine TotDerivable.countedIdentity (stageCounter n) (fun _ => n / 2) _
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) _ ?_ ?_
  · exact TotDerivable.unitary_identity (swapReg n) (swapGate n) _ fun σ hσ =>
      (Reg.pair _ _ (QFTTriple.ctrl_ne_mir n (σ := σ.1) hσ.2)).inj
  · trivial


theorem qftFormulaDeriv :
    TotDerivable (stageAssertion n (fun _ => 0) .truth).toSource (qftCir n)
      (reversalAssertion n (fun _ => n/2) .truth).toSource := by
  refine .seq (qftIter_formula n) (.conseqDomain ?_ (revCirc_formula n)
    (CQAssertion.domainEntails_refl _))
  apply productConsequence (D := QubitD n) (fun s : Store n => qftStageFam n s.2 n)
    (fun s : Store n => qftRevFamN n s.2 0) (fun s => norm_qftRevFamN n s.2 0)
    _ _ (fun _ _ => trivial)
  intro s _
  rw [qftStageFam_full, qftRevFamN, qftRevFam_zero]

/-- Public input/output contracts are shared with inverse QFT and its callers. -/
theorem qftContractDeriv : TotDerivable (inputAssertion n .truth).toSource
    (qftCir n) (outputAssertion n .truth).toSource := by
  refine .conseqDomain ?_ (qftFormulaDeriv n) ?_
  · apply productConsequence (D := QubitD n) (fun s : Store n => fun i => qbit (s.2 i))
      (fun s : Store n => qftStageFam n s.2 0) (fun s => norm_qftStageFam n s.2 0)
      _ _ (fun _ _ => trivial)
    intro s _
    rw [qftStageFam_zero]
  · apply productConsequence (D := QubitD n) (fun s : Store n => qftRevFamN n s.2 (n/2))
      (fun s : Store n => fun i : Fin n => phaseKet (qftAngle s.2 (n-1-(i : ℕ))))
      (fun _ _ => norm_phaseKet _) _ _ (fun _ _ => trivial)
    intro s _
    simp only [qftRevFamN, qftRevFam_half, revIdx_val]

theorem qftDeriv : TotDerivable
    (CQAssertion.ofAssn (inputAssn n) (fun _ => True)) (qftCir n)
    (CQAssertion.ofAssn (outputAssn n) (fun _ => True)) := by
  have h := qftContractDeriv n
  simpa only [inputAssertion_source, outputAssertion_source, ClassicalFormula.eval] using h


theorem qftValid : validTot (inputAssn n) (qftCir n) (outputAssn n) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qftDeriv n).sound

/-- Uniform-input source correctness of the same stored-input circuit. -/
theorem qftUniformDeriv : TotDerivable
    (CQAssertion.ofAssn (allPlusA (QubitL n) (Store n)) (fun _ => True))
    (qftCir n)
    (CQAssertion.ofAssn (allZerosA (QubitL n) (Store n)) (fun _ => True)) := by
  change TotDerivable _ ((QFTTriple.qftCir n).mapStore StoreLens.fst) _
  exact (QFTSource.qftUniformDeriv n).withReadOnly


end Qhl.QFTClassicalSource

namespace Qhl.QFTClassicalSource
open Finset QFTClassicalTriple
variable (n : ℕ) [NeZero n]
/-- The stored-input program on arbitrary quantum inputs, with the independent Fourier target. -/
theorem qftAllInputDeriv (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    TotDerivable
      (CQAssertion.ofAssn (Assn.ofState ψ hψ) (fun _ => True)) (qftCir n)
      (CQAssertion.ofAssn
        (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
          (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) (fun _ => True)) := by
  change TotDerivable _ ((QFTTriple.qftCir n).mapStore StoreLens.fst) _
  exact (QFTCoherentSource.qftDeriv n ψ hψ).withReadOnly


end Qhl.QFTClassicalSource

namespace Qhl.QFTClassicalSource
open Finset QFTClassicalTriple
variable (n : ℕ) [NeZero n]

/-- Source soundness yields the original identity-effect input-preservation triple. -/
theorem inputPreservedValid (p : (Fin n → Bool) → Prop) :
    validTot ((Assn.one : Assn (Store n) (QubitD n)).mask fun σ => p σ.2)
      (qftCir n) (Assn.one.mask fun σ => p σ.2) := by
  have h := (inputPreservedDeriv n p).sound
  change validTot
    (CQAssertion.ofAssn (Assn.one : Assn (Store n) (QubitD n)) (fun σ => p σ.2)).toAssn
    (qftCir n)
    (CQAssertion.ofAssn (Assn.one : Assn (Store n) (QubitD n)) (fun σ => p σ.2)).toAssn at h
  simpa only [CQAssertion.toAssn_ofAssn] using h

/-- The uniform-input semantic export follows from its own source derivation. -/
theorem qftUniformValid : validTot
    (Assn.ofState (allPlusOn (QubitL n)) (norm_allPlusOn (QubitL n))) (qftCir n)
    (Assn.ofState (allZerosOn (QubitL n)) (norm_allZerosOn (QubitL n))) := by
  simpa only [CQAssertion.toAssn_ofAssn_true, allPlusA, allZerosA]
    using (qftUniformDeriv n).sound

/-- The stored-input circuit's arbitrary-input semantic Fourier guarantee. -/
theorem qftAllInputValid (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    validTot (Assn.ofState ψ hψ) (qftCir n)
      (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
        (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qftAllInputDeriv n ψ hψ).sound
end Qhl.QFTClassicalSource

namespace Qhl.QFTClassicalTriple
open Finset
variable (n : ℕ) [NeZero n]

theorem inputPreservedValid (p : (Fin n → Bool) → Prop) :
    validTot ((Assn.one : Assn (Store n) (QubitD n)).mask fun σ => p σ.2)
      (qftCir n) (Assn.one.mask fun σ => p σ.2) := by
  exact QFTClassicalSource.inputPreservedValid n p

theorem qftValid : validTot (inputAssn n) (qftCir n) (outputAssn n) := by
  exact QFTClassicalSource.qftValid n

theorem qftUniformValid :
    validTot (σT := Store n)
      (Assn.ofState (allPlusOn (QubitL n)) (norm_allPlusOn (QubitL n))) (qftCir n)
      (Assn.ofState (allZerosOn (QubitL n)) (norm_allZerosOn (QubitL n))) := by
  exact QFTClassicalSource.qftUniformValid n

theorem qftAllInputValid (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    validTot (σT := Store n) (Assn.ofState ψ hψ) (qftCir n)
      (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
        (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) := by
  exact QFTClassicalSource.qftAllInputValid n ψ hψ

end Qhl.QFTClassicalTriple

#print axioms Qhl.QFTClassicalSource.qftDeriv
#print axioms Qhl.QFTClassicalSource.inputPreservedDeriv

#print axioms Qhl.QFTClassicalSource.qftUniformDeriv

#print axioms Qhl.QFTClassicalSource.qftAllInputDeriv
