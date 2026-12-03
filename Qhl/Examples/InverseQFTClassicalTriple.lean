import Qhl.Logic.Source.ProductStateFam
import Qhl.Logic.Syntax.ProductRules
import Qhl.Examples.QFTClassicalTriple
import Qhl.Examples.InverseQFTTriple

/-! # Inverse QFT with a read-only classical input array

The width remains a fixed quantum-world parameter. The classical store and
endpoint assertions are exactly those of `QFTClassicalTriple`, with the
endpoints reversed. The literal inverse circuit traverses the QFT invariant
families backward, reading the input array from the store in every invariant.
All loop derivations use source counted-loop rules with joint preservation and rank
decrease.
-/

namespace Qhl.InverseQFTClassicalTriple
open Finset
open QFTClassicalTriple
open scoped ComplexInnerProductSpace

variable (n : ℕ) [NeZero n]

def ihReg : RegExpr (Store n) (QubitL n) 1 := fun σ => InverseQFTTriple.ihReg n σ.1
noncomputable def ihGate (σ : Store n) : UnitaryOp (TSpace (QubitD n) (ihReg n σ)) :=
  InverseQFTTriple.ihGate n σ.1
def iladReg : RegExpr (Store n) (QubitL n) 2 := fun σ => InverseQFTTriple.iladReg n σ.1
noncomputable def iladGate (σ : Store n) :
    UnitaryOp (TSpace (QubitD n) (iladReg n σ)) := InverseQFTTriple.iladGate n σ.1

noncomputable def iqftSub : Prog (Store n) (QubitD n) :=
  countedProg (rungCounter n) (fun σ => σ.1.1)
    (.unitary 2 (iladReg n) (iladGate n))
noncomputable def iqftIter : Prog (Store n) (QubitD n) :=
  countedProg (stageCounter n) (fun _ => n)
    ((iqftSub n).seq (Prog.unitary 1 (ihReg n) (ihGate n)))
noncomputable def iqftRevCir : Prog (Store n) (QubitD n) :=
  (revCirc n).seq (iqftIter n)

/-- Exact constructor-level correspondence with the original inverse circuit. -/
theorem iqftRevCir_eq_mapStore :
    iqftRevCir n = (InverseQFTTriple.iqftRevCir n).mapStore StoreLens.fst := rfl

/-- Every classical update preserves the input array. -/
theorem iqftRevCir_preserves_input : (iqftRevCir n).Preserves (fun σ => σ.2) := by
  simp [iqftRevCir, iqftIter, iqftSub, revCirc, countedProg, Prog.Preserves,
    stageCounter, rungCounter, CounterLens.pullbackFst, CounterLens.pullback,
    StoreLens.fst, CounterLens.fst, CounterLens.snd]

/-- The inverse controlled-phase gate advances the decreasing ladder family. -/
private theorem iladder_action (σ : Store n) (hk : σ.1.1 < n) (hj : σ.1.2 < σ.1.1) :
    ∃ hinj : Function.Injective (iladReg n σ),
      regLift (D := QubitD n) ⟨iladReg n σ, hinj⟩ (iladGate n σ)
        (prodV (QubitD n) (W := univ)
          (qftLadderFamN n σ.2 (n - 1 - σ.1.1) (σ.1.1 - σ.1.2))) =
        prodV (QubitD n) (W := univ)
          (qftLadderFamN n σ.2 (n - 1 - σ.1.1) (σ.1.1 - (σ.1.2 + 1))) := by
  have hne : InverseQFTTriple.ictrl n σ.1 ≠ InverseQFTTriple.itgt n σ.1 :=
    InverseQFTTriple.ictrl_ne_itgt n (σ := σ.1) hk hj
  refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
  rw [show regLift (D := QubitD n) ⟨iladReg n σ, (Reg.pair _ _ hne).inj⟩ (iladGate n σ)
      = regLift (D := QubitD n)
          (Reg.pair (InverseQFTTriple.ictrl n σ.1) (InverseQFTTriple.itgt n σ.1) hne)
          (pairGate (D := QubitD n) (InverseQFTTriple.ictrl n σ.1) (InverseQFTTriple.itgt n σ.1) hne
            (cphase (-(2 * Real.pi / 2 ^ (σ.1.1 - 1 - σ.1.2 + 2))))) from by
    rw [show iladGate n σ = pairGate (D := QubitD n)
        (InverseQFTTriple.ictrl n σ.1) (InverseQFTTriple.itgt n σ.1) hne
        (cphase (-(2 * Real.pi / 2 ^ (σ.1.1 - 1 - σ.1.2 + 2)))) from by
      simp only [iladGate, InverseQFTTriple.iladGate]; rw [dif_pos hne]]
    rfl]
  exact regLift_cphase_neg_qftLadderFamN n σ.2 hk hj hne

omit [NeZero n] in
/-- Freezing the stored array recovers the old inverse Fourier precondition. -/
theorem input_specialize (c : ℕ × ℕ) (x : Fin n → Bool) :
    (outputAssn n).op (c, x) =
      (Assn.ofState (σT := ℕ × ℕ) (fourierState n x) (norm_fourierState n x)).op c :=
  QFTClassicalTriple.output_specialize n c x

omit [NeZero n] in
/-- Freezing the stored array recovers the old inverse basis postcondition. -/
theorem output_specialize (c : ℕ × ℕ) (x : Fin n → Bool) :
    (inputAssn n).op (c, x) =
      (Assn.ofState (σT := ℕ × ℕ)
        (prodV (QubitD n) (W := univ) (fun i => qbit (x i)))
        (norm_prodV_eq_one _ fun _ => norm_qbit _)).op c :=
  QFTClassicalTriple.input_specialize n c x

omit [NeZero n] in
/-- The Fourier precondition has expectation one on a normalized input at every store. -/
theorem input_nonvacuous (σ : Store n) :
    expectE (outputAssn n).op ⟨σ, PDensity.pure (fourierState n σ.2)⟩ = 1 := by
  rw [outputAssn_eq, expectE_pure]
  change ENNReal.ofReal (⟪fourierState n σ.2,
    (outerLM (fourierState n σ.2) (fourierState n σ.2)) (fourierState n σ.2)⟫.re) = 1
  rw [outerLM_apply]
  simp [inner_self_eq_norm_sq_to_K, norm_fourierState]

end Qhl.InverseQFTClassicalTriple

namespace Qhl.InverseQFTClassicalSource
open Finset QFTClassicalTriple InverseQFTClassicalTriple Syntax
variable (n : ℕ) [NeZero n]

noncomputable abbrev reversalFormula (k : Store n → ℕ) :=
  ambientProductFormula (fun s => iqftRevFamN n s.2 (k s))
noncomputable abbrev stageFormula (k : Store n → ℕ) :=
  ambientProductFormula (fun s => qftStageFam n s.2 (k s))
noncomputable abbrev middleFormula (k : Store n → ℕ) :=
  ambientProductFormula (fun s => qftStageMidN n s.2 (k s))
noncomputable abbrev inputFormula := (QFTClassicalTriple.outputAssertion n .truth).quantum
noncomputable abbrev outputFormula := (QFTClassicalTriple.inputAssertion n .truth).quantum

/-- Complete assertions retain the stored-input predicate and its classical condition. -/
noncomputable abbrev reversalAssertion (k : Store n → ℕ)
    (φ : ClassicalFormula (Store n) (QubitD n)) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, reversalFormula n k⟩

noncomputable abbrev stageAssertion (k : Store n → ℕ)
    (φ : ClassicalFormula (Store n) (QubitD n)) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, stageFormula n k⟩

noncomputable abbrev middleAssertion (k : Store n → ℕ)
    (φ : ClassicalFormula (Store n) (QubitD n)) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, middleFormula n k⟩

noncomputable abbrev inputAssertion (φ : ClassicalFormula (Store n) (QubitD n)) :
    AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, inputFormula n⟩

noncomputable abbrev outputAssertion (φ : ClassicalFormula (Store n) (QubitD n)) :
    AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, outputFormula n⟩

def stageGuard : ClassicalFormula (Store n) (QubitD n) :=
  .and .truth (.relation "stage < width" (fun k : ℕ => k < n)
    (.parameter "stage" (fun s => s.1.1)))

theorem revCircBack_formula :
    TotDerivable (reversalAssertion n (fun _ => 0) .truth).toSource
      (revCirc n) (reversalAssertion n (fun _ => n/2) .truth).toSource := by
  apply productLoop (stageCounter n) (fun _ => n/2) .truth
    (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun k s => iqftRevFamN n s.2 k) (fun k s => norm_iqftRevFamN n s.2 k)
    (fun _ _ _ => rfl) (.unitary 2 (swapReg n) (swapGate n))
  · exact productPair (swapReg n) (swapGate n)
      (φ := .and .truth (ClassicalFormula.counterBelow (stageCounter n) (fun _ => n/2)))
      (fun σ => QFTTriple.ctrl n σ.1) (fun σ => QFTTriple.mir n σ.1)
      (fun σ hσ => by
        simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hσ
        exact QFTTriple.ctrl_ne_mir n (σ := σ.1) hσ.2) (fun _ => SWAP)
      (fun σ => norm_iqftRevFamN n σ.2 (σ.1.1 + 1))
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
        exact ⟨phaseKet (qftAngle σ.2 σ.1.1),
          phaseKet (qftAngle σ.2 (n - 1 - σ.1.1)),
          by
            change (SWAP : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ]
              EuclideanSpace ℂ (Bool × Bool))
              (vpair (iqftRevFamN n σ.2 σ.1.1 (QFTTriple.ctrl n σ.1))
                (iqftRevFamN n σ.2 σ.1.1 (QFTTriple.mir n σ.1))) = _
            rw [hc, hm, iqftRevFamN_left n σ.2 hk, iqftRevFamN_right n σ.2 hk, SWAP_vpair],
          by rw [hc, hm]; exact iqftRevFamN_step n σ.2 hk⟩)
  · trivial

theorem iqftSub_formula {φ : ClassicalFormula (Store n) (QubitD n)}
    (hφ : ∀ σ v, φ.eval ((rungCounter n).set σ v) ↔ φ.eval σ)
    (hk : ∀ σ, φ.eval σ → σ.1.1 < n) :
    TotDerivable (stageAssertion n (fun s => n-s.1.1) φ).toSource
      (iqftSub n) (middleAssertion n (fun s => n-1-s.1.1) φ).toSource := by
  refine .conseqDomain ?_
    (productLoop (rungCounter n) (fun s => s.1.1) φ hφ (fun _ _ => rfl)
      (fun k s => qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-k))
      (fun k s => norm_qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-k))
      (fun _ _ _ => rfl) (.unitary 2 (iladReg n) (iladGate n)) ?_ (by trivial)) ?_
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => qftStageFam n s.2 (n-s.1.1))
      (fun s : Store n => qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-0))
      (fun s => norm_qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-0)) _ _ (fun _ h => h)
    intro s hs
    apply congrArg (prodV (QubitD n) (W := univ))
    have hlt := hk s hs
    symm
    calc
      qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-0) =
          qftLadderFamN n s.2 (n-1-s.1.1) (n-1-(n-1-s.1.1)) := by congr 1; omega
      _ = qftStageFam n s.2 ((n-1-s.1.1)+1) := qftLadderFamN_full n s.2 (by omega)
      _ = qftStageFam n s.2 (n-s.1.1) := by congr 1; omega
  · exact productUnitary (iladReg n) (iladGate n)
      (φ := .and φ (ClassicalFormula.counterBelow (rungCounter n) (fun s => s.1.1)))
      (fun s => norm_qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-(s.1.2+1)))
      (fun s h => iladder_action n s (hk s h.1) h.2)
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => qftLadderFamN n s.2 (n-1-s.1.1) (s.1.1-s.1.1))
      (fun s : Store n => qftStageMidN n s.2 (n-1-s.1.1)) (fun s => norm_qftStageMidN n s.2 (n-1-s.1.1))
      _ _ (fun _ h => h)
    intro s _
    rw [Nat.sub_self, qftLadderFamN_zero]

theorem iqftIter_formula :
    TotDerivable (stageAssertion n (fun _ => n) .truth).toSource
      (iqftIter n) (stageAssertion n (fun _ => 0) .truth).toSource := by
  have h : TotDerivable
      ((ambientProductFormula (fun s : Store n => qftStageFam n s.2 (n-0))).toSource
        (fun _ => True)) (iqftIter n)
      ((ambientProductFormula (fun s : Store n => qftStageFam n s.2 (n-n))).toSource
        (fun _ => True)) := by
    apply productLoop (stageCounter n) (fun _ => n) .truth
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (fun k s => qftStageFam n s.2 (n-k)) (fun k s => norm_qftStageFam n s.2 (n-k))
      (fun _ _ _ => rfl) ((iqftSub n).seq (.unitary 1 (ihReg n) (ihGate n)))
    · refine .seq (iqftSub_formula n (φ := stageGuard n)
        (fun _ _ => Iff.rfl) (fun _ h => h.2)) ?_
      exact productSingle (ihReg n) (ihGate n) (φ := stageGuard n)
        (fun σ => InverseQFTTriple.ictrl n σ.1) (fun _ => H)
        (fun σ => norm_qftStageFam n σ.2 (n - (σ.1.1 + 1)))
        (fun σ _ => ⟨(Reg.single (InverseQFTTriple.ictrl n σ.1)).inj, rfl⟩)
        (fun σ hσ => by
          change Function.update (qftStageMidN n σ.2 (n - 1 - σ.1.1))
            (cell n (n - 1 - σ.1.1)) _ = qftStageFam n σ.2 (n - (σ.1.1 + 1))
          rw [show n - (σ.1.1 + 1) = n - 1 - σ.1.1 from by omega]
          exact qftStageMidN_step_H n σ.2 (by have hk : σ.1.1 < n := hσ.2; omega))
    · simp [Prog.PreservesParameters, iqftSub, countedProg, CounterLens.fst, CounterLens.snd,
        stageCounter, rungCounter, CounterLens.pullbackFst, CounterLens.pullback, StoreLens.fst,
        Function.comp_def]
  change TotDerivable ((stageFormula n (fun _ => n)).toSource (fun _ => True))
    (iqftIter n) ((stageFormula n (fun _ => 0)).toSource (fun _ => True))
  simpa only [Nat.sub_zero, Nat.sub_self] using h

/-- The inverse circuit reads the stored witness in its closed product cuts. -/
theorem iqftRevFormulaDeriv :
    TotDerivable (inputAssertion n .truth).toSource (iqftRevCir n)
      (outputAssertion n .truth).toSource := by
  refine .seq (.conseqDomain ?_ (revCircBack_formula n) ?_)
    (.conseqDomain (CQAssertion.domainEntails_refl _) (iqftIter_formula n) ?_)
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => fun i : Fin n => phaseKet (qftAngle s.2 (n-1-(i : ℕ))))
      (fun s : Store n => iqftRevFamN n s.2 0) (fun s => norm_iqftRevFamN n s.2 0)
      _ _ (fun _ _ => trivial)
    intro s _
    rw [iqftRevFamN_zero]
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => iqftRevFamN n s.2 (n/2))
      (fun s : Store n => qftStageFam n s.2 n) (fun s => norm_qftStageFam n s.2 n)
      _ _ (fun _ _ => trivial)
    intro s _
    rw [iqftRevFamN_half, qftStageFam_full]
  · apply productConsequence (D := QubitD n)
      (fun s : Store n => qftStageFam n s.2 0)
      (fun s : Store n => fun i => qbit (s.2 i)) (fun _ _ => norm_qbit _) _ _ (fun _ _ => trivial)
    intro s _
    rw [qftStageFam_zero]

theorem inputFormula_source (φ : Store n → Prop) :
    (inputFormula n).toSource φ = CQAssertion.ofAssn (outputAssn n) φ :=
  QuantumPredicate.toSource_eq_of_eval _
    (defined_ambientProductFormula _ (fun _ _ => norm_phaseKet _)) _ (fun _ => rfl) φ

theorem outputFormula_source (φ : Store n → Prop) :
    (outputFormula n).toSource φ = CQAssertion.ofAssn (inputAssn n) φ :=
  QuantumPredicate.toSource_eq_of_eval _
    (defined_ambientProductFormula _ (fun _ _ => norm_qbit _)) _
    (fun _ => rfl) φ

theorem iqftRevDeriv : TotDerivable
    (CQAssertion.ofAssn (outputAssn n) (fun _ => True)) (iqftRevCir n)
    (CQAssertion.ofAssn (inputAssn n) (fun _ => True)) := by
  have h := iqftRevFormulaDeriv n
  change TotDerivable ((inputFormula n).toSource (fun _ => True)) (iqftRevCir n)
    ((outputFormula n).toSource (fun _ => True)) at h
  rw [inputFormula_source, outputFormula_source] at h
  exact h

theorem iqftRevValid : validTot (outputAssn n) (iqftRevCir n) (inputAssn n) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (iqftRevDeriv n).sound

end Qhl.InverseQFTClassicalSource



#print axioms Qhl.InverseQFTClassicalSource.iqftRevDeriv
