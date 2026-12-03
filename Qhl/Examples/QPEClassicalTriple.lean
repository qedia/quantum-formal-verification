import Qhl.Logic.Syntax.ProductFrame
import Qhl.Logic.Source.QuantumInstantiation
import Qhl.Logic.Source.ReadOnly
import Qhl.Logic.Source.CountedStateChain
import Qhl.Examples.InverseQFTClassicalTriple
import Qhl.Logic.PreservedMask

import Qhl.Examples.QPETriple
import Qhl.Logic.StateApproximation

/-! # Exact QPE with a read-only classical phase witness

The classical state contains two loop counters and a bit array `x`. The algorithm reads
only the counters: `x` is a specification witness, not an input controlling the
gates. The precondition tests the actual eigenrelation at the stored `x`.
-/
namespace Qhl.QPEClassicalTriple
open Finset QPETriple
open scoped ComplexInnerProductSpace ComplexOrder

abbrev Store (n : ℕ) := (ℕ × ℕ) × (Fin n → Bool)
variable (n : ℕ) [NeZero n]

def counter : CounterLens (Store n) := QFTClassicalTriple.stageCounter n

def phReg : RegExpr (Store n) (QubitL (n + 1)) 1 := fun σ => phRegE n σ.1.1
noncomputable def phGate (σ : Store n) := QPETriple.phGate n σ.1.1
noncomputable def phCtrl : Prog (Store n) (QubitD (n + 1)) :=
  countedProg (counter n) (fun _ => n) (.unitary 1 (phReg n) (phGate n))
def kickReg : RegExpr (Store n) (QubitL (n + 1)) 2 := fun σ => kickRegE n σ.1.1
noncomputable def kickGate (U : UnitaryOp 𝕢) (σ : Store n) := QPETriple.kickGate n U σ.1.1
noncomputable def kickCir (U : UnitaryOp 𝕢) : Prog (Store n) (QubitD (n + 1)) :=
  countedProg (counter n) (fun _ => n) (.unitary 2 (kickReg n) (kickGate n U))

/-- Reuse the verified store-indexed inverse QFT on the counting register. -/
noncomputable def iqftCtrl : Prog (Store n) (QubitD (n + 1)) :=
  (InverseQFTClassicalTriple.iqftRevCir n).onReg (ctrlEmb n)

noncomputable def qpeCir (U : UnitaryOp 𝕢) : Prog (Store n) (QubitD (n + 1)) :=
  (phCtrl n).seq ((kickCir n U).seq (iqftCtrl n))

/-- The literal two-counter circuit uses no phase-witness-dependent gate or guard. -/
theorem qpeCir_eq_seq (U : UnitaryOp 𝕢) :
    qpeCir n U = (phCtrl n).seq ((kickCir n U).seq
      ((InverseQFTClassicalTriple.iqftRevCir n).onReg (ctrlEmb n))) := rfl

variable (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)

/-- The stored phase witness must satisfy the actual eigenrelation. -/
def eigen (σ : Store n) : Prop :=
  (U : 𝕢 →ₗ[ℂ] 𝕢) ψ =
    Complex.exp (((2 * Real.pi * ((natVal σ.2 : ℝ) / 2 ^ n) : ℝ) : ℂ) * Complex.I) • ψ

end Qhl.QPEClassicalTriple

namespace Qhl.QPEClassicalSource
open Finset QPETriple QPEClassicalTriple Syntax
variable (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) (ψ : 𝕢)

noncomputable abbrev initialFormula :
    QuantumPredicate (Store n) (QubitD (n+1)) (fun _ => univ) := ambientProductFormula (fun _ : Store n => qpeInitFam n ψ)
noncomputable abbrev plusFormula :
    QuantumPredicate (Store n) (QubitD (n+1)) (fun _ => univ) := ambientProductFormula (fun _ : Store n => qpePlusFam n ψ)
noncomputable abbrev phasedFormula :
    QuantumPredicate (Store n) (QubitD (n+1)) (fun _ => univ) :=
  ambientProductFormula (fun s : Store n => qpePhasedFam n s.2 ψ)
noncomputable abbrev outputFormula :
    QuantumPredicate (Store n) (QubitD (n+1)) (fun _ => univ) := ambientProductFormula (fun s : Store n => qpeOutFam n s.2 ψ)

noncomputable def eigenFormula : ClassicalFormula (Store n) (QubitD (n + 1)) :=
  .relation "eigenrelation" (fun x : Fin n → Bool =>
    (U : 𝕢 →ₗ[ℂ] 𝕢) ψ = Complex.exp
      (((2 * Real.pi * ((natVal x : ℝ) / 2 ^ n) : ℝ) : ℂ) * Complex.I) • ψ)
    (.parameter "phase witness" (fun s => s.2))

noncomputable abbrev initialAssertion (φ : ClassicalFormula (Store n) (QubitD (n+1))) :
    AssertionFormula (Store n) (QubitD (n+1)) := ⟨φ, fun _ => univ, initialFormula n ψ⟩

noncomputable abbrev plusAssertion (φ : ClassicalFormula (Store n) (QubitD (n+1))) :
    AssertionFormula (Store n) (QubitD (n+1)) := ⟨φ, fun _ => univ, plusFormula n ψ⟩

noncomputable abbrev phasedAssertion (φ : ClassicalFormula (Store n) (QubitD (n+1))) :
    AssertionFormula (Store n) (QubitD (n+1)) := ⟨φ, fun _ => univ, phasedFormula n ψ⟩

noncomputable abbrev outputAssertion (φ : ClassicalFormula (Store n) (QubitD (n+1))) :
    AssertionFormula (Store n) (QubitD (n+1)) := ⟨φ, fun _ => univ, outputFormula n ψ⟩

noncomputable abbrev iqftInputAssertion := phasedAssertion n ψ .truth
noncomputable abbrev iqftOutputAssertion := outputAssertion n ψ .truth

end Qhl.QPEClassicalSource

namespace Qhl.QPEClassicalTriple
open Finset QPETriple
open scoped ComplexInnerProductSpace ComplexOrder
variable (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)

/-- Semantic views of the complete formula cuts; they do not author new assertions. -/
noncomputable def initial : Assn (Store n) (QubitD (n + 1)) where
  op := (QPEClassicalSource.initialFormula n ψ).eval
  isEffect s := (QPEClassicalSource.initialFormula n ψ).isEffect_eval s
    (Syntax.defined_ambientProductFormula (D := QubitD (n+1))
      (fun s : Store n => qpeInitFam n ψ) (fun s => norm_qpeInitFam n ψ hψ) s)

noncomputable def plus : Assn (Store n) (QubitD (n + 1)) where
  op := (QPEClassicalSource.plusFormula n ψ).eval
  isEffect s := (QPEClassicalSource.plusFormula n ψ).isEffect_eval s
    (Syntax.defined_ambientProductFormula (D := QubitD (n+1))
      (fun s : Store n => qpePlusFam n ψ) (fun s => norm_qpePlusFam n ψ hψ) s)

noncomputable def phased : Assn (Store n) (QubitD (n + 1)) where
  op := (QPEClassicalSource.phasedFormula n ψ).eval
  isEffect s := (QPEClassicalSource.phasedFormula n ψ).isEffect_eval s
    (Syntax.defined_ambientProductFormula (D := QubitD (n+1))
      (fun s : Store n => qpePhasedFam n s.2 ψ) (fun s => norm_qpePhasedFam n s.2 ψ hψ) s)

noncomputable def output : Assn (Store n) (QubitD (n + 1)) where
  op := (QPEClassicalSource.outputFormula n ψ).eval
  isEffect s := (QPEClassicalSource.outputFormula n ψ).isEffect_eval s
    (Syntax.defined_ambientProductFormula (D := QubitD (n+1))
      (fun s : Store n => qpeOutFam n s.2 ψ) (fun s => norm_qpeOutFam n s.2 ψ hψ) s)

omit [NeZero n] in
theorem initial_eq : initial n ψ hψ =
    Assn.ofStateFam (fun s : Store n => prodV (QubitD (n + 1)) (W := univ) (qpeInitFam n ψ))
      (fun s => norm_prodV_eq_one _ (norm_qpeInitFam n ψ hψ)) := by
  apply Assn.ext
  funext s
  exact Syntax.eval_ambientProductFormula _ s

omit [NeZero n] in
theorem plus_eq : plus n ψ hψ =
    Assn.ofStateFam (fun s : Store n => prodV (QubitD (n + 1)) (W := univ) (qpePlusFam n ψ))
      (fun s => norm_prodV_eq_one _ (norm_qpePlusFam n ψ hψ)) := by
  apply Assn.ext
  funext s
  exact Syntax.eval_ambientProductFormula _ s

omit [NeZero n] in
theorem phased_eq : phased n ψ hψ =
    Assn.ofStateFam (fun s : Store n => prodV (QubitD (n + 1)) (W := univ) (qpePhasedFam n s.2 ψ))
      (fun s => norm_prodV_eq_one _ (norm_qpePhasedFam n s.2 ψ hψ)) := by
  apply Assn.ext
  funext s
  exact Syntax.eval_ambientProductFormula _ s

omit [NeZero n] in
theorem output_eq : output n ψ hψ =
    Assn.ofStateFam (fun s : Store n => prodV (QubitD (n + 1)) (W := univ) (qpeOutFam n s.2 ψ))
      (fun s => norm_prodV_eq_one _ (norm_qpeOutFam n s.2 ψ hψ)) := by
  apply Assn.ext
  funext s
  exact Syntax.eval_ambientProductFormula _ s

theorem ph_preserves_input : (phCtrl n).Preserves (fun σ => σ.2) := by
  simp [phCtrl, countedProg, Prog.Preserves, counter, QFTClassicalTriple.stageCounter,
    CounterLens.pullbackFst, CounterLens.pullback, StoreLens.fst, CounterLens.fst]

/-- The fixed target frame is independent of the phase witness. -/
noncomputable def targetFrame :=
  prodV (QubitD (n + 1)) (W := univ \ embRange (ctrlEmb n)) (qpeInitFam n ψ)

omit [NeZero n] in
include hψ in
theorem norm_targetFrame : ‖targetFrame n ψ‖ = 1 :=
  norm_prodV_eq_one _ (norm_qpeInitFam n ψ hψ)

omit [NeZero n] in
private theorem outside_target (i : Fin (n + 1)) (hi : i ∈ univ \ embRange (ctrlEmb n)) :
    i = Fin.last n := by
  have hns : ¬ (i : ℕ) < n := by
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_map.mpr
      ⟨⟨i.val, hc⟩, mem_univ _, Fin.ext rfl⟩)
  exact Fin.ext (by have := i.isLt; simp; omega)

omit [NeZero n] in
/-- A pointwise endpoint identity using the existing constant-frame lemma.
Only the counting-register factors vary with the classical store. -/
theorem frame_endpoint
    (f : Store n → Fin (n + 1) → 𝕢) (hf : ∀ σ i, ‖f σ i‖ = 1)
    (hout : ∀ σ, f σ (Fin.last n) = ψ) :
    (Assn.ofStateFam
      (fun σ => prodV (QubitD n) (W := univ) (fun j => f σ j.castSucc))
      (fun σ => norm_prodV_eq_one _ (fun j => hf σ j.castSucc))).embFrame
        (emb := ctrlEmb n) (outerLM (targetFrame n ψ) (targetFrame n ψ))
        (isEffect_outerLM_self (norm_targetFrame n ψ hψ)) =
      Assn.ofStateFam (fun σ => prodV (QubitD (n + 1)) (W := univ) (f σ))
        (fun σ => norm_prodV_eq_one _ (hf σ)) := by
  apply Assn.ext
  funext σ
  have he : targetFrame n ψ =
      prodV (QubitD (n + 1)) (W := univ \ embRange (ctrlEmb n)) (f σ) := by
    apply prodV_congr
    intro i hi
    rw [outside_target n i hi, hout σ]
    simp [qpeInitFam]
  change ((prodA (σT := Store n) (QubitD n) (fun j => f σ j.castSucc)
      (fun j => hf σ j.castSucc)).embFrame (emb := ctrlEmb n)
        (outerLM (targetFrame n ψ) (targetFrame n ψ))
        (isEffect_outerLM_self (norm_targetFrame n ψ hψ))).op σ =
    (prodA (QubitD (n + 1)) (f σ) (hf σ)).op σ
  simp only [he]
  exact congrArg (fun A : Assn (Store n) (QubitD (n + 1)) => A.op σ)
    (Assn.embFrame_prodA (ctrlEmb n) (f σ) (hf σ))

omit [NeZero n] in
/-- Tensor framing the independent IQFT endpoint gives the stored QPE effect. -/
theorem iqft_input_endpoint :
    (QFTClassicalTriple.outputAssn n).embFrame (emb := ctrlEmb n)
      (outerLM (targetFrame n ψ) (targetFrame n ψ))
      (isEffect_outerLM_self (norm_targetFrame n ψ hψ)) = phased n ψ hψ := by
  have hin : (QFTClassicalTriple.outputAssn n) =
      Assn.ofStateFam
        (fun σ : Store n => prodV (QubitD n) (W := univ)
          (fun j => qpePhasedFam n σ.2 ψ j.castSucc))
        (fun σ => norm_prodV_eq_one _ (fun j => norm_qpePhasedFam n σ.2 ψ hψ j.castSucc)) := by
    apply Assn.ext
    funext σ
    simp only [QFTClassicalTriple.outputAssn_eq, Assn.ofStateFam_op,
      fourierState_eq_prodV]
    congr 1 <;> apply congrArg (prodV (QubitD n)) <;> funext j
      <;> exact (qpePhasedFam_castSucc n σ.2 ψ j).symm
  rw [hin, phased_eq]
  exact frame_endpoint n ψ hψ (fun σ => qpePhasedFam n σ.2 ψ)
    (fun σ => norm_qpePhasedFam n σ.2 ψ hψ) (fun σ => qpePhasedFam_last n σ.2 ψ)

omit [NeZero n] in
/-- Tensor framing the independent IQFT endpoint gives the stored QPE effect. -/
theorem iqft_output_endpoint :
    (QFTClassicalTriple.inputAssn n).embFrame (emb := ctrlEmb n)
      (outerLM (targetFrame n ψ) (targetFrame n ψ))
      (isEffect_outerLM_self (norm_targetFrame n ψ hψ)) = output n ψ hψ := by
  have hout : (QFTClassicalTriple.inputAssn n) =
      Assn.ofStateFam
        (fun σ : Store n => prodV (QubitD n) (W := univ)
          (fun j => qpeOutFam n σ.2 ψ j.castSucc))
        (fun σ => norm_prodV_eq_one _ (fun j => norm_qpeOutFam n σ.2 ψ hψ j.castSucc)) := by
    apply Assn.ext
    funext σ
    simp only [QFTClassicalTriple.inputAssn_eq, Assn.ofStateFam_op,
      QFTClassicalTriple.basisState]
    congr 1 <;> apply congrArg (prodV (QubitD n)) <;> funext j
      <;> exact (qpeOutFam_castSucc n σ.2 ψ j).symm
  rw [hout, output_eq]
  exact frame_endpoint n ψ hψ (fun σ => qpeOutFam n σ.2 ψ)
    (fun σ => norm_qpeOutFam n σ.2 ψ hψ) (fun σ => qpeOutFam_last n σ.2 ψ)

/-- Every update preserves the witness, regardless of the quantum state. -/
theorem qpeCir_preserves_input : (qpeCir n U).Preserves (fun σ => σ.2) := by
  simp [qpeCir, phCtrl, kickCir, iqftCtrl, InverseQFTClassicalTriple.iqftRevCir,
    InverseQFTClassicalTriple.iqftIter, InverseQFTClassicalTriple.iqftSub,
    QFTClassicalTriple.revCirc, countedProg, Prog.onReg, Prog.Preserves,
    counter, QFTClassicalTriple.stageCounter, QFTClassicalTriple.rungCounter,
    CounterLens.pullbackFst, CounterLens.pullback, StoreLens.fst,
    CounterLens.fst, CounterLens.snd]

omit [NeZero n] in
/-- At fixed x, both quantum endpoint effects are those of the original QPE. -/
theorem initial_op (σ : Store n) :
    (initial n ψ hψ).op σ =
      (prodA (σT := ℕ) (QubitD (n + 1)) (qpeInitFam n ψ)
        (norm_qpeInitFam n ψ hψ)).op σ.1.1 := by
  rw [initial_eq]
  rfl

omit [NeZero n] in
theorem output_op (σ : Store n) :
    (output n ψ hψ).op σ =
      (prodA (σT := ℕ) (QubitD (n + 1)) (qpeOutFam n σ.2 ψ)
        (norm_qpeOutFam n σ.2 ψ hψ)).op σ.1.1 := by
  rw [output_eq]
  rfl

omit [NeZero n] in
theorem precondition_op (σ : Store n) (he : eigen n U ψ σ) :
    ((initial n ψ hψ).mask (eigen n U ψ)).op σ =
      (prodA (σT := ℕ) (QubitD (n + 1)) (qpeInitFam n ψ)
        (norm_qpeInitFam n ψ hψ)).op σ.1.1 := by
  rw [Assn.mask_op_of_pos he]
  exact initial_op n ψ hψ σ

noncomputable def initialState (σ : Store n) : CQState (Store n) (QubitD (n + 1)) :=
  ⟨σ, ⟨outerLM (prodV (QubitD (n + 1)) (W := univ) (qpeInitFam n ψ))
    (prodV (QubitD (n + 1)) (W := univ) (qpeInitFam n ψ)), isPositive_outerLM_self _⟩⟩

omit [NeZero n] in
/-- Every admissible stored phase has a full-weight intended pure input. -/
theorem precondition_expect_one (σ : Store n) (he : eigen n U ψ σ) :
    expectE ((initial n ψ hψ).mask (eigen n U ψ)).op (initialState n ψ σ) = 1 := by
  have hn := norm_prodV_eq_one (W := univ) (qpeInitFam n ψ) (norm_qpeInitFam n ψ hψ)
  have hin : (⟪prodV (QubitD (n + 1)) (W := univ) (qpeInitFam n ψ),
      prodV (QubitD (n + 1)) (W := univ) (qpeInitFam n ψ)⟫ : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  rw [expectE, expect]
  simp only [initialState]
  rw [Assn.mask_op_of_pos he]
  rw [initial_eq]
  simp only [Assn.ofStateFam_op, trace_outerLM_comp, outerLM_apply, inner_smul_right, hin]
  norm_num

omit [NeZero n] in
/-- Each counting output factor reads the corresponding stored bit. -/
theorem output_readout (σ : Store n) (j : Fin n) :
    qpeOutFam n σ.2 ψ j.castSucc = qbit (σ.2 j) := qpeOutFam_castSucc n σ.2 ψ j


omit [NeZero n] in
/-- A concrete admissible family: identity has exact zero eigenphase. -/
theorem identity_eigen (k : ℕ × ℕ) : eigen n (1 : UnitaryOp 𝕢) ψ (k, fun _ => false) := by
  simp [eigen, natVal]

omit [NeZero n] in
/-- An actual full-weight input instance, not just conditional nonvacuity. -/
theorem identity_precondition_expect_one (k : ℕ × ℕ) :
    expectE ((initial n ψ hψ).mask (eigen n (1 : UnitaryOp 𝕢) ψ)).op
      (initialState n ψ (k, fun _ => false)) = 1 :=
  precondition_expect_one n 1 ψ hψ _ (identity_eigen n ψ k)

end Qhl.QPEClassicalTriple

#print axioms Qhl.QPEClassicalTriple.precondition_expect_one
#print axioms Qhl.QPEClassicalTriple.qpeCir_eq_seq

#print axioms Qhl.QPEClassicalTriple.identity_precondition_expect_one

namespace Qhl.QPEClassicalSource
open Finset QPETriple QPEClassicalTriple
open scoped ComplexInnerProductSpace ComplexOrder
variable (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)

open Syntax

theorem initialFormula_source (φ : Store n → Prop) :
    (initialFormula n ψ).toSource φ = CQAssertion.ofAssn (initial n ψ hψ) φ :=
  QuantumPredicate.toSource_eq_of_eval (initialFormula n ψ)
    (defined_ambientProductFormula _ (fun _ => norm_qpeInitFam n ψ hψ)) (initial n ψ hψ)
    (fun _ => rfl) φ

theorem phasedFormula_source (φ : Store n → Prop) :
    (phasedFormula n ψ).toSource φ = CQAssertion.ofAssn (phased n ψ hψ) φ :=
  QuantumPredicate.toSource_eq_of_eval (phasedFormula n ψ)
    (defined_ambientProductFormula _ (fun s => norm_qpePhasedFam n s.2 ψ hψ)) (phased n ψ hψ)
    (fun _ => rfl) φ

theorem outputFormula_source (φ : Store n → Prop) :
    (outputFormula n ψ).toSource φ = CQAssertion.ofAssn (output n ψ hψ) φ :=
  QuantumPredicate.toSource_eq_of_eval (outputFormula n ψ)
    (defined_ambientProductFormula _ (fun s => norm_qpeOutFam n s.2 ψ hψ)) (output n ψ hψ)
    (fun _ => rfl) φ

include hψ

/-- Call the placed formula theorem, preserving the actual eigenrelation. -/
theorem phFormulaDeriv :
    TotDerivable (initialAssertion n ψ (eigenFormula n U ψ)).toSource
      (QPEClassicalTriple.phCtrl n)
      (plusAssertion n ψ (eigenFormula n U ψ)).toSource := by
  have h0 : qpeInitFam n ψ
      = ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) 0 := by
    rw [ParallelHadamardTriple.phFamOn_zero]
    funext i
    by_cases h : (i : ℕ) < n
    · rw [if_pos (mem_sig_ctrlReg.mpr h)]
      simp only [qpeInitFam]
      rw [if_pos h]
    · rw [if_neg fun hc => h (mem_sig_ctrlReg.mp hc)]
      simp only [qpeInitFam]
      rw [if_neg h]
  have h1 : ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) n
      = qpePlusFam n ψ := by
    rw [ParallelHadamardTriple.phFamOn_full]
    funext i
    by_cases h : (i : ℕ) < n
    · rw [if_pos (mem_sig_ctrlReg.mpr h)]
      simp only [qpePlusFam]
      rw [if_pos h]
    · rw [if_neg fun hc => h (mem_sig_ctrlReg.mp hc)]
      simp only [qpePlusFam]
      rw [if_neg h]
  have h := ParallelHadamardSource.phFormulaDerivOnWith n (ctrlReg n) (counter n)
    (fun _ => ψ) (fun _ => hψ) (eigenFormula n U ψ) (fun _ _ => Iff.rfl)
  refine .conseqDomain ?_ h ?_
  · apply productConsequence (D := QubitD (n+1))
      (fun _ : Store n => qpeInitFam n ψ)
      (fun _ : Store n => ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) 0)
      (fun _ => ParallelHadamardTriple.norm_phFamOn n (ctrlReg n) (fun _ => ψ) (fun _ => hψ) 0)
      _ _ (fun _ h => h)
    intro _ _
    exact congrArg (prodV (QubitD (n+1)) (W := univ)) h0
  · apply productConsequence (D := QubitD (n+1))
      (fun _ : Store n => ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) n)
      (fun _ : Store n => qpePlusFam n ψ)
      (fun _ => norm_qpePlusFam n ψ hψ) _ _ (fun _ h => h.1)
    intro _ _
    exact congrArg (prodV (QubitD (n+1)) (W := univ)) h1

/-- The phase-kickback loop uses the closed product family and local two-cell action. -/
theorem kickFormulaDeriv :
    TotDerivable (plusAssertion n ψ (eigenFormula n U ψ)).toSource
      (QPEClassicalTriple.kickCir n U)
      (phasedAssertion n ψ (eigenFormula n U ψ)).toSource := by
  refine .conseqDomain ?_
    (productLoop (counter n) (fun _ => n) (eigenFormula n U ψ)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (fun k s => qpeKickFam n s.2 ψ k) (fun k s => norm_qpeKickFam n s.2 ψ hψ k)
      (fun _ _ _ => rfl) (.unitary 2 (kickReg n) (QPEClassicalTriple.kickGate n U)) ?_
      (by trivial)) ?_
  · apply productConsequence (D := QubitD (n+1))
      (fun _ : Store n => qpePlusFam n ψ) (fun s : Store n => qpeKickFam n s.2 ψ 0)
      (fun s => norm_qpeKickFam n s.2 ψ hψ 0) _ _ (fun _ h => h)
    intro s _
    rw [qpeKickFam_zero]
  · exact productPair (kickReg n) (QPEClassicalTriple.kickGate n U)
      (φ := .and (eigenFormula n U ψ) (ClassicalFormula.counterBelow (counter n) (fun _ => n)))
      (fun σ => qpeCell n σ.1.1) (fun _ => Fin.last n)
      (fun σ _ => qpeCell_ne_last n σ.1.1)
      (fun σ => control (U ^ 2 ^ (n - 1 - σ.1.1)))
      (fun σ => norm_qpeKickFam n σ.2 ψ hψ (σ.1.1 + 1))
      (fun σ _ => ⟨(Reg.pair _ _ (qpeCell_ne_last n σ.1.1)).inj, rfl⟩)
      (fun σ hσ => by
        have hk : σ.1.1 < n := hσ.2
        have he : eigen n U ψ σ := hσ.1
        change ∃ u v, (control (U ^ 2 ^ (n - 1 - σ.1.1)) :
          EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool))
          (vpair (qpeKickFam n σ.2 ψ σ.1.1 (qpeCell n σ.1.1))
            (qpeKickFam n σ.2 ψ σ.1.1 (Fin.last n))) = vpair u v ∧
          Function.update (Function.update (qpeKickFam n σ.2 ψ σ.1.1)
            (qpeCell n σ.1.1) u) (Fin.last n) v = qpeKickFam n σ.2 ψ (σ.1.1+1)
        refine ⟨phaseKet (qftAngle σ.2 (n - 1 - σ.1.1)), ψ, ?_, ?_⟩
        · have hctrl : qpeKickFam n σ.2 ψ σ.1.1 (qpeCell n σ.1.1) = qplus := by
            rw [qpeCell_of_lt n hk]
            exact qpeKickFam_ctrl n σ.2 ψ ⟨σ.1.1, hk⟩
          rw [hctrl, qpeKickFam_last n σ.2 ψ σ.1.1, ← phaseKet_zero,
            control_pow_vpair_phaseKet U he (2 ^ (n - 1 - σ.1.1)) 0, zero_add,
            phaseKet_kick n σ.2 (show n - 1 - σ.1.1 < n by omega)]
        · rw [qpeCell_of_lt n hk]
          exact qpeKickFam_step n σ.2 ψ ⟨σ.1.1, hk⟩)
  · apply productConsequence (D := QubitD (n+1))
      (fun s : Store n => qpeKickFam n s.2 ψ n) (fun s : Store n => qpePhasedFam n s.2 ψ)
      (fun s => norm_qpePhasedFam n s.2 ψ hψ) _ _ (fun _ h => h)
    intro s _
    rw [qpeKickFam_full]

/-- The source frame rule transports the new inverse-QFT formula proof. -/
theorem iqftCtrlFormulaDeriv :
    TotDerivable (iqftInputAssertion n ψ).toSource
      (QPEClassicalTriple.iqftCtrl n)
      (iqftOutputAssertion n ψ).toSource := by
  apply productFrame (ctrlEmb n)
    (fun s : Store n => qpePhasedFam n s.2 ψ)
    (fun s : Store n => qpeOutFam n s.2 ψ) (qpeInitFam n ψ)
    (fun s => norm_qpePhasedFam n s.2 ψ hψ)
    (fun s => norm_qpeOutFam n s.2 ψ hψ) (norm_qpeInitFam n ψ hψ)
  · intro s i hi
    rw [outside_target n i hi, qpePhasedFam_last]
    simp [qpeInitFam]
  · intro s i hi
    rw [outside_target n i hi, qpeOutFam_last]
    simp [qpeInitFam]
  · simpa only [ctrlEmb, Function.Embedding.coeFn_mk, qpePhasedFam_castSucc,
      qpeOutFam_castSucc, InverseQFTClassicalSource.inputFormula,
      InverseQFTClassicalSource.outputFormula, InverseQFTClassicalSource.inputAssertion,
      InverseQFTClassicalSource.outputAssertion, AssertionFormula.toSource, ClassicalFormula.eval] using
      InverseQFTClassicalSource.iqftRevFormulaDeriv n

/-- Formula-based composition of preparation, kickback, and the verified IQFT call. -/
theorem qpeFormulaDeriv :
    TotDerivable (initialAssertion n ψ (eigenFormula n U ψ)).toSource
      (QPEClassicalTriple.qpeCir n U) (iqftOutputAssertion n ψ).toSource := by
  refine (phFormulaDeriv n U ψ hψ).seq ((kickFormulaDeriv n U ψ hψ).seq
    (.conseqDomain ?_ (iqftCtrlFormulaDeriv n ψ hψ) (CQAssertion.domainEntails_refl _)))
  exact QuantumPredicate.domainEntails_of_eval _ _ _ _
    (fun _ h => ⟨trivial, h.2⟩) (fun _ _ => le_rfl)

/-- Semantic call compatibility for existing library clients. -/
theorem qpeDeriv :
    TotDerivable (CQAssertion.ofAssn (initial n ψ hψ) (eigen n U ψ))
      (QPEClassicalTriple.qpeCir n U)
      (CQAssertion.ofAssn (output n ψ hψ) (fun _ => True)) := by
  have h := qpeFormulaDeriv n U ψ hψ
  simp only [initialAssertion, plusAssertion, phasedAssertion, outputAssertion,
    iqftOutputAssertion, AssertionFormula.toSource] at h
  rw [initialFormula_source n ψ hψ, outputFormula_source n ψ hψ] at h
  exact h

theorem qpeValid : validTot ((initial n ψ hψ).mask (eigen n U ψ))
    (QPEClassicalTriple.qpeCir n U) (output n ψ hψ) := by
  have h := (qpeDeriv n U ψ hψ).sound
  rw [CQAssertion.toAssn_ofAssn_true, CQAssertion.toAssn_ofAssn] at h
  exact h

end Qhl.QPEClassicalSource

#print axioms Qhl.QPEClassicalSource.qpeDeriv
#print axioms Qhl.QPEClassicalSource.qpeValid

namespace Qhl.QPEClassicalTriple
open Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)
theorem qpeValid :
    validTot ((initial n ψ hψ).mask (eigen n U ψ)) (qpeCir n U) (output n ψ hψ) := by
  exact QPEClassicalSource.qpeValid n U ψ hψ
end Qhl.QPEClassicalTriple
