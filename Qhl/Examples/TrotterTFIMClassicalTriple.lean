import Qhl.Logic.Syntax.ProductRules
import Qhl.Logic.Source.PreservedScalar
import Qhl.Logic.Source.StateApproximation
import Qhl.Examples.TrotterTFIMTriple
import Qhl.Logic.StateApproximation
import Qhl.Program.StoreLens
import Qhl.Register.TFIMIdeal
import Qhl.Logic.Syntax.AffineStateRules
import Qhl.Logic.Syntax.CoherentProductState

/-!
# TFIM with read-only classical inputs

The quantum world size `n` is fixed. All other numerical inputs, including the
nonnegative requested error tolerance, live in the classical store alongside the two counters.
The program below is made of literal source counted `while` loops.
-/
namespace Qhl.TrotterTFIMClassical
open Qhl Finset TrotterTFIM
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal

structure Params (n : ℕ) where
  N : ℕ
  θ : ℝ
  ca : Fin n → ℝ
  cb : Fin (n - 1) → ℝ
  ε : ℝ≥0

abbrev Store (n : ℕ) := Params n × (ℕ × ℕ)

variable (n : ℕ) [NeZero n]

def outerCounter : CounterLens (Store n) where
  get σ := σ.2.1
  set σ k := (σ.1, k, σ.2.2)
  get_set _ _ := rfl

def innerCounter : CounterLens (Store n) where
  get σ := σ.2.2
  set σ k := (σ.1, σ.2.1, k)
  get_set _ _ := rfl

def xReg : RegExpr (Store n) (QubitL n) 1 := fun σ => TrotterTFIM.xReg n σ.2
def zzReg : RegExpr (Store n) (QubitL n) 2 := fun σ => TrotterTFIM.zzReg n σ.2
noncomputable def xGate (σ : Store n) :=
  TrotterTFIM.xGateE n σ.1.N σ.1.θ σ.1.ca σ.2
noncomputable def zzGate (σ : Store n) :=
  TrotterTFIM.zzGateE n σ.1.N σ.1.θ σ.1.cb σ.2
noncomputable def xLayer : Prog (Store n) (QubitD n) :=
  countedProg (innerCounter n) (fun _ => n) (.unitary 1 (xReg n) (xGate n))
noncomputable def zzLayer : Prog (Store n) (QubitD n) :=
  countedProg (innerCounter n) (fun _ => n - 1) (.unitary 2 (zzReg n) (zzGate n))
noncomputable def slice : Prog (Store n) (QubitD n) := (xLayer n).seq (zzLayer n)
noncomputable def tfimProg : Prog (Store n) (QubitD n) :=
  countedProg (outerCounter n) (fun σ => σ.1.N) (slice n)

variable (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1)

noncomputable def state (k : ℕ) (σ : Store n) :=
  sW n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ k
noncomputable def xState (k : ℕ) (σ : Store n) :=
  chi1 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 k
noncomputable def zzState (k : ℕ) (σ : Store n) :=
  chi2 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 k

omit [NeZero n] in
include hψ in
theorem norm_state (k : ℕ) (σ : Store n) : ‖state n ψ k σ‖ = 1 :=
  norm_sW n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ hψ k
omit [NeZero n] in
include hψ in
theorem norm_xState (k : ℕ) (σ : Store n) : ‖xState n ψ k σ‖ = 1 :=
  norm_chi1 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ hψ σ.2.1 k
omit [NeZero n] in
include hψ in
theorem norm_zzState (k : ℕ) (σ : Store n) : ‖zzState n ψ k σ‖ = 1 :=
  norm_chi2 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ hψ σ.2.1 k

noncomputable def exactPre : Assn (Store n) (QubitD n) := Assn.ofState ψ hψ
noncomputable def exactPost : Assn (Store n) (QubitD n) :=
  Assn.ofStateFam (fun σ => state n ψ σ.1.N σ) (fun σ => norm_state n ψ hψ _ σ)

/-- Every classical assignment preserves every numerical input, including ε. -/
theorem preserves_params : (tfimProg n).Preserves (fun σ => σ.1) := by
  simp [tfimProg, slice, xLayer, zzLayer, countedProg, Prog.Preserves,
    outerCounter, innerCounter]

/-- Specializing reads to a fixed input tuple recovers the original program.
The lens is used only for this syntactic equality, not to prove the new triple. -/
def fixedInputs (p : Params n) : StoreLens (ℕ × ℕ) (Store n) where
  get ij := (p, ij)
  put _ σ := σ.2

theorem fixedInputs_program (p : Params n) :
    (tfimProg n).mapStore (fixedInputs n p) =
      TrotterTFIM.tfimProg n p.N p.θ p.ca p.cb := rfl

/-- The actual classical precondition, evaluated from the current store. -/
noncomputable def good (p : Params n) : Prop :=
  p.N ≠ 0 ∧ trotterErrorBound n p.ca p.cb p.N p.θ ≤ (p.ε : ℝ)

/-- The nonnegative requested precision, read from the classical store. -/
def tolerance (σ : Store n) : ℝ := σ.1.ε

omit [NeZero n] in
theorem tolerance_nonneg (σ : Store n) : 0 ≤ tolerance n σ := σ.1.ε.property

noncomputable def target (σ : Store n) := evolution n σ.1.ca σ.1.cb σ.1.θ ψ
omit [NeZero n] in
include hψ in
theorem norm_target (σ : Store n) : ‖target n ψ σ‖ = 1 := by
  exact (norm_evolution n σ.1.ca σ.1.cb σ.1.θ ψ).trans hψ

noncomputable def approxPre : Assn (Store n) (QubitD n) :=
  ((exactPre n ψ hψ).mask fun σ => good n σ.1).scaledBy
    (fun σ => (1 + tolerance n σ)⁻¹)
    (fun σ => approxCoeff_nonneg (tolerance_nonneg n σ))
    (fun σ => approxCoeff_le_one (tolerance_nonneg n σ))

noncomputable def approxPost : Assn (Store n) (QubitD n) :=
  (Assn.ofStateFam (target n ψ) (norm_target n ψ hψ)).approxBy
    (tolerance n) (tolerance_nonneg n)

omit [NeZero n] in
/-- The precondition reads the requested precision from an admissible store. -/
theorem approxPre_op (σ : Store n) (hσ : good n σ.1) :
    (approxPre n ψ hψ).op σ = (((1 + (σ.1.ε : ℝ))⁻¹ : ℝ) : ℂ) • outerLM ψ ψ := by
  rw [approxPre, Assn.scaledBy_op, Assn.mask_op_of_pos (A := exactPre n ψ hψ)
    (φ := fun τ : Store n => good n τ.1) (σ := σ) hσ]
  rfl

omit [NeZero n] in
theorem approxPost_op (σ : Store n) :
    (approxPost n ψ hψ).op σ = (((1 + (σ.1.ε : ℝ))⁻¹ : ℝ) : ℂ) •
      (outerLM (target n ψ σ) (target n ψ σ) + (σ.1.ε : ℂ) • 1) := by
  simp only [approxPost, Assn.approxBy_op_eq, Assn.ofStateFam_op, tolerance]

omit [NeZero n] in
/-- Fixing the stored inputs recovers the old approximate precondition
at every counter pair satisfying the new classical mask. -/
theorem fixedInputs_pre (p : Params n) (ij : ℕ × ℕ) (hp : good n p) :
    (approxPre n ψ hψ).op (p, ij) =
      (TrotterTFIM.PpreApprox n ψ hψ p.ε p.ε.property).op ij := by
  rw [approxPre_op n ψ hψ (p, ij) hp]
  rfl

omit [NeZero n] in
/-- The store-indexed target effect specializes to the original effect. -/
theorem fixedInputs_post (p : Params n) (ij : ℕ × ℕ) :
    (approxPost n ψ hψ).op (p, ij) =
      (TrotterTFIM.QpostApprox n p.θ p.ca p.cb ψ hψ p.ε p.ε.property).op ij := rfl

noncomputable def inputState (p : Params n) : CQState (Store n) (QubitD n) :=
  ⟨(p, 0, 0), ⟨outerLM ψ ψ, isPositive_outerLM_self ψ⟩⟩

omit [NeZero n] in
/-- The precondition accepts every admissible parameter tuple with positive
weight on its intended pure input. -/
theorem approxPre_expect (p : Params n) (hp : good n p) :
    expectE (approxPre n ψ hψ).op (inputState n ψ p) =
      ENNReal.ofReal ((1 + (p.ε : ℝ))⁻¹) := by
  have hin : (⟪ψ, ψ⟫ : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  rw [expectE, expect, approxPre_op n ψ hψ _ hp]
  simp only [inputState, trace_outerLM_comp, LinearMap.smul_apply, outerLM_apply,
    inner_smul_right, hin, mul_one, Complex.ofReal_re]

omit [NeZero n] in
theorem approxPre_expect_pos (p : Params n) (hp : good n p) :
    0 < expectE (approxPre n ψ hψ).op (inputState n ψ p) := by
  rw [approxPre_expect n ψ hψ p hp, ENNReal.ofReal_pos]
  have he : 0 ≤ (p.ε : ℝ) := p.ε.property
  positivity

omit [NeZero n] in
/-- For every nonzero count and every Hamiltonian, the proved error bound
itself supplies an admissible stored tolerance. -/
theorem good_with_bound (p : Params n) (hN : p.N ≠ 0) :
    good n { p with ε := ⟨trotterErrorBound n p.ca p.cb p.N p.θ,
      trotterErrorBound_nonneg n p.ca p.cb p.N p.θ⟩ } := ⟨hN, le_rfl⟩

end Qhl.TrotterTFIMClassical

#print axioms Qhl.TrotterTFIMClassical.fixedInputs_program
#print axioms Qhl.TrotterTFIMClassical.fixedInputs_pre
#print axioms Qhl.TrotterTFIMClassical.fixedInputs_post
#print axioms Qhl.TrotterTFIMClassical.approxPre_expect_pos

/-! # Stored-input TFIM through source derivations -/
namespace Qhl.TrotterTFIMClassical
open Qhl Finset TrotterTFIM
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal
variable (n : ℕ) [NeZero n]
variable (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1)

/-- The layers preserve identity and the read-only classical inputs. -/
theorem sliceIdentitySource (φ : Params n → ℕ → Prop) :
    TotDerivable (CQAssertion.identity (D := QubitD n) (fun σ => φ σ.1 σ.2.1))
      (slice n) (CQAssertion.identity (D := QubitD n) (fun σ => φ σ.1 σ.2.1)) := by
  apply TotDerivable.seq (B := CQAssertion.identity (D := QubitD n) (fun σ => φ σ.1 σ.2.1))
  · exact TotDerivable.countedIdentity (innerCounter n) (fun _ => n) (fun σ => φ σ.1 σ.2.1)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) _
      (TotDerivable.unitary_identity _ _ _ (fun _ _ _ _ _ => Subsingleton.elim _ _))
      (by trivial)
  · apply TotDerivable.countedIdentity (innerCounter n) (fun _ => n - 1) (fun σ => φ σ.1 σ.2.1)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) _
    · exact TotDerivable.unitary_identity _ _ _ (fun σ hσ =>
        (Reg.pair _ _ (zzCells_ne n hσ.2)).inj)
    · trivial

/-- Total termination and preservation of every predicate on the read-only
inputs, independently of the quantum input state. -/
theorem identitySourceDeriv (φ : Params n → Prop) :
    TotDerivable (CQAssertion.identity (D := QubitD n) (fun σ => φ σ.1))
      (tfimProg n) (CQAssertion.identity (D := QubitD n) (fun σ => φ σ.1)) :=
  TotDerivable.countedIdentity (outerCounter n) (fun σ => σ.1.N) (fun σ => φ σ.1)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) _
    (sliceIdentitySource n (fun p i => φ p ∧ i < p.N))
    (by simp [slice, xLayer, zzLayer, countedProg, Prog.PreservesParameters, outerCounter,
        innerCounter])


open Syntax
section ExactFormula
include hψ

theorem xFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφ : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (stateAssertion n (xState n ψ 0) φ).toSource (xLayer n)
      (stateAssertion n (xState n ψ (n)) φ).toSource := by
  apply stateLoop n (innerCounter n) (fun _ => n) φ hφ (fun _ _ => rfl)
    (xState n ψ) (norm_xState n ψ hψ) (fun _ _ _ => rfl)
    (.unitary _ (xReg n) (xGate n))
  · refine stateUnitary n (xReg n) (xGate n) _ _
      (.and φ (ClassicalFormula.counterBelow (innerCounter n) (fun _ => n))) ?_
    intro σ hσ
    have hk : σ.2.2 < n := hσ.2
    refine ⟨fun a b _ => Subsingleton.elim a b, ?_⟩
    change Qhl.xGate n σ.1.ca (σ.1.θ / (σ.1.N : ℝ)) (cell n σ.2.2)
        (chi1 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 σ.2.2) = _
    rw [show cell n σ.2.2 = ⟨σ.2.2, hk⟩ from cell_eq_mk n hk]
    exact chi1_succ n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 ⟨σ.2.2, hk⟩
  · trivial

theorem zzFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφ : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (stateAssertion n (zzState n ψ 0) φ).toSource (zzLayer n)
      (stateAssertion n (zzState n ψ (n-1)) φ).toSource := by
  apply stateLoop n (innerCounter n) (fun _ => n-1) φ hφ (fun _ _ => rfl)
    (zzState n ψ) (norm_zzState n ψ hψ) (fun _ _ _ => rfl)
    (.unitary _ (zzReg n) (zzGate n))
  · refine stateUnitary n (zzReg n) (zzGate n) _ _
      (.and φ (ClassicalFormula.counterBelow (innerCounter n) (fun _ => n-1))) ?_
    intro σ hσ
    have hk : σ.2.2 < n - 1 := hσ.2
    have hne := zzCells_ne n hk
    refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
    change regLift (Reg.pair (cell n σ.2.2) (cell n (σ.2.2 + 1)) hne)
        (TrotterTFIM.zzGateE n σ.1.N σ.1.θ σ.1.cb σ.2)
        (chi2 n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 σ.2.2) = _
    rw [show TrotterTFIM.zzGateE n σ.1.N σ.1.θ σ.1.cb σ.2 =
        pairGate (D := QubitD n) (cell n σ.2.2) (cell n (σ.2.2 + 1)) hne
          (Rzz (2 * σ.1.cb ⟨σ.2.2, hk⟩ * (σ.1.θ / (σ.1.N : ℝ)))) from by
            simp only [TrotterTFIM.zzGateE, dif_pos hk],
      zzLift_eq n σ.1.cb (σ.1.θ / (σ.1.N : ℝ)) ⟨σ.2.2, hk⟩ hne
        (Fin.ext (cell_val n (by omega))) (Fin.ext (cell_val n (by omega)))]
    exact chi2_succ n σ.1.N σ.1.θ σ.1.ca σ.1.cb ψ σ.2.1 ⟨σ.2.2, hk⟩
  · trivial

theorem sliceFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφ : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (stateAssertion n (fun s => state n ψ s.2.1 s) φ).toSource
      (slice n)
      (stateAssertion n (fun s => state n ψ (s.2.1+1) s) φ).toSource := by
  refine .seq (.conseqDomain ?_ (xFormulaDeriv n ψ hψ φ hφ) ?_)
    (.conseqDomain (CQAssertion.domainEntails_refl _) (zzFormulaDeriv n ψ hψ φ hφ) ?_)
  · exact stateConsequence n _ _ _ _ (fun _ h => h)
      (fun s _ => (chi1_zero n s.1.N s.1.θ s.1.ca s.1.cb ψ s.2.1).symm)
  · exact stateConsequence n _ _ _ _ (fun _ h => h)
      (fun s _ => chi1_top n s.1.N s.1.θ s.1.ca s.1.cb ψ s.2.1)
  · exact stateConsequence n _ _ _ _ (fun _ h => h) (fun s _ => chi2_top n s.1.N s.1.θ s.1.ca s.1.cb ψ s.2.1)

theorem exactFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφo : ∀ s k, φ.eval ((outerCounter n).set s k) ↔ φ.eval s)
    (hφi : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (stateAssertion n (state n ψ 0) φ).toSource (tfimProg n)
      (stateAssertion n (fun s => state n ψ ((fun s => s.1.N) s) s) φ).toSource := by
  apply stateLoop n (outerCounter n) (fun s => s.1.N) φ hφo (fun _ _ => rfl)
    (state n ψ) (norm_state n ψ hψ) (fun _ _ _ => rfl) (slice n)
  · exact sliceFormulaDeriv n ψ hψ
      (.and φ (ClassicalFormula.counterBelow (outerCounter n) (fun s => s.1.N))) (fun s k => by
        change (φ.eval ((innerCounter n).set s k) ∧ _) ↔ (φ.eval s ∧ _)
        rw [hφi]; rfl)
  · simp [slice, xLayer, zzLayer, countedProg, Prog.PreservesParameters,
      outerCounter, innerCounter]

theorem exactSourceDeriv (φ : Params n → Prop) :
    TotDerivable (CQAssertion.ofAssn (exactPre n ψ hψ) (fun s => φ s.1)) (tfimProg n)
      (CQAssertion.ofAssn (exactPost n ψ hψ) (fun s => φ s.1)) := by
  have h := exactFormulaDeriv n ψ hψ (.relation "parameter condition" φ (.parameter "parameters" Prod.fst))
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  rw [stateAssertion_source _ _ (norm_state n ψ hψ 0),
    stateAssertion_source n (fun s : Store n => state n ψ s.1.N s)
      (fun s : Store n => norm_state n ψ hψ s.1.N s)] at h
  simpa only [exactPre, exactPost, state, sW_zero,
    Assn.ofState, Assn.ofStateFam, ClassicalFormula.eval, ClassicalTerm.eval] using h

theorem scaledSourceDeriv (φ : Params n → Prop)
    (a : Params n → ℝ) (ha0 : ∀ p, 0 ≤ a p) (ha1 : ∀ p, a p ≤ 1) :
    TotDerivable (CQAssertion.ofAssn ((exactPre n ψ hψ).scaledBy (fun σ => a σ.1) (fun σ
        => ha0 σ.1) (fun σ => ha1 σ.1)) (fun σ => φ σ.1)) (tfimProg n)
      (CQAssertion.ofAssn ((exactPost n ψ hψ).scaledBy (fun σ => a σ.1) (fun σ => ha0 σ.1)
        (fun σ => ha1 σ.1)) (fun σ => φ σ.1)) := by
  apply (exactSourceDeriv n ψ hψ φ).scaledBy
    (fun s => a s.1) (fun s => ha0 s.1) (fun s => ha1 s.1)
  simp [tfimProg, slice, xLayer, zzLayer, countedProg, Prog.PreservesParameters,
    outerCounter, innerCounter]


end ExactFormula

/-- The exact original masked semantic endpoints, through source soundness. -/
theorem exactSourceValid (φ : Params n → Prop) :
    validTot ((exactPre n ψ hψ).mask (fun σ => φ σ.1)) (tfimProg n)
      ((exactPost n ψ hψ).mask (fun σ => φ σ.1)) := by
  simpa only [CQAssertion.toAssn_ofAssn] using (exactSourceDeriv n ψ hψ φ).sound

/-- The original identity-predicate triple, through source soundness. -/
theorem identitySourceValid (φ : Params n → Prop) :
    validTot ((Assn.one : Assn (Store n) (QubitD n)).mask fun σ => φ σ.1)
      (tfimProg n) (Assn.one.mask fun σ => φ σ.1) := by
  simpa only [CQAssertion.identity_toAssn] using (identitySourceDeriv n φ).sound

/-- The one-slice error, before iteration by the source loop rule. -/
noncomputable def stepError (σ : Store n) : ℝ :=
  trotterErrorBound n σ.1.ca σ.1.cb 1 (σ.1.θ / σ.1.N)

theorem stepError_nonneg (σ : Store n) : 0 ≤ stepError n σ :=
  trotterErrorBound_nonneg n σ.1.ca σ.1.cb 1 _

noncomputable def coefficient (σ : Store n) : ℝ := (1 + (σ.1.ε : ℝ))⁻¹

theorem coefficient_nonneg (σ : Store n) : 0 ≤ coefficient n σ :=
  approxCoeff_nonneg σ.1.ε.property

/-- A total extension of the budget; on admissible loop counters it is `k e1`. -/
noncomputable def budget (k : ℕ) (σ : Store n) : ℝ :=
  min (σ.1.ε : ℝ) ((k : ℝ) * stepError n σ)

theorem budget_nonneg (k : ℕ) (σ : Store n) : 0 ≤ budget n k σ :=
  le_min σ.1.ε.property (mul_nonneg (Nat.cast_nonneg _) (stepError_nonneg n σ))

theorem budget_le (k : ℕ) (σ : Store n) : budget n k σ ≤ (σ.1.ε : ℝ) :=
  min_le_left _ _

theorem coefficient_budget_le (k : ℕ) (σ : Store n) :
    coefficient n σ + coefficient n σ * budget n k σ ≤ 1 := by
  have he : 0 < 1 + (σ.1.ε : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one σ.1.ε.property
  calc
    _ = coefficient n σ * (1 + budget n k σ) := by ring
    _ ≤ coefficient n σ * (1 + (σ.1.ε : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (budget_le n k σ))
        (coefficient_nonneg n σ)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt he)

theorem total_stepError (σ : Store n) (hN : σ.1.N ≠ 0) :
    (σ.1.N : ℝ) * stepError n σ =
      trotterErrorBound n σ.1.ca σ.1.cb σ.1.N σ.1.θ := by
  have hn : (σ.1.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  dsimp [stepError, trotterErrorBound]
  push_cast
  field_simp

theorem budget_eq (k : ℕ) (σ : Store n) (hg : good n σ.1) (hk : k ≤ σ.1.N) :
    budget n k σ = (k : ℝ) * stepError n σ := by
  apply min_eq_right
  calc
    _ ≤ (σ.1.N : ℝ) * stepError n σ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (stepError_nonneg n σ)
    _ ≤ (σ.1.ε : ℝ) := by rw [total_stepError n σ hg.1]; exact hg.2

/-- The specification's ideal state at a mathematical time, independent of the circuit. -/
noncomputable def idealState (k : ℕ) (σ : Store n) :=
  evolution n σ.1.ca σ.1.cb ((k : ℝ) * (σ.1.θ / σ.1.N)) ψ

include hψ in
theorem norm_idealState (k : ℕ) (σ : Store n) : ‖idealState n ψ k σ‖ = 1 :=
  (norm_evolution n σ.1.ca σ.1.cb _ ψ).trans hψ

noncomputable def idealX (k : ℕ) (σ : Store n) :=
  xEvolution n σ.1.ca (σ.1.θ / σ.1.N) k (idealState n ψ σ.2.1 σ)

noncomputable def idealZZ (k : ℕ) (σ : Store n) :=
  zzEvolution n σ.1.cb (σ.1.θ / σ.1.N) k
    (xEvolution n σ.1.ca (σ.1.θ / σ.1.N) n (idealState n ψ σ.2.1 σ))

include hψ in
theorem norm_idealX (k : ℕ) (σ : Store n) : ‖idealX n ψ k σ‖ = 1 :=
  (norm_xEvolution n σ.1.ca _ k _).trans (norm_idealState n ψ hψ _ σ)

include hψ in
theorem norm_idealZZ (k : ℕ) (σ : Store n) : ‖idealZZ n ψ k σ‖ = 1 :=
  (norm_zzEvolution n σ.1.cb _ k _).trans (norm_idealX n ψ hψ n σ)

open Syntax

noncomputable def goodFormula : ClassicalFormula (Store n) (QubitD n) :=
  .and (.relation "nonzero step count" (fun p : Params n => p.N ≠ 0)
      (.parameter "parameters" (fun s => s.1)))
    (.relation "Trotter error bound" (fun p : Params n =>
      trotterErrorBound n p.ca p.cb p.N p.θ ≤ (p.ε : ℝ))
      (.parameter "parameters" (fun s => s.1)))

/-- The supplied input is a coherent sum of explicit computational-basis tensors. -/
noncomputable def inputStateFormula : FormalState (Store n) (QubitD n) (fun _ => univ) :=
  FormalState.qubitVector n (fun _ => ψ)

theorem inputStateFormula_eval (s : Store n) : (inputStateFormula n ψ).eval s = ψ :=
  FormalState.eval_qubitVector n (fun _ : Store n => ψ) s

noncomputable def inputFormula : QuantumPredicate (Store n) (QubitD n) (fun _ => univ) :=
  .state (inputStateFormula n ψ)

include hψ in
theorem inputFormula_defined (s : Store n) : (inputFormula n ψ).Defined s :=
  FormalState.defined_qubitVector n (fun _ : Store n => ψ) (fun _ => hψ) s

theorem inputFormula_eval (s : Store n) : (inputFormula n ψ).eval s = outerLM ψ ψ := by
  change outerLM ((inputStateFormula n ψ).eval s) ((inputStateFormula n ψ).eval s) = _
  rw [inputStateFormula_eval]

private theorem unitary_of_norm (T : EndM (QubitD n) univ)
    (hT : ∀ v, ‖T v‖ = ‖v‖) : IsUnitary T := by
  have hi : IsIsometryOp T := (LinearMap.norm_map_iff_inner_map_map T).mp hT
  exact isUnitary_of_adjoint_comp_self hi.adjoint_comp_self

/-- Independent Hamiltonian exponentials act on the explicit input operand. -/
noncomputable abbrev evolvedFormula (T : Store n → EndM (QubitD n) univ)
    (hT : ∀ s v, ‖T s v‖ = ‖v‖) :=
  QuantumPredicate.sandwich T (fun s => (unitary_of_norm n (T s) (hT s)).2.le)
    (inputFormula n ψ)

theorem evolvedFormula_eval (T : Store n → EndM (QubitD n) univ)
    (hT : ∀ s v, ‖T s v‖ = ‖v‖) (s : Store n) :
    (evolvedFormula n ψ T hT).eval s = outerLM (T s ψ) (T s ψ) := by
  exact QuantumPredicate.eval_sandwich_of_eval _ _ _ s ψ (inputFormula_eval n ψ s)

noncomputable abbrev idealPureFormula (k : Store n → ℕ) :=
  evolvedFormula n ψ (fun s => evolution n s.1.ca s.1.cb ((k s : ℝ) * (s.1.θ / s.1.N)))
    (fun s v => norm_evolution n s.1.ca s.1.cb _ v)

noncomputable abbrev xPureFormula (k : Store n → ℕ) :=
  QuantumPredicate.sandwich
    (fun s : Store n => xEvolution n s.1.ca (s.1.θ / s.1.N) (k s))
    (fun s => (unitary_of_norm n _ (norm_xEvolution n s.1.ca _ (k s))).2.le)
    (idealPureFormula n ψ (fun s => s.2.1))

noncomputable abbrev zzPureFormula (k : Store n → ℕ) :=
  QuantumPredicate.sandwich
    (fun s : Store n => zzEvolution n s.1.cb (s.1.θ / s.1.N) (k s))
    (fun s => (unitary_of_norm n _ (norm_zzEvolution n s.1.cb _ (k s))).2.le)
    (xPureFormula n ψ (fun _ => n))

theorem idealPureFormula_eval (k : Store n → ℕ) (s : Store n) :
    (idealPureFormula n ψ k).eval s =
      outerLM (idealState n ψ (k s) s) (idealState n ψ (k s) s) :=
  evolvedFormula_eval n ψ _ _ s

theorem xPureFormula_eval (k : Store n → ℕ) (s : Store n) :
    (xPureFormula n ψ k).eval s = outerLM (idealX n ψ (k s) s) (idealX n ψ (k s) s) := by
  exact QuantumPredicate.eval_sandwich_of_eval _ _ _ s _ (idealPureFormula_eval n ψ _ s)

theorem zzPureFormula_eval (k : Store n → ℕ) (s : Store n) :
    (zzPureFormula n ψ k).eval s = outerLM (idealZZ n ψ (k s) s) (idealZZ n ψ (k s) s) := by
  exact QuantumPredicate.eval_sandwich_of_eval _ _ _ s _ (xPureFormula_eval n ψ _ s)

noncomputable abbrev budgetFormula
    (A : QuantumPredicate (Store n) (QubitD n) (fun _ => univ)) (k : Store n → ℕ) :=
  A.affine (coefficient n) (fun s => coefficient n s * budget n (k s) s)
    (coefficient_nonneg n)
    (fun s => mul_nonneg (coefficient_nonneg n s) (budget_nonneg n _ s))
    (fun s => coefficient_budget_le n _ s)

noncomputable abbrev idealFormula (k : Store n → ℕ) :=
  budgetFormula n (idealPureFormula n ψ k) k
noncomputable abbrev xFormula (k : Store n → ℕ) :=
  budgetFormula n (xPureFormula n ψ k) (fun s => s.2.1)
noncomputable abbrev zzFormula (k : Store n → ℕ) :=
  budgetFormula n (zzPureFormula n ψ k) (fun s => s.2.1)

/-- Complete assertions at the closed ideal-time and layer cuts. -/
noncomputable abbrev idealAssertion (φ : ClassicalFormula (Store n) (QubitD n))
    (k : Store n → ℕ) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, idealFormula n ψ k⟩

noncomputable abbrev xAssertion (φ : ClassicalFormula (Store n) (QubitD n))
    (k : Store n → ℕ) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, xFormula n ψ k⟩

noncomputable abbrev zzAssertion (φ : ClassicalFormula (Store n) (QubitD n))
    (k : Store n → ℕ) : AssertionFormula (Store n) (QubitD n) :=
  ⟨φ, fun _ => univ, zzFormula n ψ k⟩

/-- The loop guard retains the admissibility formula and the two counter reads. -/
noncomputable abbrev sliceCondition : ClassicalFormula (Store n) (QubitD n) :=
  .and (goodFormula n) (ClassicalFormula.counterBelow (outerCounter n) (fun s => s.1.N))

noncomputable abbrev loopInvariantFormula : AssertionFormula (Store n) (QubitD n) :=
  idealAssertion n ψ (goodFormula n) (fun s => s.2.1)

noncomputable abbrev slicePreFormula : AssertionFormula (Store n) (QubitD n) :=
  (loopInvariantFormula n ψ).andClassical
    (ClassicalFormula.counterBelow (outerCounter n) (fun s => s.1.N))

/-- Only the quantum time advances before the program increments its counter. -/
noncomputable abbrev slicePostFormula : AssertionFormula (Store n) (QubitD n) :=
  ((loopInvariantFormula n ψ).subst
    (fun s => (outerCounter n).set s (s.2.1 + 1))).andClassical
      (ClassicalFormula.counterBelow (outerCounter n) (fun s => s.1.N))

theorem idealFormula_eval (k : Store n → ℕ) (s : Store n) :
    (idealFormula n ψ k).eval s =
      (coefficient n s : ℂ) • outerLM (idealState n ψ (k s) s) (idealState n ψ (k s) s) +
        ((coefficient n s * budget n (k s) s : ℝ) : ℂ) • 1 := by
  rw [QuantumPredicate.eval_affine, idealPureFormula_eval]

theorem xFormula_eval (k : Store n → ℕ) (s : Store n) :
    (xFormula n ψ k).eval s =
      (coefficient n s : ℂ) • outerLM (idealX n ψ (k s) s) (idealX n ψ (k s) s) +
        ((coefficient n s * budget n (s.2.1) s : ℝ) : ℂ) • 1 := by
  rw [QuantumPredicate.eval_affine, xPureFormula_eval]

theorem zzFormula_eval (k : Store n → ℕ) (s : Store n) :
    (zzFormula n ψ k).eval s =
      (coefficient n s : ℂ) • outerLM (idealZZ n ψ (k s) s) (idealZZ n ψ (k s) s) +
        ((coefficient n s * budget n (s.2.1) s : ℝ) : ℂ) • 1 := by
  rw [QuantumPredicate.eval_affine, zzPureFormula_eval]

include hψ in
/-- The transverse-field loop preserves the explicit affine budget. -/
theorem idealXFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφ : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (idealAssertion n ψ φ (fun s => s.2.1)).toSource
      (xLayer n) (zzAssertion n ψ φ (fun _ => 0)).toSource := by
  refine .conseqDomain ?_
    (QuantumPredicate.countedClosed
      (hF := by intros; simp [inputFormula_defined n ψ hψ])
      (innerCounter n) n φ
      (fun k => (xAssertion n ψ φ k).quantum)
      (fun k s v => by simp only [xFormula_eval n ψ] <;> rfl)
      (.unitary 1 (xReg n) (xGate n)) hφ ?_ (by trivial)) ?_
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h; exact ⟨h.1, by simp [inputFormula_defined n ψ hψ]⟩
    · intro s _
      rw [idealFormula_eval n ψ, xFormula_eval n ψ]
      simp only [idealX, xEvolution_zero, Module.End.one_apply]
      exact le_rfl
  · refine .conseqDomain ?_ (.unitary _ _ _) (CQAssertion.domainEntails_refl _)
    apply QuantumPredicate.affine_unitaryPre
    apply QuantumPredicate.sandwich_unitaryPre
    intro σ hσ
    have hk : σ.2.2 < n := hσ.2
    refine ⟨fun a b _ => Subsingleton.elim a b, ?_⟩
    change Qhl.xGate n σ.1.ca (σ.1.θ / (σ.1.N : ℝ)) (cell n σ.2.2) ∘ₗ
        xEvolution n σ.1.ca (σ.1.θ / σ.1.N) σ.2.2 = _
    rw [show cell n σ.2.2 = ⟨σ.2.2, hk⟩ from cell_eq_mk n hk]
    exact xEvolution_succ n σ.1.ca (σ.1.θ / σ.1.N) ⟨σ.2.2, hk⟩
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h; exact ⟨h.1.1, by simp [inputFormula_defined n ψ hψ]⟩
    · intro s _
      rw [xFormula_eval n ψ, zzFormula_eval n ψ]
      simp only [idealZZ, idealX, zzEvolution_zero, Module.End.one_apply]
      exact le_rfl

include hψ in
/-- The coupling loop uses the independent partial coupling Hamiltonian. -/
theorem idealZZFormulaDeriv (φ : ClassicalFormula (Store n) (QubitD n))
    (hφ : ∀ s k, φ.eval ((innerCounter n).set s k) ↔ φ.eval s) :
    TotDerivable (zzAssertion n ψ φ (fun _ => 0)).toSource
      (zzLayer n) (zzAssertion n ψ φ (fun _ => n-1)).toSource := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (QuantumPredicate.countedClosed
      (hF := by intros; simp [inputFormula_defined n ψ hψ])
      (innerCounter n) (n-1) φ
      (fun k => (zzAssertion n ψ φ k).quantum)
      (fun k s v => by simp only [zzFormula_eval n ψ] <;> rfl)
      (.unitary 2 (zzReg n) (zzGate n)) hφ ?_ (by trivial)) ?_
  · refine .conseqDomain ?_ (.unitary _ _ _) (CQAssertion.domainEntails_refl _)
    apply QuantumPredicate.affine_unitaryPre
    apply QuantumPredicate.sandwich_unitaryPre
    intro σ hσ
    have hk : σ.2.2 < n - 1 := hσ.2
    have hne := zzCells_ne n hk
    refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
    change regLift (Reg.pair (cell n σ.2.2) (cell n (σ.2.2 + 1)) hne)
        (TrotterTFIM.zzGateE n σ.1.N σ.1.θ σ.1.cb σ.2) ∘ₗ
        zzEvolution n σ.1.cb (σ.1.θ / σ.1.N) σ.2.2 = _
    rw [show TrotterTFIM.zzGateE n σ.1.N σ.1.θ σ.1.cb σ.2 =
        pairGate (D := QubitD n) (cell n σ.2.2) (cell n (σ.2.2 + 1)) hne
          (Rzz (2 * σ.1.cb ⟨σ.2.2, hk⟩ * (σ.1.θ / (σ.1.N : ℝ)))) from by
            simp only [TrotterTFIM.zzGateE, dif_pos hk],
      zzLift_eq n σ.1.cb (σ.1.θ / (σ.1.N : ℝ)) ⟨σ.2.2, hk⟩ hne
        (Fin.ext (cell_val n (by omega))) (Fin.ext (cell_val n (by omega)))]
    exact zzEvolution_succ n σ.1.cb (σ.1.θ / σ.1.N) ⟨σ.2.2, hk⟩
  · exact QuantumPredicate.domainEntails_of_eval _ _ _ _
      (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ => le_rfl)

theorem idealState_zero (σ : Store n) : idealState n ψ 0 σ = ψ := by
  simp [idealState, evolution_zero]

theorem idealState_top (σ : Store n) (hg : good n σ.1) :
    idealState n ψ σ.1.N σ = target n ψ σ := by
  have hn : (σ.1.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.1
  have ht : (σ.1.N : ℝ) * (σ.1.θ / σ.1.N) = σ.1.θ := by field_simp
  simp only [idealState, target, ht]

theorem idealState_succ (k : ℕ) (σ : Store n) :
    idealState n ψ (k + 1) σ = evolution n σ.1.ca σ.1.cb (σ.1.θ / σ.1.N)
      (idealState n ψ k σ) := by
  have ht : ((k + 1 : ℕ) : ℝ) * (σ.1.θ / σ.1.N) =
      (σ.1.θ / σ.1.N) + (k : ℝ) * (σ.1.θ / σ.1.N) := by push_cast; ring
  simp only [idealState, ht, evolution_add, LinearMap.comp_apply]

include hψ in
theorem idealSlice_distance (σ : Store n) :
    ‖idealZZ n ψ (n - 1) σ - idealState n ψ (σ.2.1 + 1) σ‖ ≤ stepError n σ := by
  rw [idealState_succ]
  simpa only [idealZZ, zzEvolution_top, xEvolution_top, WOp, LinearMap.comp_apply,
    stepError] using norm_slice_state_sub_evolution_le n σ.1.ca σ.1.cb
      (σ.1.θ / σ.1.N) (idealState n ψ σ.2.1 σ) (norm_idealState n ψ hψ _ σ)

include hψ in
theorem idealSlice_le_next (σ : Store n) (hg : good n σ.1) (hi : σ.2.1 < σ.1.N) :
    (coefficient n σ : ℂ) • outerLM (idealZZ n ψ (n - 1) σ)
      (idealZZ n ψ (n - 1) σ) +
      ((coefficient n σ * budget n σ.2.1 σ : ℝ) : ℂ) • 1 ≤
    (coefficient n σ : ℂ) • outerLM (idealState n ψ (σ.2.1 + 1) σ)
      (idealState n ψ (σ.2.1 + 1) σ) +
      ((coefficient n σ * budget n (σ.2.1 + 1) σ : ℝ) : ℂ) • 1 := by
  have hp := outerLM_self_le_add_of_norm_sub_le _ _ (norm_idealZZ n ψ hψ (n - 1) σ)
    (norm_idealState n ψ hψ (σ.2.1 + 1) σ) (stepError_nonneg n σ)
    (idealSlice_distance n ψ hψ σ)
  have hs := add_le_add (real_smul_operator_mono hp (coefficient_nonneg n σ))
    (le_refl (((coefficient n σ * ((σ.2.1 : ℝ) * stepError n σ) : ℝ) : ℂ) •
      (1 : EndM (QubitD n) univ)))
  have hb := budget_eq n σ.2.1 σ hg (Nat.le_of_lt hi)
  have hb' := budget_eq n (σ.2.1 + 1) σ hg hi

  rw [hb, hb']
  convert hs using 1
  rw [smul_add, smul_smul, add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

include hψ in
/-- One local error consequence connects the physical slice to the next ideal time. -/
theorem idealSliceFormulaDeriv :
    TotDerivable (slicePreFormula n ψ).toSource (slice n)
      (slicePostFormula n ψ).toSource := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    ((idealXFormulaDeriv n ψ hψ (sliceCondition n) (fun _ _ => Iff.rfl)).seq
      (idealZZFormulaDeriv n ψ hψ (sliceCondition n) (fun _ _ => Iff.rfl))) ?_
  apply QuantumPredicate.domainEntails_of_eval
  · intro s h
    refine ⟨h.1, ?_⟩
    change ((idealFormula n ψ (fun s => s.2.1)).subst
      (fun s => (outerCounter n).set s (s.2.1 + 1))).Defined s
    simp [inputFormula_defined n ψ hψ]
  · intro s h
    change (zzFormula n ψ (fun _ => n - 1)).eval s ≤
      ((idealFormula n ψ (fun s => s.2.1)).subst
        (fun s => (outerCounter n).set s (s.2.1 + 1))).eval s
    rw [QuantumPredicate.eval_subst, idealFormula_eval n ψ, zzFormula_eval n ψ]
    exact idealSlice_le_next n ψ hψ s h.1.1 h.1.2

private theorem scalar_identity_mono {a b : ℝ} (h : a ≤ b) :
    (a : ℂ) • (1 : EndM (QubitD n) univ) ≤ (b : ℂ) • 1 := by
  have hp := real_smul_operator_mono
    (show (0 : EndM (QubitD n) univ) ≤ 1 from isEffect_one.1) (sub_nonneg.mpr h)
  simpa only [smul_zero, Complex.ofReal_sub, sub_smul, sub_nonneg] using hp

noncomputable abbrev approxPreQuantum :=
  (inputFormula n ψ).affine (coefficient n) (fun _ => 0) (coefficient_nonneg n)
    (fun _ => le_rfl) (fun s => by
      rw [add_zero]
      exact approxCoeff_le_one s.1.ε.property)

noncomputable abbrev approxPostQuantum :=
  (evolvedFormula n ψ (fun s => evolution n s.1.ca s.1.cb s.1.θ)
    (fun s v => norm_evolution n s.1.ca s.1.cb s.1.θ v)).withSlack (fun s => s.1.ε)

/-- Public TFIM specification: the admissibility formula is part of the input. -/
noncomputable abbrev approxPreFormula : AssertionFormula (Store n) (QubitD n) :=
  ⟨goodFormula n, fun _ => univ, approxPreQuantum n ψ⟩

noncomputable abbrev approxPostFormula : AssertionFormula (Store n) (QubitD n) :=
  ⟨.truth, fun _ => univ, approxPostQuantum n ψ⟩

/-- The legacy name is now a view of the canonical complete formula. -/
noncomputable def approxSourcePre (_hψ : ‖ψ‖ = 1) : CQAssertion (Store n) (QubitD n) :=
  (approxPreFormula n ψ).toSource

theorem approxPreFormula_source :
    (approxPreFormula n ψ).toSource = approxSourcePre n ψ hψ := rfl

/-- Mathematical characterization used only at the semantic correctness boundary. -/
theorem approxSourcePre_semantic :
    approxSourcePre n ψ hψ = CQAssertion.ofAssn
      ((exactPre n ψ hψ).scaledBy (fun σ => (1 + tolerance n σ)⁻¹)
        (fun σ => approxCoeff_nonneg (tolerance_nonneg n σ))
        (fun σ => approxCoeff_le_one (tolerance_nonneg n σ))) (fun σ => good n σ.1) := by
  apply QuantumPredicate.toSource_eq_of_eval _ (by intro s; simp [inputFormula_defined n ψ hψ])
  intro s
  rw [QuantumPredicate.eval_affine, inputFormula_eval]
  simp only [Complex.ofReal_zero, zero_smul, add_zero]
  rfl

theorem approxPostFormula_source :
    (approxPostFormula n ψ).toSource =
      CQAssertion.ofAssn (approxPost n ψ hψ) (fun _ => True) := by
  apply QuantumPredicate.toSource_eq_of_eval _ (by intro s; simp [inputFormula_defined n ψ hψ])
  intro s
  rw [QuantumPredicate.eval_withSlack, evolvedFormula_eval, approxPost_op,
    smul_add, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, div_eq_mul_inv, mul_comm]

include hψ in
/-- The source loop iterates the formula-valued ideal-time invariant. -/
theorem approxFormulaDeriv :
    TotDerivable (approxPreFormula n ψ).toSource (tfimProg n)
      (approxPostFormula n ψ).toSource := by
  have hloop := AssertionFormula.counted (outerCounter n) (fun s => s.1.N)
    (loopInvariantFormula n ψ) (slice n) (fun _ _ => rfl)
    (idealSliceFormulaDeriv n ψ hψ)
    (by simp [slice, xLayer, zzLayer, countedProg, Prog.PreservesParameters,
      outerCounter, innerCounter])
  refine .conseqDomain ?_ hloop ?_
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      refine ⟨h.1, ?_⟩
      change ((idealFormula n ψ (fun s => s.2.1)).subst
        (fun s => (outerCounter n).set s 0)).Defined s
      simp [inputFormula_defined n ψ hψ]
    · intro s _
      change (approxPreQuantum n ψ).eval s ≤
        ((idealFormula n ψ (fun s => s.2.1)).subst
          (fun s => (outerCounter n).set s 0)).eval s
      rw [QuantumPredicate.eval_subst, idealFormula_eval n ψ,
        QuantumPredicate.eval_affine, inputFormula_eval]
      simp only [outerCounter, idealState_zero, budget, coefficient, Nat.cast_zero, zero_mul,
        Complex.ofReal_zero, zero_smul, add_zero]
      rw [show min (s.1.ε : ℝ) 0 = 0 from min_eq_right s.1.ε.property,
        mul_zero, Complex.ofReal_zero, zero_smul, add_zero]
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s _; exact ⟨trivial, by simp [inputFormula_defined n ψ hψ]⟩
    · intro s hs
      have hg := hs.1.1
      have hi : s.2.1 = s.1.N := hs.1.2
      change (idealFormula n ψ (fun s => s.2.1)).eval s ≤ (approxPostQuantum n ψ).eval s
      rw [idealFormula_eval n ψ, QuantumPredicate.eval_withSlack, evolvedFormula_eval]
      change (coefficient n s : ℂ) • outerLM (idealState n ψ s.2.1 s)
          (idealState n ψ s.2.1 s) +
          ((coefficient n s * budget n s.2.1 s : ℝ) : ℂ) • 1 ≤ _
      rw [hi, idealState_top n ψ s hg]
      apply add_le_add le_rfl
      apply scalar_identity_mono n
      rw [div_eq_mul_inv, mul_comm (s.1.ε : ℝ)]
      exact mul_le_mul_of_nonneg_left (budget_le n s.1.N s) (coefficient_nonneg n s)

/-- The original source endpoint is an exact interpretation of the formula proof. -/
theorem approxSourceDeriv : TotDerivable (approxSourcePre n ψ hψ) (tfimProg n)
    (CQAssertion.ofAssn (approxPost n ψ hψ) (fun _ => True)) := by
  have h := approxFormulaDeriv n ψ hψ
  rw [approxPreFormula_source n ψ hψ, approxPostFormula_source n ψ hψ] at h
  exact h

/-- Interpretation of the explicit cq precondition is exactly the original predicate. -/
theorem approxSourcePre_toAssn : (approxSourcePre n ψ hψ).toAssn = approxPre n ψ hψ := by
  rw [approxSourcePre_semantic, CQAssertion.toAssn_ofAssn, approxPre, Assn.scaledBy_mask]

/-- The original stored-input approximate semantic triple, through source soundness. -/
theorem approxSourceValid : validTot (approxPre n ψ hψ) (tfimProg n)
    (approxPost n ψ hψ) := by
  have h := (approxSourceDeriv n ψ hψ).sound
  rw [approxSourcePre_toAssn, CQAssertion.toAssn_ofAssn_true] at h
  exact h

end Qhl.TrotterTFIMClassical

#print axioms Qhl.TrotterTFIMClassical.exactSourceDeriv

#print axioms Qhl.TrotterTFIMClassical.approxSourceDeriv
#print axioms Qhl.TrotterTFIMClassical.approxSourceValid

#print axioms Qhl.TrotterTFIMClassical.identitySourceDeriv
#print axioms Qhl.TrotterTFIMClassical.exactSourceValid
#print axioms Qhl.TrotterTFIMClassical.identitySourceValid

namespace Qhl.TrotterTFIMClassical
open Qhl Finset TrotterTFIM
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal
variable (n : ℕ) [NeZero n]
variable (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1)

theorem identityValid (φ : Params n → Prop) :
    validTot ((Assn.one : Assn (Store n) (QubitD n)).mask fun σ => φ σ.1)
      (tfimProg n) (Assn.one.mask fun σ => φ σ.1) :=
  identitySourceValid n φ

theorem approxValid : validTot (approxPre n ψ hψ) (tfimProg n) (approxPost n ψ hψ) :=
  approxSourceValid n ψ hψ

end Qhl.TrotterTFIMClassical
