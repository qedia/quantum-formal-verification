import Qhl.Register.TFIMApprox

/-! Independent partial Hamiltonians and local ideal-evolution facts for TFIM. -/
namespace Qhl.TrotterTFIM
open Qhl Finset
open scoped ComplexInnerProductSpace

variable (n : ℕ) (ca : Fin n → ℝ) (cb : Fin (n - 1) → ℝ)

/-- Restrict a coefficient array to the mathematical initial interval. -/
noncomputable def partialCoefficients {m : ℕ} (c : Fin m → ℝ) (k : ℕ) (j : Fin m) : ℝ :=
  if (j : ℕ) < k then c j else 0

/-- Exponential of the partial transverse-field Hamiltonian. -/
noncomputable def xEvolution (t : ℝ) (k : ℕ) : EndM (QubitD n) univ :=
  expOp ((-(Complex.I * (t : ℂ))) • HX n (partialCoefficients ca k))

/-- Exponential of the partial coupling Hamiltonian. -/
noncomputable def zzEvolution (t : ℝ) (k : ℕ) : EndM (QubitD n) univ :=
  expOp ((-(Complex.I * (t : ℂ))) • HZZ n (partialCoefficients cb k))

theorem xEnergy_partial (k : ℕ) (s : QubitL n → Bool) :
    xEnergy n (partialCoefficients ca k) n s = xEnergy n ca k s := by
  simp [xEnergy, partialCoefficients, Finset.sum_filter]

theorem coupleE_partial (k : ℕ) (s : QIdx (QubitD n) (univ : Finset (QubitL n))) :
    coupleE n (partialCoefficients cb k) (n - 1) s = coupleE n cb k s := by
  simp [coupleE, partialCoefficients, Finset.sum_filter]

theorem xEvolution_pmState (t : ℝ) (k : ℕ) (s : QubitL n → Bool) :
    xEvolution n ca t k (pmState n s) =
      Complex.exp ((-(t * xEnergy n ca k s) : ℝ) * Complex.I) • pmState n s := by
  have heig : ((-(Complex.I * (t : ℂ))) • HX n (partialCoefficients ca k))
      (pmState n s) = ((-(Complex.I * (t : ℂ))) *
        ((xEnergy n ca k s : ℝ) : ℂ)) • pmState n s := by
    rw [LinearMap.smul_apply, HX_pmState, xEnergy_partial, smul_smul]
  rw [xEvolution, expOp_eigenvector heig]
  congr 1
  push_cast
  ring_nf

theorem zzEvolution_deltav (t : ℝ) (k : ℕ)
    (s : QIdx (QubitD n) (univ : Finset (QubitL n))) :
    zzEvolution n cb t k (deltav (QubitD n) s) =
      Complex.exp ((-(t * coupleE n cb k s) : ℝ) * Complex.I) • deltav (QubitD n) s := by
  have heig : ((-(Complex.I * (t : ℂ))) • HZZ n (partialCoefficients cb k))
      (deltav (QubitD n) s) = ((-(Complex.I * (t : ℂ))) *
        ((coupleE n cb k s : ℝ) : ℂ)) • deltav (QubitD n) s := by
    rw [LinearMap.smul_apply, HZZ_deltav, coupleE_partial, smul_smul]
  rw [zzEvolution, expOp_eigenvector heig]
  congr 1
  push_cast
  ring_nf

theorem xEvolution_zero (t : ℝ) : xEvolution n ca t 0 = 1 := by
  apply linM_ext_pmState n
  intro s
  simp [xEvolution_pmState, xEnergy_zero]

theorem zzEvolution_zero (t : ℝ) : zzEvolution n cb t 0 = 1 := by
  apply linM_ext (QubitD n)
  intro s
  simp [zzEvolution_deltav, coupleE_zero]

theorem xEvolution_succ (t : ℝ) (j : Fin n) :
    xGate n ca t j ∘ₗ xEvolution n ca t j = xEvolution n ca t (j + 1) := by
  apply linM_ext_pmState n
  intro s
  rw [LinearMap.comp_apply, xEvolution_pmState, map_smul]
  change _ • gateAt (QubitL n) j (Rx (2 * ca j * t)) (pmState n s) = _
  rw [gateAt_Rx_pmState, smul_smul, ← Complex.exp_add, xEvolution_pmState,
    xEnergy_succ]
  congr 2
  push_cast
  ring

theorem zzEvolution_succ (t : ℝ) (j : Fin (n - 1)) :
    zzGate n cb t j ∘ₗ zzEvolution n cb t j = zzEvolution n cb t (j + 1) := by
  apply linM_ext (QubitD n)
  intro s
  rw [LinearMap.comp_apply, zzEvolution_deltav, map_smul]
  rw [zzGate, regLift_Rzz_deltav, smul_smul, ← Complex.exp_add,
    zzEvolution_deltav, coupleE_succ]
  congr 2
  push_cast
  ring

theorem xEvolution_top (t : ℝ) : xEvolution n ca t n = AOp n ca t := by
  apply linM_ext_pmState n
  intro s
  rw [xEvolution_pmState, AOp_pmState]

theorem zzEvolution_top (t : ℝ) : zzEvolution n cb t (n - 1) = BOp n cb t := by
  apply linM_ext (QubitD n)
  intro s
  rw [zzEvolution_deltav, BOp_deltav]

theorem norm_xEvolution (t : ℝ) (k : ℕ) (v : HS (QubitD n) univ) :
    ‖xEvolution n ca t k v‖ = ‖v‖ :=
  norm_exp_negI_smul_apply _ (isSymmetric_HX n (partialCoefficients ca k)) t v

theorem norm_zzEvolution (t : ℝ) (k : ℕ) (v : HS (QubitD n) univ) :
    ‖zzEvolution n cb t k v‖ = ‖v‖ :=
  norm_exp_negI_smul_apply _ (isSymmetric_HZZ n (partialCoefficients cb k)) t v

theorem evolution_zero : evolution n ca cb 0 = 1 := by
  simp [evolution, expOp]

theorem evolution_add (t s : ℝ) :
    evolution n ca cb (t + s) = evolution n ca cb t ∘ₗ evolution n ca cb s := by
  letI : NormedAlgebra ℚ (HS (QubitD n) univ →L[ℂ] HS (QubitD n) univ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let A := (hamiltonian n ca cb).toContinuousLinearMap
  have hc : Commute ((-(Complex.I * (t : ℂ))) • A)
      ((-(Complex.I * (s : ℂ))) • A) := (Commute.refl A).smul_left _ |>.smul_right _
  have he := NormedSpace.exp_add_of_commute hc
  have hs : ((-(Complex.I * ((t + s : ℝ) : ℂ))) • A) =
      ((-(Complex.I * (t : ℂ))) • A) + ((-(Complex.I * (s : ℂ))) • A) := by
    rw [← add_smul (-(Complex.I * (t : ℂ))) (-(Complex.I * (s : ℂ))) A]
    congr 1
    push_cast
    ring
  apply LinearMap.ext
  intro v
  change (NormedSpace.exp ((-(Complex.I * ((t + s : ℝ) : ℂ))) • A)) v =
    (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) *
      NormedSpace.exp ((-(Complex.I * (s : ℂ))) • A)) v
  rw [hs, he]

/-- The approximation premise concerns one physical slice only. -/
theorem norm_slice_sub_evolution_le (t : ℝ) :
    ‖(WOp n ca cb t).toContinuousLinearMap -
      (evolution n ca cb t).toContinuousLinearMap‖ ≤
      trotterErrorBound n ca cb 1 t := by
  simpa using norm_product_sub_evolution_le n ca cb 1 t

theorem norm_slice_state_sub_evolution_le (t : ℝ)
    (v : HS (QubitD n) univ) (hv : ‖v‖ = 1) :
    ‖WOp n ca cb t v - evolution n ca cb t v‖ ≤ trotterErrorBound n ca cb 1 t := by
  have h := ContinuousLinearMap.le_opNorm
    ((WOp n ca cb t).toContinuousLinearMap - (evolution n ca cb t).toContinuousLinearMap) v
  exact h.trans (by simpa [hv] using norm_slice_sub_evolution_le n ca cb t)

end Qhl.TrotterTFIM
