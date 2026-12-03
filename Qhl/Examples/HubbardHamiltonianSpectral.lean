import Qhl.Examples.HubbardLCUCoherentData
import Qhl.HSpace.SpectralCoefficients
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Spectral calculus for the independently specified Hubbard Hamiltonian.
The existing namespace is retained for callers of the shared data. -/
namespace Qhl.HubbardQSPPolynomialData
open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Qubitization Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (x : ℕ) (hx : 0 < x)

/-- The normalized signed-Pauli sum is Hermitian, including the total fallback. -/
theorem normalizedHamiltonian_symmetric (σ : ST) :
    (normalizedHamiltonian x hx σ).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff']
  exact adjoint_normalizedHamiltonian x hx σ

/-- A convex combination of the signed Pauli involutions is a contraction. -/
theorem normalizedHamiltonian_norm_le_one (σ : ST) :
    ‖(normalizedHamiltonian x hx σ).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖normalizedHamiltonian x hx σ v‖ ≤ 1 * ‖v‖
  simp only [normalizedHamiltonian, LinearMap.sum_apply, LinearMap.smul_apply]
  calc
    _ ≤ ∑ i : AncL x, ‖((am x hx σ i ^ 2 : ℝ) : ℂ) • signedTerm x σ i v‖ :=
      norm_sum_le _ _
    _ = ∑ i : AncL x, am x hx σ i ^ 2 * ‖v‖ := by
      apply sum_congr rfl
      intro i _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [(LinearMap.norm_map_iff_inner_map_map (signedTerm x σ i)).mpr
        (isUnitary_signedTerm x σ i).isIsometryOp]
    _ = 1 * ‖v‖ := by rw [← sum_mul, sum_am_sq x hx σ]

abbrev Index := Fin (Module.finrank ℂ (System x))

noncomputable def eigenbasis (σ : ST) : OrthonormalBasis (Index x) ℂ (System x) :=
  (normalizedHamiltonian_symmetric x hx σ).eigenvectorBasis rfl

noncomputable def signal (σ : ST) : Index x → ℝ :=
  (normalizedHamiltonian_symmetric x hx σ).eigenvalues rfl

theorem signal_eigen (σ : ST) (i : Index x) :
    normalizedHamiltonian x hx σ (eigenbasis x hx σ i) =
      (signal x hx σ i : ℂ) • eigenbasis x hx σ i :=
  (normalizedHamiltonian_symmetric x hx σ).apply_eigenvectorBasis rfl i

theorem signal_abs_le_one (σ : ST) (i : Index x) : |signal x hx σ i| ≤ 1 := by
  have h := (normalizedHamiltonian x hx σ).toContinuousLinearMap.le_opNorm
    (eigenbasis x hx σ i)
  change ‖normalizedHamiltonian x hx σ (eigenbasis x hx σ i)‖ ≤ _ at h
  rw [signal_eigen, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    (eigenbasis x hx σ).norm_eq_one i, mul_one, mul_one] at h
  exact h.trans (normalizedHamiltonian_norm_le_one x hx σ)

theorem coefficientSignal_eq (σ : ST) :
    coefficientSignal (eigenbasis x hx σ) (signal x hx σ) =
      normalizedHamiltonian x hx σ := by
  apply (eigenbasis x hx σ).toBasis.ext
  intro i
  rw [(eigenbasis x hx σ).coe_toBasis]
  exact (coefficientOperator_apply _ _ i).trans (signal_eigen x hx σ i).symm

end Qhl.HubbardQSPPolynomialData
