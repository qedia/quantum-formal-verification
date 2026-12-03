import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Operator bounds from a common orthonormal eigenbasis -/
namespace Qhl

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι]

/-- Coordinate action of an operator diagonal in an orthonormal basis. -/
theorem repr_apply_of_orthonormalBasis_eigenvalues (b : OrthonormalBasis ι ℂ E)
    (A : E →ₗ[ℂ] E) (f : ι → ℂ) (hA : ∀ i, A (b i) = f i • b i)
    (x : E) (i : ι) : b.repr (A x) i = f i * b.repr x i := by
  classical
  nth_rw 1 [← b.sum_repr x]
  simp [map_sum, map_smul, hA, b.repr_self, Pi.single_apply, mul_comm]

variable [FiniteDimensional ℂ E]

/-- A uniform bound on the diagonal entries bounds the induced Hilbert-space
operator norm, including on arbitrary superpositions of the basis vectors. -/
theorem opNorm_le_of_orthonormalBasis_eigenvalues (b : OrthonormalBasis ι ℂ E)
    (A : E →ₗ[ℂ] E) (f : ι → ℂ) (hA : ∀ i, A (b i) = f i • b i)
    (ε : ℝ) (hε : 0 ≤ ε) (hf : ∀ i, ‖f i‖ ≤ ε) :
    ‖A.toContinuousLinearMap‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  change ‖A x‖ ≤ ε * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [← b.repr.norm_map (A x), EuclideanSpace.norm_sq_eq]
  simp_rw [repr_apply_of_orthonormalBasis_eigenvalues b A f hA, norm_mul, mul_pow]
  calc
    _ ≤ ∑ i, ε ^ 2 * ‖b.repr x i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2)
        (sq_nonneg _)
    _ = ε ^ 2 * ‖x‖ ^ 2 := by
      rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, b.repr.norm_map]

/-- Scalar approximation on a common orthonormal eigenbasis gives an operator
norm approximation. The two operators need not have real eigenvalues. -/
theorem opNorm_sub_le_of_orthonormalBasis_eigenvalues (b : OrthonormalBasis ι ℂ E)
    (A B : E →ₗ[ℂ] E) (f g : ι → ℂ)
    (hA : ∀ i, A (b i) = f i • b i) (hB : ∀ i, B (b i) = g i • b i)
    (ε : ℝ) (hε : 0 ≤ ε) (hfg : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(A - B).toContinuousLinearMap‖ ≤ ε := by
  apply opNorm_le_of_orthonormalBasis_eigenvalues b (A - B) (fun i => f i - g i)
    _ ε hε hfg
  intro i
  simp only [LinearMap.sub_apply, hA, hB, sub_smul]

#print axioms opNorm_le_of_orthonormalBasis_eigenvalues
#print axioms opNorm_sub_le_of_orthonormalBasis_eigenvalues
end Qhl
