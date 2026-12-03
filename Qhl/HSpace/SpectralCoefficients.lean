import Qhl.HSpace.SpectralPerturbation

/-! Scalar functional calculus in a finite orthonormal basis. -/
namespace Qhl.Qubitization
open scoped ComplexInnerProductSpace
noncomputable section
variable {H₁ ι : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [Fintype ι]

/-- Scalar functional calculus in a fixed orthonormal basis. -/
def coefficientOperator (b : OrthonormalBasis ι ℂ H₁) (f : ι → ℂ) : H₁ →ₗ[ℂ] H₁ :=
  b.toBasis.constr ℂ (fun i => f i • b i)

theorem coefficientOperator_apply (b : OrthonormalBasis ι ℂ H₁) (f : ι → ℂ) (i : ι) :
    coefficientOperator b f (b i) = f i • b i :=
  b.toBasis.constr_basis ℂ _ i

theorem coefficientOperator_adjoint (b : OrthonormalBasis ι ℂ H₁) (f : ι → ℂ) :
    LinearMap.adjoint (coefficientOperator b f) =
      coefficientOperator b (fun i => (starRingEnd ℂ) (f i)) := by
  classical
  symm
  apply (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis _ _).mpr
  intro i j
  change ⟪coefficientOperator b (fun i => (starRingEnd ℂ) (f i)) (b i), b j⟫ =
    ⟪b i, coefficientOperator b f (b j)⟫
  rw [coefficientOperator_apply, coefficientOperator_apply, inner_smul_left,
    inner_smul_right, b.inner_eq_ite]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij]

/-- The normalized mathematical Hamiltonian in its eigenbasis. -/
def coefficientSignal (b : OrthonormalBasis ι ℂ H₁) (c : ι → ℝ) : H₁ →ₗ[ℂ] H₁ :=
  coefficientOperator b (fun i => (c i : ℂ))

end
end Qhl.Qubitization
