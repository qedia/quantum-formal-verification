import Qhl.Foundations.Order

/-! Effect predicates obtained by a rectangular contraction. -/
namespace Qhl
open scoped ComplexInnerProductSpace ComplexOrder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A rectangular map with contractive Gram operator is a norm contraction. -/
theorem norm_le_of_gram_le_one (T : E →ₗ[ℂ] F)
    (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) (v : E) : ‖T v‖ ≤ ‖v‖ := by
  have h := (le_iff_inner_le _ _).mp hT v
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    Module.End.one_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  have hs : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (T v), norm_nonneg v]

/-- The adjoint of a rectangular contraction is also a contraction. -/
theorem norm_adjoint_le_of_gram_le_one (T : E →ₗ[ℂ] F)
    (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) (v : F) :
    ‖LinearMap.adjoint T v‖ ≤ ‖v‖ := by
  have hn : ‖T.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖T w‖ ≤ 1 * ‖w‖
    rw [one_mul]
    exact norm_le_of_gram_le_one T hT w
  have ha : ‖(LinearMap.adjoint T).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]
    exact hn
  exact ((LinearMap.adjoint T).toContinuousLinearMap.le_opNorm v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg v))

/-- `T K T†` is an effect when `K` is an effect and `T† T ≤ I`. -/
theorem isEffect_rectangular_conj {K : E →ₗ[ℂ] E} (hK : IsEffect K)
    (T : E →ₗ[ℂ] F) (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) :
    IsEffect (T ∘ₗ K ∘ₗ LinearMap.adjoint T) := by
  refine ⟨(LinearMap.nonneg_iff_isPositive _).mpr (hK.isPositive.conj_adjoint T), ?_⟩
  rw [le_iff_inner_le]
  intro v
  calc
    ⟪v, (T ∘ₗ K ∘ₗ LinearMap.adjoint T) v⟫ =
        ⟪LinearMap.adjoint T v, K (LinearMap.adjoint T v)⟫ := by
          simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    _ ≤ ⟪LinearMap.adjoint T v, LinearMap.adjoint T v⟫ := by
      simpa only [Module.End.one_apply] using
        (le_iff_inner_le _ _).mp hK.2 (LinearMap.adjoint T v)
    _ ≤ ⟪v, (1 : F →ₗ[ℂ] F) v⟫ := by
      simp only [Module.End.one_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      exact_mod_cast pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_le_of_gram_le_one T hT v) 2

end Qhl
