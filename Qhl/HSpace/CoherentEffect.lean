import Qhl.HSpace.RectangularEffect
import Qhl.Logic.Approximation

/-! Plain and complemented affine effects of a coherent map. A local unitary
identity preserves both forms; no complementation of a Hoare inequality is used. -/
namespace Qhl
open scoped ComplexOrder ComplexInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

noncomputable def coherentEffect (K : E →ₗ[ℂ] E) (T : E →ₗ[ℂ] F)
    (δ : ℝ) (complemented : Bool) : F →ₗ[ℂ] F :=
  (((1 + δ)⁻¹ : ℝ) : ℂ) •
      (if complemented then 1 - T ∘ₗ K ∘ₗ LinearMap.adjoint T
       else T ∘ₗ K ∘ₗ LinearMap.adjoint T) +
    ((δ / (1+δ) : ℝ) : ℂ) • 1

theorem isEffect_coherentEffect {K : E →ₗ[ℂ] E} (hK : IsEffect K)
    (T : E →ₗ[ℂ] F) (hT : LinearMap.adjoint T ∘ₗ T ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (complemented : Bool) :
    IsEffect (coherentEffect K T δ complemented) := by
  have h := isEffect_rectangular_conj hK T hT
  apply isEffect_approx _ hδ
  cases complemented
  · exact h
  · change IsEffect (1 - T ∘ₗ K ∘ₗ LinearMap.adjoint T)
    rw [isEffect_iff]
    refine ⟨(LinearMap.le_def _ _).mp h.2, ?_⟩
    rw [sub_sub_cancel]
    exact h.isPositive

theorem unitary_coherent_pull (U : F →ₗ[ℂ] F) (hU : IsUnitary U)
    (T T' : E →ₗ[ℂ] F) (hstep : U ∘ₗ T = T') (K : E →ₗ[ℂ] E) :
    LinearMap.adjoint U ∘ₗ (T' ∘ₗ K ∘ₗ LinearMap.adjoint T') ∘ₗ U =
      T ∘ₗ K ∘ₗ LinearMap.adjoint T := by
  have hleft : LinearMap.adjoint U ∘ₗ T' = T := by
    rw [← hstep, ← LinearMap.comp_assoc, hU.1,
      Module.End.one_eq_id, LinearMap.id_comp]
  have hright : LinearMap.adjoint T' ∘ₗ U = LinearMap.adjoint T := by
    have h := congrArg LinearMap.adjoint hleft
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint] using h
  ext v
  have hl := congrArg (fun f : E →ₗ[ℂ] F => f (K (LinearMap.adjoint T v))) hleft
  have hr := congrArg (fun f : F →ₗ[ℂ] E => f v) hright
  simp only [LinearMap.comp_apply] at hl hr ⊢
  rw [hr]
  exact hl

theorem unitary_coherentEffect_pull (U : F →ₗ[ℂ] F) (hU : IsUnitary U)
    (T T' : E →ₗ[ℂ] F) (hstep : U ∘ₗ T = T')
    (K : E →ₗ[ℂ] E) (δ : ℝ) (complemented : Bool) :
    LinearMap.adjoint U ∘ₗ coherentEffect K T' δ complemented ∘ₗ U =
      coherentEffect K T δ complemented := by
  have hone : LinearMap.adjoint U ∘ₗ (1 : F →ₗ[ℂ] F) ∘ₗ U = 1 := by
    simpa only [Module.End.one_eq_id, LinearMap.id_comp] using hU.1
  cases complemented <;>
    simp only [coherentEffect, Bool.false_eq_true, ↓reduceIte,
      LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_smul, LinearMap.smul_comp,
      unitary_coherent_pull U hU T T' hstep K, hone]

end Qhl
