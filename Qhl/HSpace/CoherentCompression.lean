import Qhl.HSpace.CoherentEffect

/-! Compression identities for plain and complemented affine effects. -/
namespace Qhl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- An isometric embedding compresses a coherent effect to its compressed map. -/
theorem compression_coherentEffect (V T : E →ₗ[ℂ] F)
    (hV : LinearMap.adjoint V ∘ₗ V = 1)
    (K : E →ₗ[ℂ] E) (δ : ℝ) (complemented : Bool) :
    LinearMap.adjoint V ∘ₗ coherentEffect K T δ complemented ∘ₗ V =
      coherentEffect K (LinearMap.adjoint V ∘ₗ T) δ complemented := by
  have hone : LinearMap.adjoint V ∘ₗ (1 : F →ₗ[ℂ] F) ∘ₗ V = 1 := by
    simpa only [Module.End.one_eq_id, LinearMap.id_comp] using hV
  have hterm : LinearMap.adjoint V ∘ₗ (T ∘ₗ K ∘ₗ LinearMap.adjoint T) ∘ₗ V =
      (LinearMap.adjoint V ∘ₗ T) ∘ₗ K ∘ₗ LinearMap.adjoint (LinearMap.adjoint V ∘ₗ T) := by
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]
  cases complemented <;>
    simp only [coherentEffect, Bool.false_eq_true, ↓reduceIte,
      LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_smul, LinearMap.smul_comp, hterm, hone]

/-- A unitary change of basis preserves the isometric embedding premise. -/
theorem isometry_unitary_comp (U : F →ₗ[ℂ] F) (hU : IsUnitary U)
    (V : E →ₗ[ℂ] F) (hV : LinearMap.adjoint V ∘ₗ V = 1) :
    LinearMap.adjoint (U ∘ₗ V) ∘ₗ (U ∘ₗ V) = 1 := by
  rw [LinearMap.adjoint_comp]
  calc
    _ = LinearMap.adjoint V ∘ₗ (LinearMap.adjoint U ∘ₗ U) ∘ₗ V := by
      simp only [LinearMap.comp_assoc]
    _ = 1 := by
      rw [hU.1, Module.End.one_eq_id, LinearMap.id_comp, hV]

#print axioms compression_coherentEffect
#print axioms isometry_unitary_comp

end Qhl
