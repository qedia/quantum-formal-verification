import Qhl.Examples.HubbardLCUCoherentMaps

/-! Shared one-cell diagonal actions on the explicit coherent LCU maps. -/
namespace Qhl.HubbardQSPPolynomialData

open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Finset
open scoped ComplexInnerProductSpace

variable (x : ℕ) (hx : 0 < x)

/-- A diagonal gate multiplies the vacuum sector by its zero-bit entry. -/
theorem diagonal_vacuumMap (U : UnitaryOp 𝕢) (α : ℂ)
    (hU : (U : 𝕢 →ₗ[ℂ] 𝕢) q0 = α • q0) :
    gateAt (WL x) (aC x (a0 x hx)) U ∘ₗ vacuumMap x = α • vacuumMap x := by
  apply LinearMap.ext
  intro v
  have h := gateAt_inr_ancEmbed (L₁ := SysL x) (a0 x hx) U (anc0 x) hU v
  rw [upd_anc0_false x hx] at h
  exact h

/-- Every failure pattern has the physical phase cell set. -/
theorem diagonal_failureMap (σ : ST) (U : UnitaryOp 𝕢) (α : ℂ)
    (hU : (U : 𝕢 →ₗ[ℂ] 𝕢) q1 = α • q1) :
    gateAt (WL x) (aC x (a0 x hx)) U ∘ₗ failureMap x hx σ =
      α • failureMap x hx σ := by
  apply LinearMap.ext
  intro v
  simp only [failureMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hUi : (U : 𝕢 →ₗ[ℂ] 𝕢)
      (EuclideanSpace.single (failurePattern x hx i (a0 x hx)) 1) =
        α • EuclideanSpace.single true 1 := by
    rw [failurePattern_a0]
    exact hU
  have h := gateAt_inr_ancEmbed (L₁ := SysL x) (a0 x hx) U
    (failurePattern x hx i) hUi
    (HubbardLCUTail.detail x hx σ (signedTerm x σ) i v)
  rw [show Function.update (failurePattern x hx i) (a0 x hx) true =
      failurePattern x hx i from Function.update_idem _ _ _] at h
  exact h

/-- The action depends only on the two physical sectors, not a circuit prefix. -/
theorem diagonal_coherentMap (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (U : UnitaryOp 𝕢) (α β : ℂ)
    (h0 : (U : 𝕢 →ₗ[ℂ] 𝕢) q0 = α • q0)
    (h1 : (U : 𝕢 →ₗ[ℂ] 𝕢) q1 = β • q1) :
    gateAt (WL x) (aC x (a0 x hx)) U ∘ₗ coherentMap x hx σ A B =
      coherentMap x hx σ (α • A) (β • B) := by
  simp only [coherentMap, LinearMap.comp_add, ← LinearMap.comp_assoc,
    diagonal_vacuumMap x hx U α h0, diagonal_failureMap x hx σ U β h1,
    LinearMap.smul_comp, LinearMap.comp_smul]

theorem reflection_coherentMap (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    gateAt (WL x) (aC x (a0 x hx)) Z ∘ₗ coherentMap x hx σ A B =
      coherentMap x hx σ A (-B) := by
  simpa only [one_smul, neg_one_smul] using diagonal_coherentMap x hx σ A B Z 1 (-1)
    (by simpa only [one_smul] using Z_q0) (by simpa only [neg_one_smul] using Z_q1)

end Qhl.HubbardQSPPolynomialData
