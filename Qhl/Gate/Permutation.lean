import Qhl.Logic.AncillaEmbed

/-! Phase-exact composition of basis permutations and their register lifts. -/
namespace Qhl

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem permOp_refl :
    (permOp (Equiv.refl α) : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) = 1 := by
  ext v i
  rfl

/-- `e.trans f` first applies `e`, then `f`; the operators have the same order. -/
theorem permOp_trans (e f : α ≃ α) :
    (permOp (e.trans f) : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) =
      (permOp f : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) ∘ₗ
        (permOp e : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) := by
  ext v i
  rfl

variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}

/-- The identity basis permutation is also identity on the ambient quantum world. -/
theorem regLift_permOp_refl (r : Reg L n) :
    regLift (D := QubitCells L) r (permOp (Equiv.refl (Fin n → Bool))) = 1 := by
  rw [permOp_refl, regLift_one]

/-- Composition on an injective register retains its untouched complement. -/
theorem regLift_permOp_trans (r : Reg L n) (e f : (Fin n → Bool) ≃ (Fin n → Bool)) :
    regLift (D := QubitCells L) r (permOp (e.trans f)) =
      regLift (D := QubitCells L) r (permOp f) ∘ₗ
        regLift (D := QubitCells L) r (permOp e) := by
  rw [permOp_trans, regLift_comp]

end Qhl

namespace Qhl

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Bundled form of the phase-exact identity permutation law. -/
theorem permOp_refl_unitary : permOp (Equiv.refl α) = 1 :=
  Subtype.ext permOp_refl

/-- Bundled composition follows chronological equivalence composition. -/
theorem permOp_trans_unitary (e f : α ≃ α) :
    permOp (e.trans f) = permOp f * permOp e :=
  Subtype.ext (permOp_trans e f)

/-- Inverting a basis permutation gives the exact inverse unitary. -/
theorem permOp_symm (e : α ≃ α) : permOp e.symm = (permOp e)⁻¹ := by
  have h : permOp e.symm * permOp e = 1 := by
    rw [← permOp_trans_unitary, Equiv.self_trans_symm, permOp_refl_unitary]
  calc
    permOp e.symm = (permOp e.symm * permOp e) * (permOp e)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = (permOp e)⁻¹ := by rw [h, one_mul]

end Qhl
