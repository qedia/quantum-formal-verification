import Qhl.Logic.StateApproximation

/-! # Affine mathematical effects -/
namespace Qhl
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}
namespace Assn

/-- An effect with a separate identity budget, with total pointwise coefficients. -/
noncomputable def weightedIdentity (A : Assn σT D) (c d : σT → ℝ)
    (hc : ∀ σ, 0 ≤ c σ) (hd : ∀ σ, 0 ≤ d σ)
    (hcd : ∀ σ, c σ + d σ ≤ 1) : Assn σT D where
  op σ := (c σ : ℂ) • A.op σ + (d σ : ℂ) • 1
  isEffect σ := by
    constructor
    · have hA := real_smul_operator_mono (A.isEffect σ).1 (hc σ)
      have hI := real_smul_operator_mono
        (show (0 : EndM D univ) ≤ 1 from isEffect_one.1) (hd σ)
      simpa using add_le_add hA hI
    · calc
        _ ≤ (c σ : ℂ) • (1 : EndM D univ) + (d σ : ℂ) • 1 :=
          add_le_add (real_smul_operator_mono (A.isEffect σ).2 (hc σ)) le_rfl
        _ = ((c σ + d σ : ℝ) : ℂ) • (1 : EndM D univ) := by
          rw [Complex.ofReal_add, add_smul]
        _ ≤ 1 := (((Assn.one : Assn σT D).scaled (c σ + d σ)
          (add_nonneg (hc σ) (hd σ)) (hcd σ)).isEffect σ).2

@[simp] theorem weightedIdentity_op (A : Assn σT D) (c d : σT → ℝ)
    (hc : ∀ σ, 0 ≤ c σ) (hd : ∀ σ, 0 ≤ d σ)
    (hcd : ∀ σ, c σ + d σ ≤ 1) (σ : σT) :
    (A.weightedIdentity c d hc hd hcd).op σ =
      (c σ : ℂ) • A.op σ + (d σ : ℂ) • 1 := rfl

end Assn

end Qhl
