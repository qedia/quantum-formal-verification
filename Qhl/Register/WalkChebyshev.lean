import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Real.Basic

/-! Standard Chebyshev identities for the quantum-walk invariant.
These scalar polynomials are independent of any program or circuit. -/
namespace Qhl.WalkChebyshev

open Polynomial

noncomputable def first (r : ℕ) (z : ℝ) : ℝ := (Chebyshev.T ℝ (r : ℤ)).eval z
noncomputable def second (r : ℕ) (z : ℝ) : ℝ :=
  (Chebyshev.U ℝ ((r : ℤ) - 1)).eval z

@[simp] theorem first_zero (z : ℝ) : first 0 z = 1 := by simp [first]
@[simp] theorem second_zero (z : ℝ) : second 0 z = 0 := by simp [second]

theorem forward (r : ℕ) (z : ℝ) :
    first (r+1) z = z * first r z - (1-z^2) * second r z ∧
    second (r+1) z = first r z + z * second r z := by
  have hT := congrArg (Polynomial.eval z)
    (Chebyshev.T_eq_X_mul_T_sub_pol_U ℝ ((r : ℤ)-1))
  have hU := congrArg (Polynomial.eval z)
    (Chebyshev.T_eq_U_sub_X_mul_U ℝ (r : ℤ))
  simp only [sub_add_cancel, sub_add_eq_add_sub, show (r : ℤ)-1+2 = r+1 by omega,
    eval_sub, eval_mul, eval_X, eval_one, eval_pow] at hT hU
  constructor
  · simpa [first, second, Nat.cast_add, Nat.cast_one] using hT
  · dsimp [first, second]
    push_cast
    rw [add_sub_cancel_right]
    linarith

theorem backward (r : ℕ) (z : ℝ) :
    z * first (r+1) z + (1-z^2) * second (r+1) z = first r z ∧
    first (r+1) z - z * second (r+1) z = -second r z := by
  rw [(forward r z).1, (forward r z).2]
  constructor <;> ring

theorem normalization (r : ℕ) (z : ℝ) :
    first r z ^ 2 + (1-z^2) * second r z ^ 2 = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [(forward r z).1, (forward r z).2]
    nlinarith [ih]

end Qhl.WalkChebyshev
