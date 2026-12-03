import Mathlib.Tactic

/-! Algebra of the coherent LCU specification. The Hamiltonian and its signed
involutions are mathematical inputs; no program or circuit operator is defined
in this module. -/

namespace Qhl.LCUCoherent

section Ring
variable {R : Type*} [Ring R]

/-- Successful coefficient after the signed-involution LCU call. -/
def first (h A B : R) : R := h * A + (1 - h * h) * B

/-- Complementary coefficient after the signed-involution LCU call. -/
def second (h A B : R) : R := A - h * B

/-- A SELECT branch has the same new coefficient profile. No commutation
between its signed involution and the Hamiltonian is required. -/
theorem select_bridge (h V A B : R) (hV : V * V = 1) :
    V * (A + (V - h) * B) =
      first h A B + (V - h) * second h A B := by
  dsimp [first, second]
  have hVB : V * (V * B) = B := by rw [← mul_assoc, hV, one_mul]
  noncomm_ring [hVB]

theorem first_involutive (h A B : R) :
    first h (first h A B) (second h A B) = A := by
  dsimp [first, second]
  noncomm_ring

theorem second_involutive (h A B : R) :
    second h (first h A B) (second h A B) = B := by
  dsimp [first, second]
  noncomm_ring

@[simp] theorem first_target (h : R) : first h h 1 = 1 := by
  dsimp [first]
  noncomm_ring

@[simp] theorem second_target (h : R) : second h h 1 = 0 := by
  simp [second]

end Ring

section StarRing
variable {R : Type*} [Ring R] [StarRing R]

/-- The common Gram operator is preserved by the coherent coefficient change. -/
theorem gram_preserved (h A B : R) (hh : star h = h) :
    star (first h A B) * first h A B +
        star (second h A B) * (1 - h * h) * second h A B =
      star A * A + star B * (1 - h * h) * B := by
  simp only [first, second, star_add, star_sub, star_mul, star_one, hh]
  noncomm_ring

end StarRing

end Qhl.LCUCoherent
