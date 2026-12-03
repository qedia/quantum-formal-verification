import Qhl.Examples.QFTTriple
import Qhl.Gate.ControlledU
import Qhl.Register.FourierUniform

/-!
# The QFT circuit on the uniform input

The all-plus contract specializes the arbitrary-input QFT proof through the
independent Fourier identity.
-/
namespace Qhl.QFTUniform
open Finset QFTTriple
variable (n : ℕ) [NeZero n]

/-- The completed prefix is zero and the remaining factors are plus. -/
noncomputable def zeroPrefix (k : ℕ) (i : QubitL n) : 𝕢 :=
  if (i : ℕ) < k then q0 else qplus

theorem norm_zeroPrefix (k : ℕ) (i : QubitL n) : ‖zeroPrefix n k i‖ = 1 := by
  unfold zeroPrefix
  split_ifs <;> simp

theorem zeroPrefix_zero : zeroPrefix n 0 = fun _ => qplus := by
  funext i
  exact if_neg (Nat.not_lt_zero _)

theorem zeroPrefix_full : zeroPrefix n n = fun _ => q0 := by
  funext i
  exact if_pos i.isLt

private theorem zeroPrefix_step {k : ℕ} (hk : k < n) :
    Function.update (zeroPrefix n k) (cell n k)
      ((H : 𝕢 →ₗ[ℂ] 𝕢) (zeroPrefix n k (cell n k))) = zeroPrefix n (k + 1) := by
  have hc : zeroPrefix n k (cell n k) = qplus :=
    if_neg (by rw [cell_val n hk]; omega)
  rw [hc, H_qplus]
  funext i
  by_cases hi : i = cell n k
  · subst hi
    rw [Function.update_self]
    exact (if_pos (by rw [cell_val n hk]; omega)).symm
  · rw [Function.update_of_ne hi]
    have hv : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans (cell_val n hk).symm))
    simp only [zeroPrefix]
    split_ifs <;> first | rfl | omega

end Qhl.QFTUniform

namespace Qhl.QFTSource
open Finset QFTTriple
variable (n : ℕ) [NeZero n]

/-- Uniform input is a specialization of the coherent QFT contract. -/
theorem qftUniformDeriv : TotDerivable
    (CQAssertion.ofAssn (allPlusA (QubitL n) (ℕ × ℕ)) (fun _ => True))
    (qftCir n)
    (CQAssertion.ofAssn (allZerosA (QubitL n) (ℕ × ℕ)) (fun _ => True)) := by
  have he : (qftOp n : EndM (QubitD n) univ) (allPlusOn (QubitL n)) =
      allZerosOn (QubitL n) := qftOp_allPlus n
  simpa only [allPlusA, allZerosA, he] using
    QFTCoherentSource.qftDeriv n (allPlusOn (QubitL n)) (norm_allPlusOn (QubitL n))


end Qhl.QFTSource

namespace Qhl.QFTSource
variable (n : ℕ) [NeZero n]
/-- Uniform-input compatibility with the original two-counter semantic specification. -/
theorem qftUniformValid : validTot
    (Assn.ofState (allPlusOn (QubitL n)) (norm_allPlusOn (QubitL n))) (QFTTriple.qftCir n)
    (Assn.ofState (allZerosOn (QubitL n)) (norm_allZerosOn (QubitL n))) := by
  simpa only [CQAssertion.toAssn_ofAssn_true, allPlusA, allZerosA]
    using (qftUniformDeriv n).sound
end Qhl.QFTSource

namespace Qhl.QFTUniform
open Finset QFTTriple
variable (n : ℕ) [NeZero n]

theorem qftUniformValid :
    validTot (σT := ℕ × ℕ)
      (Assn.ofState (allPlusOn (QubitL n)) (norm_allPlusOn (QubitL n))) (qftCir n)
      (Assn.ofState (allZerosOn (QubitL n)) (norm_allZerosOn (QubitL n))) := by
  exact QFTSource.qftUniformValid n

end Qhl.QFTUniform

#print axioms Qhl.QFTSource.qftUniformDeriv
