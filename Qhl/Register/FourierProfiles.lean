import Qhl.Register.Fourier

/-! Orthonormality of the closed QFT product profiles.

The greatest differing input bit supplies one orthogonal tensor factor. These
facts concern the displayed phase profiles, independently of any circuit.
-/
namespace Qhl
open Finset
open scoped ComplexInnerProductSpace

theorem exists_greatest_differing_bit {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    ∃ r : Fin n, x r ≠ y r ∧ ∀ s : Fin n, r < s → x s = y s := by
  classical
  let F := univ.filter fun r => x r ≠ y r
  have hF : F.Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  refine ⟨F.max' hF, (mem_filter.mp (Finset.max'_mem F hF)).2, ?_⟩
  intro s hs
  by_contra h
  have hm : s ∈ F := mem_filter.mpr ⟨mem_univ _, h⟩
  have hle := Finset.le_max' F s hm
  exact (not_le_of_gt hs) hle

theorem inner_qbit_of_ne {b c : Bool} (h : b ≠ c) : (⟪qbit b, qbit c⟫ : ℂ) = 0 := by
  cases b <;> cases c <;> simp_all [inner_q0_q1, inner_q1_q0]

/-- A common relative phase preserves orthogonality of the two head bits. -/
theorem inner_phase_head_of_ne {b c : Bool} (h : b ≠ c) (θ : ℝ) :
    (⟪phaseKet (bitVal b * Real.pi + θ), phaseKet (bitVal c * Real.pi + θ)⟫ : ℂ) = 0 := by
  rw [← phase_phaseKet θ, ← phase_phaseKet θ,
    (phase θ).isUnitary.isIsometryOp, ← H_qbit, ← H_qbit, H.isUnitary.isIsometryOp]
  exact inner_qbit_of_ne h

theorem inner_qftAngle_of_last_difference {n : ℕ} (x y : Fin n → Bool) (r : Fin n)
    (hne : x r ≠ y r) (htail : ∀ s : Fin n, r < s → x s = y s) :
    (⟪phaseKet (qftAngle x r), phaseKet (qftAngle y r)⟫ : ℂ) = 0 := by
  have hsum : (∑ j : Fin (n - 1 - (r : ℕ)),
      bitVal (x (finTarget r.isLt j)) * (2 * Real.pi / 2 ^ ((j : ℕ) + 2))) =
      ∑ j : Fin (n - 1 - (r : ℕ)),
        bitVal (y (finTarget r.isLt j)) * (2 * Real.pi / 2 ^ ((j : ℕ) + 2)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [htail _ (by change (r : ℕ) < r + 1 + (j : ℕ); omega)]
  rw [qftAngle_eq_head_add_ladder x r.isLt, qftAngle_eq_head_add_ladder y r.isLt, hsum]
  exact inner_phase_head_of_ne hne _

/-- At every outer cut, the closed product profiles form an orthonormal basis. -/
theorem inner_qftStageProfile (n k : ℕ) (x y : Fin n → Bool) :
    (⟪prodV (QubitD n) (W := univ) (qftStageFam n x k),
      prodV (QubitD n) (W := univ) (qftStageFam n y k)⟫ : ℂ) =
      if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [inner_self_eq_norm_sq_to_K, norm_prodV_eq_one _ (norm_qftStageFam n x k)]
  · rw [if_neg hxy, prodV_inner (QubitD n) (W := (univ : Finset (QubitL n)))]
    obtain ⟨r, hr, htail⟩ := exists_greatest_differing_bit hxy
    apply Finset.prod_eq_zero (mem_univ (⟨r, mem_univ r⟩ : ↥(univ : Finset (Fin n))))
    change (⟪qftStageFam n x k r, qftStageFam n y k r⟫ : ℂ) = 0
    unfold qftStageFam
    split_ifs
    · exact inner_qftAngle_of_last_difference x y r hr htail
    · exact inner_qbit_of_ne hr

/-- The partial controlled-phase sum also only depends on higher input bits. -/
theorem qftLadBits_eq_of_tail (n : ℕ) [NeZero n] (x y : Fin n → Bool)
    {k : ℕ} (hk : k < n)
    (htail : ∀ s : Fin n, k < (s : ℕ) → x s = y s) :
    qftLadBits n x k = qftLadBits n y k := by
  funext j
  apply htail
  rw [cell_val n (by have := j.isLt; omega)]
  omega

/-- Partial phases retain an orthonormal basis, including the empty off-range ladder. -/
theorem inner_qftLadderProfile (n : ℕ) [NeZero n] (k j : ℕ)
    (x y : Fin n → Bool) :
    (⟪prodV (QubitD n) (W := univ) (qftLadderFamN n x k j),
      prodV (QubitD n) (W := univ) (qftLadderFamN n y k j)⟫ : ℂ) =
      if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [inner_self_eq_norm_sq_to_K, norm_prodV_eq_one _ (norm_qftLadderFamN n x k j)]
  · rw [if_neg hxy, prodV_inner (QubitD n) (W := (univ : Finset (QubitL n)))]
    obtain ⟨r, hr, htail⟩ := exists_greatest_differing_bit hxy
    apply Finset.prod_eq_zero (mem_univ (⟨r, mem_univ r⟩ : ↥(univ : Finset (Fin n))))
    change (⟪qftLadderFamN n x k j r, qftLadderFamN n y k j r⟫ : ℂ) = 0
    by_cases hrk : r = cell n k
    · subst r
      have hbits : qftLadBits n x k = qftLadBits n y k := by
        by_cases hk : k < n
        · apply qftLadBits_eq_of_tail n x y hk
          intro s hs
          apply htail
          change (cell n k : ℕ) < s
          rwa [cell_val n hk]
        · funext j
          have hj := j.isLt
          omega
      rw [qftLadderFamN_ctrl, qftLadderFamN_ctrl, qftHeadPhase, qftHeadPhase,
        hbits]
      exact inner_phase_head_of_ne hr _
    · simp only [qftLadderFamN, qftLadderFam, Function.update_of_ne hrk,
        qftStageMidN, qftStageFam]
      split_ifs
      · exact inner_qftAngle_of_last_difference x y r hr htail
      · exact inner_qbit_of_ne hr

/-- The explicit reversal profile permutes the full phase factors. -/
theorem inner_qftRevProfile (n k : ℕ) (x y : Fin n → Bool) :
    (⟪prodV (QubitD n) (W := univ) (qftRevFamN n x k),
      prodV (QubitD n) (W := univ) (qftRevFamN n y k)⟫ : ℂ) =
      if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [inner_self_eq_norm_sq_to_K, qftRevFamN,
      norm_prodV_eq_one _ (norm_qftRevFam _ (fun _ => norm_phaseKet _) k)]
  · rw [if_neg hxy, prodV_inner (QubitD n) (W := (univ : Finset (QubitL n)))]
    obtain ⟨r, hr, htail⟩ := exists_greatest_differing_bit hxy
    by_cases hp : (r : ℕ) < k ∨ n - 1 - k < (r : ℕ)
    · apply Finset.prod_eq_zero
        (mem_univ (⟨revIdx r, mem_univ _⟩ : ↥(univ : Finset (Fin n))))
      have hs : (revIdx r : ℕ) < k ∨ n - 1 - k < (revIdx r : ℕ) := by
        rw [revIdx_val]
        have := r.isLt
        omega
      simp only [qftRevFamN, qftRevFam, if_pos hs, revIdx_revIdx]
      exact inner_qftAngle_of_last_difference x y r hr htail
    · apply Finset.prod_eq_zero (mem_univ (⟨r, mem_univ _⟩ : ↥(univ : Finset (Fin n))))
      simp only [qftRevFamN, qftRevFam, if_neg hp]
      exact inner_qftAngle_of_last_difference x y r hr htail

end Qhl

#print axioms Qhl.inner_qftStageProfile
#print axioms Qhl.inner_qftLadderProfile
#print axioms Qhl.inner_qftRevProfile
