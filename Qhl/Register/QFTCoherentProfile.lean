import Qhl.Register.FourierProfiles

/-! Coherent sums of closed QFT profiles and their phase-exact local identities. -/
namespace Qhl.QFTCoherentProfile
open Finset
open scoped ComplexInnerProductSpace

variable (n : ℕ)

/-- Coherent extension of an independently specified family of basis profiles. -/
noncomputable def combine (ψ : HS (QubitD n) univ)
    (v : (Fin n → Bool) → HS (QubitD n) univ) : HS (QubitD n) univ :=
  ∑ m : QIdx (QubitD n) univ, ψ m • v (bitsEquiv n m)

theorem combine_inner (ψ χ : HS (QubitD n) univ)
    (v : (Fin n → Bool) → HS (QubitD n) univ)
    (hv : ∀ x y, (⟪v x, v y⟫ : ℂ) = if x = y then 1 else 0) :
    (⟪combine n ψ v, combine n χ v⟫ : ℂ) = ⟪ψ, χ⟫ := by
  classical
  have he (a b : QIdx (QubitD n) univ) : bitsEquiv n a = bitsEquiv n b ↔ a = b :=
    (bitsEquiv n).injective.eq_iff
  rw [dot_cdv (QubitD n) ψ χ]
  simp only [combine, sum_inner, inner_smul_left, inner_sum, inner_smul_right, hv, he]
  simp [mul_ite, cdv, mul_comm]

theorem combine_norm (ψ : HS (QubitD n) univ)
    (v : (Fin n → Bool) → HS (QubitD n) univ)
    (hv : ∀ x y, (⟪v x, v y⟫ : ℂ) = if x = y then 1 else 0) :
    ‖combine n ψ v‖ = ‖ψ‖ := by
  have h := combine_inner n ψ ψ v hv
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hs : ‖combine n ψ v‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (combine n ψ v), norm_nonneg ψ]

theorem combine_map (ψ : HS (QubitD n) univ)
    (v : (Fin n → Bool) → HS (QubitD n) univ) (U : EndM (QubitD n) univ) :
    U (combine n ψ v) = combine n ψ (fun x => U (v x)) := by
  simp only [combine, map_sum, map_smul]

noncomputable def stage (ψ : HS (QubitD n) univ) (k : ℕ) : HS (QubitD n) univ :=
  combine n ψ (fun x => prodV (QubitD n) (W := univ) (qftStageFam n x k))

noncomputable def reversal (ψ : HS (QubitD n) univ) (k : ℕ) : HS (QubitD n) univ :=
  combine n ψ (fun x => prodV (QubitD n) (W := univ) (qftRevFamN n x k))

theorem norm_stage (ψ : HS (QubitD n) univ) (k : ℕ) : ‖stage n ψ k‖ = ‖ψ‖ :=
  combine_norm n ψ _ (inner_qftStageProfile n k)

theorem norm_reversal (ψ : HS (QubitD n) univ) (k : ℕ) : ‖reversal n ψ k‖ = ‖ψ‖ :=
  combine_norm n ψ _ (inner_qftRevProfile n k)

theorem stage_zero (ψ : HS (QubitD n) univ) : stage n ψ 0 = ψ := by
  simp only [stage, combine, qftStageFam_zero, qbit, prodV_single]
  exact (dec_dv (QubitD n) ψ).symm

theorem stage_full_eq_reversal_zero (ψ : HS (QubitD n) univ) :
    stage n ψ n = reversal n ψ 0 := by
  simp only [stage, reversal, qftRevFamN, qftRevFam_zero, qftStageFam_full]

theorem reversal_full (ψ : HS (QubitD n) univ) :
    reversal n ψ (n / 2) = (qftOp n : EndM (QubitD n) univ) ψ := by
  have hprofile (x : Fin n → Bool) :
      prodV (QubitD n) (W := univ) (qftRevFamN n x (n / 2)) = fourierState n x := by
    rw [qftRevFamN, qftRevFam_half, fourierState_eq_prodV]
    rfl
  have hexpand := congrArg (fun v => (qftOp n : EndM (QubitD n) univ) v)
    (dec_dv (QubitD n) ψ)
  have hcolumn (m : QIdx (QubitD n) univ) :
      (qftOp n : EndM (QubitD n) univ) (deltav (QubitD n) m) =
        fourierState n (bitsEquiv n m) := qftOp_deltav n (bitsEquiv n m)
  rw [map_sum] at hexpand
  simp only [map_smul, cdv, hcolumn] at hexpand
  simpa only [reversal, combine, hprofile] using hexpand.symm

variable [NeZero n]

noncomputable def ladder (ψ : HS (QubitD n) univ) (k j : ℕ) : HS (QubitD n) univ :=
  combine n ψ (fun x => prodV (QubitD n) (W := univ) (qftLadderFamN n x k j))

theorem norm_ladder (ψ : HS (QubitD n) univ) (k j : ℕ) :
    ‖ladder n ψ k j‖ = ‖ψ‖ := combine_norm n ψ _ (inner_qftLadderProfile n k j)

noncomputable def mid (ψ : HS (QubitD n) univ) (k : ℕ) : HS (QubitD n) univ :=
  ladder n ψ k 0

theorem norm_mid (ψ : HS (QubitD n) univ) (k : ℕ) : ‖mid n ψ k‖ = ‖ψ‖ :=
  norm_ladder n ψ k 0

theorem ladder_zero (ψ : HS (QubitD n) univ) (k : ℕ) : ladder n ψ k 0 = mid n ψ k := rfl

theorem ladder_full (ψ : HS (QubitD n) univ) {k : ℕ} (hk : k < n) :
    ladder n ψ k (n - 1 - k) = stage n ψ (k + 1) := by
  simp only [ladder, stage, qftLadderFamN_full n _ hk]

/-- The Hadamard identity extends the exact product-profile identity by linearity. -/
theorem hadamard_step (ψ : HS (QubitD n) univ) {k : ℕ} (hk : k < n) :
    gateAt (QubitL n) (cell n k) H (stage n ψ k) = ladder n ψ k 0 := by
  rw [stage, combine_map]
  unfold ladder
  congr 1
  funext x
  rw [gateAt_prodV, qftStageMidN_eq_update_H n x hk, qftLadderFamN_zero]

/-- One controlled rotation preserves all relative phases in the coherent sum. -/
theorem ladder_step (ψ : HS (QubitD n) univ) {k j : ℕ}
    (hk : k < n) (hj : j < n - 1 - k)
    (hne : cell n k ≠ cell n (k + 1 + j)) :
    regLift (D := QubitD n) (Reg.pair (cell n k) (cell n (k + 1 + j)) hne)
        (pairGate (D := QubitD n) (cell n k) (cell n (k + 1 + j)) hne
          (cphase (2 * Real.pi / 2 ^ (j + 2)))) (ladder n ψ k j) =
      ladder n ψ k (j + 1) := by
  rw [ladder, combine_map]
  unfold ladder
  congr 1
  funext x
  exact regLift_cphase_qftLadderFamN n x hk hj hne

/-- One swap acts on the explicit reversal profile, extended coherently. -/
theorem reversal_step (ψ : HS (QubitD n) univ) {k : ℕ} (hk : k < n / 2)
    (hne : cell n k ≠ cell n (n - 1 - k)) :
    regLift (D := QubitD n) (Reg.pair (cell n k) (cell n (n - 1 - k)) hne)
        (pairGate (D := QubitD n) (cell n k) (cell n (n - 1 - k)) hne SWAP)
        (reversal n ψ k) = reversal n ψ (k + 1) := by
  rw [reversal, combine_map]
  unfold reversal
  congr 1
  funext x
  rw [regLift_pairGate_prodV (cell n k) (cell n (n - 1 - k)) hne SWAP
    (qftRevFamN n x k) (SWAP_vpair _ _), qftRevFamN_left n x hk,
    qftRevFamN_right n x hk, qftRevFamN_step n x hk]

end Qhl.QFTCoherentProfile

#print axioms Qhl.QFTCoherentProfile.combine_norm
#print axioms Qhl.QFTCoherentProfile.reversal_full
#print axioms Qhl.QFTCoherentProfile.ladder_step
