import Qhl.Register.BKSets
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Closed dyadic interval maps for the Bravyi--Kitaev assertions.

The maps below are binary matrices of specified input intervals. Their
definitions do not contain a gate, an executed prefix, or a program fold.
-/
namespace Qhl.BravyiKitaev
open Finset

/-- Length of the input parity interval at a given dyadic scale. -/
def dyadicLength (ell j : ℕ) : ℕ := 2 ^ min ell (padicValNat 2 (j + 1))

theorem dyadicLength_pos (ell j : ℕ) : 0 < dyadicLength ell j :=
  pow_pos (by decide) _

theorem dyadicLength_dvd (ell j : ℕ) : dyadicLength ell j ∣ j + 1 := by
  apply (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
    (Nat.succ_ne_zero j)).2
  exact min_le_right _ _

theorem dyadicLength_le (ell j : ℕ) : dyadicLength ell j ≤ j + 1 :=
  Nat.le_of_dvd (Nat.succ_pos j) (dyadicLength_dvd ell j)

@[simp] theorem dyadicLength_zero (j : ℕ) : dyadicLength 0 j = 1 := by
  simp [dyadicLength]

theorem dyadicLength_of_dvd {ell j : ℕ} (h : 2 ^ ell ∣ j + 1) :
    dyadicLength ell j = 2 ^ ell := by
  have hv := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
    (Nat.succ_ne_zero j)).1 h
  rw [dyadicLength, min_eq_left hv]

/-- Increasing the scale changes exactly the endpoints of complete blocks. -/
theorem dyadicLength_succ (ell j : ℕ) :
    dyadicLength (ell + 1) j =
      if 2 ^ (ell + 1) ∣ j + 1 then 2 ^ (ell + 1) else dyadicLength ell j := by
  split_ifs with h
  · exact dyadicLength_of_dvd h
  · have hv : padicValNat 2 (j + 1) ≤ ell := by
      have hn := mt (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
        (Nat.succ_ne_zero j)).2 h
      simp only [Nat.succ_eq_add_one] at hn
      omega
    simp only [dyadicLength, min_eq_right hv, min_eq_right (Nat.le_succ_of_le hv)]

/-- Inner-loop interval lengths: completed full blocks use twice the scale. -/
def innerLength (ell k j : ℕ) : ℕ :=
  if 2 ^ (ell + 1) ∣ j + 1 ∧ (j + 1) / 2 ^ (ell + 1) ≤ k
  then 2 ^ (ell + 1) else dyadicLength ell j

theorem innerLength_pos (ell k j : ℕ) : 0 < innerLength ell k j := by
  unfold innerLength
  split
  · exact pow_pos (by decide) _
  · exact dyadicLength_pos ell j

theorem innerLength_le (ell k j : ℕ) : innerLength ell k j ≤ j + 1 := by
  unfold innerLength
  split
  · rename_i h
    exact Nat.le_of_dvd (Nat.succ_pos j) h.1
  · exact dyadicLength_le ell j

@[simp] theorem innerLength_zero (ell j : ℕ) : innerLength ell 0 j = dyadicLength ell j := by
  unfold innerLength
  split
  · rename_i h
    have hp : 0 < 2 ^ (ell + 1) := pow_pos (by decide) _
    have hle := Nat.le_of_dvd (Nat.succ_pos j) h.1
    have hdiv : 1 ≤ (j + 1) / 2 ^ (ell + 1) := (Nat.le_div_iff_mul_le hp).2 (by simpa using hle)
    omega
  · rfl

theorem innerLength_top (ell n : ℕ) (j : Fin n) :
    innerLength ell n j = dyadicLength (ell + 1) j := by
  rw [innerLength, dyadicLength_succ]
  have hdiv : ((j : ℕ) + 1) / 2 ^ (ell + 1) ≤ n :=
    (Nat.div_le_self _ _).trans (by omega)
  simp only [hdiv, and_true]

theorem ctrlN_add_one (ell k : ℕ) :
    ctrlN ell k + 1 = k * 2 ^ (ell + 1) + 2 ^ ell := by
  have hp := two_pow_pos ell
  unfold ctrlN
  omega

theorem tgtN_add_one (ell k : ℕ) :
    tgtN ell k + 1 = (k + 1) * 2 ^ (ell + 1) := by
  have hp := two_pow_pos (ell + 1)
  rw [Nat.succ_mul]
  unfold tgtN
  omega

theorem innerLength_control (ell k : ℕ) : innerLength ell k (ctrlN ell k) = 2 ^ ell := by
  have hdiv : 2 ^ ell ∣ ctrlN ell k + 1 := by
    rw [ctrlN_add_one, pow_succ]
    exact ⟨k * 2 + 1, by ring⟩
  have hndiv : ¬2 ^ (ell + 1) ∣ ctrlN ell k + 1 := by
    rw [ctrlN_add_one]
    intro h
    have h' : 2 ^ (ell + 1) ∣ 2 ^ ell :=
      (Nat.dvd_add_right (dvd_mul_left _ _)).1 h
    exact (Nat.not_dvd_of_pos_of_lt (two_pow_pos ell)
      (Nat.pow_lt_pow_succ one_lt_two)) h'
  simp only [innerLength, hndiv, false_and, ↓reduceIte]
  exact dyadicLength_of_dvd hdiv

theorem innerLength_target_before (ell k : ℕ) :
    innerLength ell k (tgtN ell k) = 2 ^ ell := by
  have hp := two_pow_pos (ell + 1)
  have hdiv : 2 ^ ell ∣ tgtN ell k + 1 := by
    rw [tgtN_add_one, pow_succ]
    exact ⟨(k + 1) * 2, by ring⟩
  rw [innerLength, tgtN_add_one, Nat.mul_div_left _ hp]
  simp only [Nat.not_succ_le_self, and_false, ↓reduceIte]
  exact dyadicLength_of_dvd hdiv

theorem innerLength_target_after (ell k : ℕ) :
    innerLength ell (k + 1) (tgtN ell k) = 2 ^ (ell + 1) := by
  rw [innerLength, tgtN_add_one, Nat.mul_div_left _ (two_pow_pos (ell + 1))]
  simp only [dvd_mul_left, le_refl, and_self, ↓reduceIte]

/-- Advancing the block bound changes only its endpoint row. -/
theorem innerLength_succ_of_ne (ell k j : ℕ) (hne : j ≠ tgtN ell k) :
    innerLength ell (k + 1) j = innerLength ell k j := by
  have hiff : (2 ^ (ell + 1) ∣ j + 1 ∧ (j + 1) / 2 ^ (ell + 1) ≤ k + 1) ↔
      (2 ^ (ell + 1) ∣ j + 1 ∧ (j + 1) / 2 ^ (ell + 1) ≤ k) := by
    constructor
    · rintro ⟨hd, hb⟩
      refine ⟨hd, ?_⟩
      by_contra hn
      have hq : (j + 1) / 2 ^ (ell + 1) = k + 1 := by omega
      have he : j + 1 = (k + 1) * 2 ^ (ell + 1) := by
        rw [← hq]
        exact (Nat.div_mul_cancel hd).symm
      have ht := tgtN_add_one ell k
      exact hne (by omega)
    · rintro ⟨hd, hb⟩
      exact ⟨hd, Nat.le_succ_of_le hb⟩
  simp only [innerLength, hiff]

/-- Matrix of intervals ending at the corresponding row. -/
def intervalMat {n : ℕ} (length : Fin n → ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if (i : ℕ) + 1 - length i ≤ j ∧ (j : ℕ) ≤ i then 1 else 0

theorem intervalMat_diag {n : ℕ} (length : Fin n → ℕ)
    (hpos : ∀ i, 0 < length i) (i : Fin n) : intervalMat length i i = 1 := by
  have hp := hpos i
  have hle : (i : ℕ) + 1 - length i ≤ i := by omega
  simp only [intervalMat, hle, le_refl, and_self, ↓reduceIte]

theorem intervalMat_upper {n : ℕ} (length : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    intervalMat length i j = 0 := by
  have hn : ¬((i : ℕ) + 1 - length i ≤ j ∧ (j : ℕ) ≤ i) := by
    have hij : (i : ℕ) < j := h
    omega
  simp only [intervalMat, if_neg hn]

theorem intervalMat_det {n : ℕ} (length : Fin n → ℕ) (hpos : ∀ i, 0 < length i) :
    (intervalMat length).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (fun _ _ h => intervalMat_upper length h)]
  simp only [intervalMat_diag length hpos, Finset.prod_const_one]

theorem intervalMat_isUnit_det {n : ℕ} (length : Fin n → ℕ)
    (hpos : ∀ i, 0 < length i) : IsUnit (intervalMat length).det := by
  rw [intervalMat_det length hpos]
  exact isUnit_one

theorem intervalMat_mul_inv {n : ℕ} (length : Fin n → ℕ) (hpos : ∀ i, 0 < length i) :
    intervalMat length * (intervalMat length)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (intervalMat_isUnit_det length hpos)

theorem intervalMat_inv_mul {n : ℕ} (length : Fin n → ℕ) (hpos : ∀ i, 0 < length i) :
    (intervalMat length)⁻¹ * intervalMat length = 1 :=
  Matrix.nonsing_inv_mul _ (intervalMat_isUnit_det length hpos)

/-- The parity array determined by the row intervals. -/
def intervalBits {n : ℕ} (length : Fin n → ℕ) (f : Fin n → Bool) : Fin n → Bool :=
  fun i => decide ((intervalMat length).mulVec (fun j => bitZ (f j)) i = 1)

noncomputable def intervalInvBits {n : ℕ} (length : Fin n → ℕ)
    (g : Fin n → Bool) : Fin n → Bool :=
  fun i => decide ((intervalMat length)⁻¹.mulVec (fun j => bitZ (g j)) i = 1)

theorem intervalBits_inv {n : ℕ} (length : Fin n → ℕ) (hpos : ∀ i, 0 < length i)
    (g : Fin n → Bool) : intervalBits length (intervalInvBits length g) = g := by
  funext i
  have h1 : (fun j => bitZ (intervalInvBits length g j)) =
      (intervalMat length)⁻¹.mulVec (fun j => bitZ (g j)) := by
    funext j
    rw [intervalInvBits, bitZ_decide]
  rw [intervalBits, h1, Matrix.mulVec_mulVec, intervalMat_mul_inv length hpos,
    Matrix.one_mulVec, decide_bitZ_eq]

theorem intervalInvBits_bits {n : ℕ} (length : Fin n → ℕ) (hpos : ∀ i, 0 < length i)
    (f : Fin n → Bool) : intervalInvBits length (intervalBits length f) = f := by
  funext i
  have h1 : (fun j => bitZ (intervalBits length f j)) =
      (intervalMat length).mulVec (fun j => bitZ (f j)) := by
    funext j
    rw [intervalBits, bitZ_decide]
  rw [intervalInvBits, h1, Matrix.mulVec_mulVec, intervalMat_inv_mul length hpos,
    Matrix.one_mulVec, decide_bitZ_eq]

/-- Every positive interval profile gives an invertible binary map. -/
noncomputable def intervalEquiv {n : ℕ} (length : Fin n → ℕ)
    (hpos : ∀ i, 0 < length i) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := intervalBits length
  invFun := intervalInvBits length
  left_inv := intervalInvBits_bits length hpos
  right_inv := intervalBits_inv length hpos

theorem intervalMat_one (n : ℕ) : intervalMat (fun _ : Fin n => 1) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [intervalMat]
  · have hv : (i : ℕ) ≠ j := fun he => h (Fin.ext he)
    have hn : ¬((i : ℕ) + 1 - 1 ≤ j ∧ (j : ℕ) ≤ i) := by omega
    rw [intervalMat, if_neg hn, Matrix.one_apply_ne h]

/-- The outer parity array, defined by the fixed dyadic intervals. -/
def dyadicBits (x ell : ℕ) (f : Fin (2 ^ x) → Bool) : Fin (2 ^ x) → Bool :=
  intervalBits (fun j => dyadicLength ell j) f

/-- The inner parity array, defined by its block-bound interval profile. -/
def innerBits (x ell k : ℕ) (f : Fin (2 ^ x) → Bool) : Fin (2 ^ x) → Bool :=
  intervalBits (fun j => innerLength ell k j) f

@[simp] theorem dyadicBits_zero (x : ℕ) (f : Fin (2 ^ x) → Bool) :
    dyadicBits x 0 f = f := by
  funext i
  simp only [dyadicBits, intervalBits, dyadicLength_zero, intervalMat_one,
    Matrix.one_mulVec, decide_bitZ_eq]

@[simp] theorem innerBits_zero (x ell : ℕ) (f : Fin (2 ^ x) → Bool) :
    innerBits x ell 0 f = dyadicBits x ell f := by
  simp only [innerBits, dyadicBits, innerLength_zero]

theorem innerBits_top (x ell : ℕ) (f : Fin (2 ^ x) → Bool) :
    innerBits x ell (2 ^ x) f = dyadicBits x (ell + 1) f := by
  simp only [innerBits, dyadicBits, innerLength_top]

theorem intervalMat_target_step {x ell k : ℕ} (hlive : liveG x ell k)
    (j : Fin (2 ^ x)) :
    intervalMat (fun i : Fin (2 ^ x) => innerLength ell (k + 1) i) (cellT x ell k) j =
      intervalMat (fun i : Fin (2 ^ x) => innerLength ell k i) (cellC x ell k) j +
      intervalMat (fun i : Fin (2 ^ x) => innerLength ell k i) (cellT x ell k) j := by
  have hp := two_pow_pos ell
  have htwo := two_pow_succ ell
  simp only [intervalMat, cellT_val_of_live hlive, cellC_val_of_live hlive,
    innerLength_target_after, innerLength_target_before, innerLength_control]
  unfold tgtN ctrlN
  split_ifs <;> norm_num <;> omega

/-- A single CNOT joins the two half-block parities. -/
theorem innerBits_succ_live {x ell k : ℕ} (hlive : liveG x ell k)
    (f : Fin (2 ^ x) → Bool) :
    innerBits x ell (k + 1) f =
      cnotBit (cellC x ell k) (cellT x ell k) (innerBits x ell k f) := by
  funext i
  by_cases hi : i = cellT x ell k
  · subst i
    simp only [cnotBit, Function.update_self, innerBits, intervalBits]
    rw [← decide_add_eq_one]
    congr 1
    simp only [Matrix.mulVec, dotProduct, intervalMat_target_step hlive,
      add_mul, Finset.sum_add_distrib]
  · have hn : (i : ℕ) ≠ tgtN ell k := by
      intro he
      apply hi
      apply Fin.ext
      exact he.trans (cellT_val_of_live hlive).symm
    simp only [cnotBit, Function.update_of_ne hi, innerBits, intervalBits,
      Matrix.mulVec, dotProduct, intervalMat, innerLength_succ_of_ne ell k i hn]
    rfl

/-- An absent block has no endpoint in the array, so its profile is unchanged. -/
theorem innerBits_succ_dead {x ell k : ℕ} (hdead : ¬liveG x ell k)
    (f : Fin (2 ^ x) → Bool) :
    innerBits x ell (k + 1) f = innerBits x ell k f := by
  have ht : 2 ^ x ≤ tgtN ell k := by
    have he := tgtN_add_one ell k
    unfold liveG at hdead
    omega
  have hlen (i : Fin (2 ^ x)) : innerLength ell (k + 1) i = innerLength ell k i :=
    innerLength_succ_of_ne ell k i (by have := i.isLt; omega)
  simp only [innerBits, hlen]

theorem dyadicVal_le (x : ℕ) (j : Fin (2 ^ x)) : padicValNat 2 (j + 1) ≤ x := by
  by_contra hn
  have hv : x + 1 ≤ padicValNat 2 (j : ℕ).succ := by
    change x + 1 ≤ padicValNat 2 ((j : ℕ) + 1)
    omega
  have hd : 2 ^ (x + 1) ∣ (j : ℕ) + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
      (Nat.succ_ne_zero j)).2 hv
  have hb := Nat.le_of_dvd (Nat.succ_pos j) hd
  have hp := Nat.pow_lt_pow_succ (n := x) one_lt_two
  have hj := j.isLt
  omega

theorem dyadicLength_low (x : ℕ) (j : Fin (2 ^ x)) :
    dyadicLength (x + 1) j = dyadicLength x j := by
  have hv := dyadicVal_le x j
  simp only [dyadicLength, min_eq_right hv, min_eq_right (Nat.le_succ_of_le hv)]

theorem dyadicVal_add_pow {x a : ℕ} (ha : 0 < a) (hlt : a < 2 ^ x) :
    padicValNat 2 (2 ^ x + a) = padicValNat 2 a := by
  let v := padicValNat 2 a
  have hv : v < x := by
    by_contra hn
    have hd : 2 ^ x ∣ a :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
        (Nat.ne_of_gt ha)).2 (by omega)
    exact (Nat.not_dvd_of_pos_of_lt ha hlt) hd
  have had : 2 ^ v ∣ a :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
      (Nat.ne_of_gt ha)).2 (Nat.le_refl _)
  have hd : 2 ^ v ∣ 2 ^ x + a :=
    Nat.dvd_add (pow_dvd_pow 2 (Nat.le_of_lt hv)) had
  have hnd : ¬2 ^ (v + 1) ∣ 2 ^ x + a := by
    intro h
    have hpow : 2 ^ (v + 1) ∣ 2 ^ x := pow_dvd_pow 2 hv
    have hbad := (Nat.dvd_add_right hpow).1 h
    have hle := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
      (Nat.ne_of_gt ha)).1 hbad
    omega
  have hsum : 2 ^ x + a ≠ 0 := by omega
  have hlo := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hsum).1 hd
  have hhi := mt (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hsum).2 hnd
  omega

theorem dyadicLength_upper {x : ℕ} (j : Fin (2 ^ x)) (hj : j ≠ lastF x) :
    dyadicLength (x + 1) (2 ^ x + j) = dyadicLength x j := by
  have hlt : (j : ℕ) + 1 < 2 ^ x := by
    have hp := two_pow_pos x
    have hne : (j : ℕ) ≠ 2 ^ x - 1 := fun h => hj (Fin.ext h)
    have := j.isLt
    omega
  have hv := dyadicVal_le x j
  simp only [dyadicLength, Nat.add_assoc, dyadicVal_add_pow (Nat.succ_pos j) hlt,
    min_eq_right hv, min_eq_right (Nat.le_succ_of_le hv)]

theorem dyadicLength_last (x : ℕ) : dyadicLength x (2 ^ x - 1) = 2 ^ x := by
  apply dyadicLength_of_dvd
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (ne_of_gt (two_pow_pos x)))]

/-- The interval description agrees with the independent recursive BK matrix. -/
theorem intervalMat_eq_bkMat : ∀ x,
    intervalMat (fun i : Fin (2 ^ x) => dyadicLength x i) = bkMat x
  | 0 => by
      rw [bkMat_zero]
      simp only [dyadicLength_zero]
      exact intervalMat_one (2 ^ 0)
  | x + 1 => by
      ext i j
      rcases lowE_or_uppE x i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases lowE_or_uppE x j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [bkMat_low_low, ← intervalMat_eq_bkMat x]
        simp only [intervalMat, lowE_val, dyadicLength_low]
      · rw [bkMat_low_upp]
        have hi := i.isLt
        simp only [intervalMat, lowE_val, uppE_val]
        rw [if_neg (by omega)]
      · rw [bkMat_upp_low]
        by_cases hi : i = lastF x
        · subst i
          rw [if_pos rfl, uppE_lastF]
          simp only [intervalMat, lastF_val, dyadicLength_last, lowE_val]
          have hj := j.isLt
          have hp := two_pow_pos x
          have ht := two_pow_succ x
          rw [if_pos (by omega)]
        · rw [if_neg hi]
          simp only [intervalMat, uppE_val, lowE_val, dyadicLength_upper i hi]
          have hl := dyadicLength_le x i
          have hj := j.isLt
          rw [if_neg (by omega)]
      · rw [bkMat_upp_upp]
        by_cases hi : i = lastF x
        · subst i
          rw [bkMat_lastF_row, uppE_lastF]
          simp only [intervalMat, lastF_val, dyadicLength_last, uppE_val]
          have hj := j.isLt
          have hp := two_pow_pos x
          have ht := two_pow_succ x
          rw [if_pos (by omega)]
        · rw [← intervalMat_eq_bkMat x]
          simp only [intervalMat, uppE_val, dyadicLength_upper i hi]
          have hl := dyadicLength_le x i
          have he : (2 ^ x + (i : ℕ) + 1 - dyadicLength x i ≤ 2 ^ x + j ∧
              2 ^ x + (j : ℕ) ≤ 2 ^ x + i) ↔
              ((i : ℕ) + 1 - dyadicLength x i ≤ j ∧ (j : ℕ) ≤ i) := by omega
          simp only [he]

theorem dyadicBits_top (x : ℕ) (f : Fin (2 ^ x) → Bool) :
    dyadicBits x x f = bkVec x f := by
  funext i
  simp only [dyadicBits, intervalBits, intervalMat_eq_bkMat, bkVec, bkVecZ]
  rfl

end Qhl.BravyiKitaev

#print axioms Qhl.BravyiKitaev.intervalEquiv
