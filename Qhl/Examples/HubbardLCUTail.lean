import Qhl.Examples.HubbardLCUProgram
import Mathlib.Tactic.Module

/-!
# Weighted-tail coefficient profiles for LCU

The arrays here are finite weighted sums, independent of the preparation
program. Their two-entry identities discharge the local Givens obligations.
-/

namespace Qhl.HubbardLCUTail

open Qhl Qhl.HubbardLCU Finset

variable (x : ℕ) (hx : 0 < x) (σ : ST)
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

noncomputable def tailSum (C : AncL x → M) (j : ℕ) : M :=
  ∑ i : AncL x, if j ≤ (i : ℕ) then ((am x hx σ i ^ 2 : ℝ) : ℂ) • C i else 0

noncomputable def mean (C : AncL x → M) (j : ℕ) : M :=
  (((tl x hx σ j ^ 2 : ℝ) : ℂ))⁻¹ • tailSum x hx σ C j

noncomputable def detail (C : AncL x → M) (j : ℕ) : M :=
  if hj : 0 < j ∧ j < HubbardLCU.NT x then
    ((am x hx σ ⟨j - 1, by omega⟩ * tl x hx σ j / tl x hx σ (j - 1) : ℝ) : ℂ) •
      (mean x hx σ C j - C ⟨j - 1, by omega⟩)
  else 0

noncomputable def profile (C : AncL x → M) (j : ℕ) (i : AncL x) : M :=
  if (i : ℕ) < j then (am x hx σ i : ℂ) • C i
  else if (i : ℕ) = j then (tl x hx σ j : ℂ) • mean x hx σ C j
  else detail x hx σ C i

lemma am_eq_zero_of_tail_eq_zero (j : ℕ) (hj : tl x hx σ j = 0)
    (i : AncL x) (hi : j ≤ (i : ℕ)) : am x hx σ i = 0 := by
  have hsum : (∑ k : AncL x, if j ≤ (k : ℕ) then am x hx σ k ^ 2 else 0) = 0 := by
    have h := Real.sq_sqrt (tl_sum_nonneg x hx σ j)
    change tl x hx σ j ^ 2 = _ at h
    simpa [hj] using h.symm
  have hle := Finset.single_le_sum (f := fun k : AncL x =>
    if j ≤ (k : ℕ) then am x hx σ k ^ 2 else 0)
    (fun k _ => by split_ifs <;> positivity) (mem_univ i)
  rw [if_pos hi, hsum] at hle
  nlinarith [sq_nonneg (am x hx σ i)]

lemma tailSum_eq_zero_of_tail_eq_zero (C : AncL x → M) (j : ℕ)
    (hj : tl x hx σ j = 0) : tailSum x hx σ C j = 0 := by
  unfold tailSum
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : j ≤ (i : ℕ)
  · simp [hi, am_eq_zero_of_tail_eq_zero x hx σ j hj i hi]
  · simp [hi]

lemma tail_mass_smul_mean (C : AncL x → M) (j : ℕ) :
    ((tl x hx σ j ^ 2 : ℝ) : ℂ) • mean x hx σ C j = tailSum x hx σ C j := by
  by_cases hj : tl x hx σ j = 0
  · simp [mean, hj, tailSum_eq_zero_of_tail_eq_zero x hx σ C j hj]
  · rw [mean, smul_smul, mul_inv_cancel₀, one_smul]
    exact_mod_cast pow_ne_zero 2 hj

lemma tailSum_succ (C : AncL x → M) (j : ℕ) (hj : j < HubbardLCU.NT x) :
    tailSum x hx σ C j = ((am x hx σ ⟨j, hj⟩ ^ 2 : ℝ) : ℂ) • C ⟨j, hj⟩
      + tailSum x hx σ C (j + 1) := by
  have hsplit : ∀ i : AncL x,
      (if j ≤ (i : ℕ) then ((am x hx σ i ^ 2 : ℝ) : ℂ) • C i else 0) =
      (if i = ⟨j, hj⟩ then ((am x hx σ ⟨j, hj⟩ ^ 2 : ℝ) : ℂ) • C ⟨j, hj⟩ else 0)
       + (if j + 1 ≤ (i : ℕ) then ((am x hx σ i ^ 2 : ℝ) : ℂ) • C i else 0) := by
    intro i
    by_cases hi : i = ⟨j, hj⟩
    · subst hi
      simp
    · have hne : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
      by_cases hji : j ≤ (i : ℕ)
      · rw [if_pos hji, if_neg hi, if_pos (by omega), zero_add]
      · rw [if_neg hji, if_neg hi, if_neg (by omega), zero_add]
  unfold tailSum
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ (⟨j, hj⟩ : AncL x), if_pos (mem_univ _)]

lemma mean_split (C : AncL x → M) (j : ℕ) (hj : j < HubbardLCU.NT x) :
    mean x hx σ C j =
      (((tl x hx σ j ^ 2 : ℝ) : ℂ))⁻¹ •
        (((am x hx σ ⟨j, hj⟩ ^ 2 : ℝ) : ℂ) • C ⟨j, hj⟩ +
          ((tl x hx σ (j + 1) ^ 2 : ℝ) : ℂ) • mean x hx σ C (j + 1)) := by
  rw [mean, tailSum_succ x hx σ C j hj,
    tail_mass_smul_mean x hx σ C (j + 1)]

lemma detail_succ (C : AncL x → M) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    detail x hx σ C (j + 1) =
      ((am x hx σ ⟨j, by omega⟩ * tl x hx σ (j + 1) / tl x hx σ j : ℝ) : ℂ) •
        (mean x hx σ C (j + 1) - C ⟨j, by omega⟩) := by
  simp [detail, hj]

lemma profile_at (C : AncL x → M) (j : ℕ) (hj : j < HubbardLCU.NT x) :
    profile x hx σ C j ⟨j,hj⟩ = (tl x hx σ j : ℂ) • mean x hx σ C j := by
  simp [profile]

lemma profile_next (C : AncL x → M) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    profile x hx σ C j ⟨j + 1,hj⟩ = detail x hx σ C (j + 1) := by
  simp [profile]

lemma profile_succ_of_ne (C : AncL x → M) (j : ℕ) (i : AncL x)
    (hi : (i : ℕ) ≠ j) (hi' : (i : ℕ) ≠ j + 1) :
    profile x hx σ C j i = profile x hx σ C (j + 1) i := by
  have hlt : ((i : ℕ) < j) ↔ (i : ℕ) < j + 1 := by omega
  simp only [profile, hi, hi', if_false, hlt]

lemma profile_succ_at (C : AncL x → M) (j : ℕ) (hj : j < HubbardLCU.NT x) :
    profile x hx σ C (j + 1) ⟨j,hj⟩ = (am x hx σ ⟨j,hj⟩ : ℂ) • C ⟨j,hj⟩ := by
  simp [profile]

lemma profile_zero (C : AncL x → M) (i : AncL x) :
    profile x hx σ C 0 i =
      if (i : ℕ) = 0 then mean x hx σ C 0 else detail x hx σ C i := by
  simp [profile, tl_zero]

lemma tailSum_last (C : AncL x → M) (hj : HubbardLCU.NT x - 1 < HubbardLCU.NT x) :
    tailSum x hx σ C (HubbardLCU.NT x - 1) =
      ((am x hx σ ⟨HubbardLCU.NT x - 1,hj⟩ ^ 2 : ℝ) : ℂ) • C ⟨HubbardLCU.NT x - 1,hj⟩ := by
  unfold tailSum
  have heq : ∀ i : AncL x, (HubbardLCU.NT x - 1 ≤ (i : ℕ)) ↔ i = ⟨HubbardLCU.NT x - 1,hj⟩ := by
    intro i
    constructor
    · intro h
      apply Fin.ext
      change (i : ℕ) = HubbardLCU.NT x - 1
      have := i.isLt
      omega
    · intro h
      subst h
      exact le_rfl
  simp only [heq]
  simp

lemma profile_full (C : AncL x → M) (i : AncL x) :
    profile x hx σ C (HubbardLCU.NT x - 1) i = (am x hx σ i : ℂ) • C i := by
  have hj : HubbardLCU.NT x - 1 < HubbardLCU.NT x := by have := NT_pos x hx; omega
  by_cases hi : (i : ℕ) < HubbardLCU.NT x - 1
  · simp [profile, hi]
  · have hival : (i : ℕ) = HubbardLCU.NT x - 1 := by have := i.isLt; omega
    have hieq : i = ⟨HubbardLCU.NT x - 1,hj⟩ := Fin.ext hival
    subst hieq
    rw [profile_at x hx σ C (HubbardLCU.NT x - 1) hj, mean,
      tailSum_last x hx σ C hj, tl_last x hx σ hj]
    by_cases hz : am x hx σ ⟨HubbardLCU.NT x - 1,hj⟩ = 0
    · simp [hz]
    · have hzc : (am x hx σ ⟨HubbardLCU.NT x - 1,hj⟩ : ℂ) ≠ 0 := by exact_mod_cast hz
      simp only [Complex.ofReal_pow]
      rw [smul_smul ((am x hx σ ⟨HubbardLCU.NT x - 1,hj⟩ : ℂ)^2)⁻¹
          ((am x hx σ ⟨HubbardLCU.NT x - 1,hj⟩ : ℂ)^2),
        inv_mul_cancel₀ (pow_ne_zero 2 hzc), one_smul]

lemma mean_zero (C : AncL x → M) :
    mean x hx σ C 0 = ∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ) • C i := by
  simp [mean, tl_zero, tailSum]

lemma tailSum_add (C D : AncL x → M) (j : ℕ) :
    tailSum x hx σ (fun i => C i + D i) j =
      tailSum x hx σ C j + tailSum x hx σ D j := by
  unfold tailSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [smul_add]

lemma mean_add (C D : AncL x → M) (j : ℕ) :
    mean x hx σ (fun i => C i + D i) j =
      mean x hx σ C j + mean x hx σ D j := by
  simp only [mean, tailSum_add, smul_add]

lemma detail_add (C D : AncL x → M) (j : ℕ) :
    detail x hx σ (fun i => C i + D i) j =
      detail x hx σ C j + detail x hx σ D j := by
  unfold detail
  split_ifs
  · rw [mean_add]
    module
  · simp

lemma profile_add (C D : AncL x → M) (j : ℕ) (i : AncL x) :
    profile x hx σ (fun i => C i + D i) j i =
      profile x hx σ C j i + profile x hx σ D j i := by
  unfold profile
  split_ifs <;> simp only [smul_add, mean_add, detail_add]

lemma tailSum_const (A : M) (j : ℕ) :
    tailSum x hx σ (fun _ => A) j = ((tl x hx σ j ^ 2 : ℝ) : ℂ) • A := by
  have hs : (∑ i : AncL x, if j ≤ (i : ℕ) then am x hx σ i ^ 2 else 0) =
      tl x hx σ j ^ 2 := (Real.sq_sqrt (tl_sum_nonneg x hx σ j)).symm
  unfold tailSum
  calc
    _ = (∑ i : AncL x, ((if j ≤ (i : ℕ) then am x hx σ i ^ 2 else 0 : ℝ) : ℂ)) • A := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = ((tl x hx σ j ^ 2 : ℝ) : ℂ) • A := by
      rw [← Complex.ofReal_sum, hs]

lemma mean_const (A : M) (j : ℕ) (hj : tl x hx σ j ≠ 0) :
    mean x hx σ (fun _ => A) j = A := by
  rw [mean, tailSum_const, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast pow_ne_zero 2 hj

lemma detail_const (A : M) (j : ℕ) :
    detail x hx σ (fun _ => A) j = 0 := by
  unfold detail
  split_ifs with hj
  · by_cases ht : tl x hx σ j = 0
    · simp [ht]
    · rw [mean_const x hx σ A j ht, sub_self, smul_zero]
  · rfl

variable {M' : Type*} [AddCommGroup M'] [Module ℂ M']

lemma map_tailSum (f : M →ₗ[ℂ] M') (C : AncL x → M) (j : ℕ) :
    f (tailSum x hx σ C j) = tailSum x hx σ (fun i => f (C i)) j := by
  unfold tailSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma map_mean (f : M →ₗ[ℂ] M') (C : AncL x → M) (j : ℕ) :
    f (mean x hx σ C j) = mean x hx σ (fun i => f (C i)) j := by
  simp only [mean, map_smul, map_tailSum]

lemma map_detail (f : M →ₗ[ℂ] M') (C : AncL x → M) (j : ℕ) :
    f (detail x hx σ C j) = detail x hx σ (fun i => f (C i)) j := by
  unfold detail
  split_ifs <;> simp only [map_smul, map_sub, map_mean, map_zero]

lemma map_profile (f : M →ₗ[ℂ] M') (C : AncL x → M) (j : ℕ) (i : AncL x) :
    f (profile x hx σ C j i) = profile x hx σ (fun i => f (C i)) j i := by
  unfold profile
  split_ifs <;> simp only [map_smul, map_mean, map_detail]

/-- The two-coordinate weighted rotation calculation, before specializing to tails. -/
lemma weighted_rotation (a b t : ℂ) (ht : t ≠ 0) (hsq : t ^ 2 = a ^ 2 + b ^ 2)
    (u v : M) :
    (a / t) • (t • ((t ^ 2)⁻¹ • (a ^ 2 • u + b ^ 2 • v))) -
        (b / t) • ((a * b / t) • (v-u)) = a • u ∧
    (b / t) • (t • ((t ^ 2)⁻¹ • (a ^ 2 • u + b ^ 2 • v))) +
        (a / t) • ((a * b / t) • (v-u)) = b • v := by
  have h00 : (a / t) * t * (t ^ 2)⁻¹ * a ^ 2 + (b / t) * (a*b/t) = a := by
    field_simp [ht]
    rw [hsq]
  have h01 : (a / t) * t * (t ^ 2)⁻¹ * b ^ 2 - (b / t) * (a*b/t) = 0 := by
    field_simp [ht]
    ring
  have h10 : (b / t) * t * (t ^ 2)⁻¹ * a ^ 2 - (a / t) * (a*b/t) = 0 := by
    field_simp [ht]
    ring
  have h11 : (b / t) * t * (t ^ 2)⁻¹ * b ^ 2 + (a / t) * (a*b/t) = b := by
    field_simp [ht]
    rw [hsq]
    ring
  constructor
  · calc
      _ = ((a/t)*t*(t^2)⁻¹*a^2 + (b/t)*(a*b/t)) • u +
          ((a/t)*t*(t^2)⁻¹*b^2 - (b/t)*(a*b/t)) • v := by module
      _ = a • u := by rw [h00, h01]; simp
  · calc
      _ = ((b/t)*t*(t^2)⁻¹*a^2 - (a/t)*(a*b/t)) • u +
          ((b/t)*t*(t^2)⁻¹*b^2 + (a/t)*(a*b/t)) • v := by module
      _ = b • v := by rw [h10, h11]; simp

/-- Both changed entries of the actual Givens rotation, including zero tails. -/
lemma coefficient_rotate (C : AncL x → M) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    (Real.cos (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j, by omega⟩ -
      (Real.sin (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j + 1,hj⟩ =
          (am x hx σ ⟨j, by omega⟩ : ℂ) • C ⟨j, by omega⟩ ∧
    (Real.sin (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j, by omega⟩ +
      (Real.cos (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j + 1,hj⟩ =
          (tl x hx σ (j + 1) : ℂ) • mean x hx σ C (j + 1) := by
  rw [profile_at x hx σ C j (by omega), profile_next x hx σ C j hj,
    detail_succ x hx σ C j hj]
  by_cases ht : tl x hx σ j = 0
  · have ha := am_eq_zero_of_tail_eq_zero x hx σ j ht ⟨j, by omega⟩ (le_refl j)
    have hb : tl x hx σ (j + 1) = 0 := by
      have hs := tl_sq_succ x hx σ j (by omega)
      rw [ht, ha] at hs
      nlinarith [sq_nonneg (tl x hx σ (j + 1))]
    simp [ht, ha, hb]
  · have hc : Real.cos (ang x hx σ j (by omega)) =
        am x hx σ ⟨j, by omega⟩ / tl x hx σ j := by
      apply (eq_div_iff ht).mpr
      exact cos_ang_mul x hx σ j (by omega)
    have hs : Real.sin (ang x hx σ j (by omega)) =
        tl x hx σ (j + 1) / tl x hx σ j := by
      apply (eq_div_iff ht).mpr
      exact sin_ang_mul x hx σ j (by omega)
    rw [hc, hs, mean_split x hx σ C j (by omega)]
    push_cast
    apply weighted_rotation
    · exact_mod_cast ht
    · exact_mod_cast tl_sq_succ x hx σ j (by omega)

lemma coefficient_rotate_left (C : AncL x → M) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    (Real.cos (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j, by omega⟩ -
      (Real.sin (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j + 1,hj⟩ =
          (am x hx σ ⟨j, by omega⟩ : ℂ) • C ⟨j, by omega⟩ :=
  (coefficient_rotate x hx σ C j hj).1

lemma coefficient_rotate_right (C : AncL x → M) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    (Real.sin (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j, by omega⟩ +
      (Real.cos (ang x hx σ j (by omega)) : ℂ) •
        profile x hx σ C j ⟨j + 1,hj⟩ =
          (tl x hx σ (j + 1) : ℂ) • mean x hx σ C (j + 1) :=
  (coefficient_rotate x hx σ C j hj).2

section Gram

open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma inner_real_smul (c : ℝ) (u v : E) :
    (⟪(c : ℂ) • u, (c : ℂ) • v⟫ : ℂ) = ((c ^ 2 : ℝ) : ℂ) * ⟪u,v⟫ := by
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- Polarized two-term variance identity for a real orthogonal rotation. -/
lemma real_rotation_inner (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (u v u' v' : E) :
    (⟪(c : ℂ) • u - (s : ℂ) • v, (c : ℂ) • u' - (s : ℂ) • v'⟫ : ℂ) +
      ⟪(s : ℂ) • u + (c : ℂ) • v, (s : ℂ) • u' + (c : ℂ) • v'⟫ =
        ⟪u,u'⟫ + ⟪v,v'⟫ := by
  have hcast : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hcs
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  calc
    _ = ((c : ℂ)^2 + (s : ℂ)^2) * ((⟪u,u'⟫ : ℂ) + ⟪v,v'⟫) := by ring
    _ = _ := by rw [hcast, one_mul]

lemma local_weighted_variance (C D : AncL x → E) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    ((tl x hx σ j ^ 2 : ℝ) : ℂ) * ⟪mean x hx σ C j, mean x hx σ D j⟫ +
      ⟪detail x hx σ C (j + 1), detail x hx σ D (j + 1)⟫ =
        ((am x hx σ ⟨j,by omega⟩ ^ 2 : ℝ) : ℂ) * ⟪C ⟨j,by omega⟩,D ⟨j,by omega⟩⟫ +
          ((tl x hx σ (j + 1) ^ 2 : ℝ) : ℂ) *
            ⟪mean x hx σ C (j + 1), mean x hx σ D (j + 1)⟫ := by
  have h := real_rotation_inner
    (Real.cos (ang x hx σ j (by omega))) (Real.sin (ang x hx σ j (by omega)))
    (by nlinarith [Real.sin_sq_add_cos_sq (ang x hx σ j (by omega))])
    (profile x hx σ C j ⟨j,by omega⟩) (profile x hx σ C j ⟨j + 1,hj⟩)
    (profile x hx σ D j ⟨j,by omega⟩) (profile x hx σ D j ⟨j + 1,hj⟩)
  rw [coefficient_rotate_left x hx σ C j hj, coefficient_rotate_left x hx σ D j hj,
    coefficient_rotate_right x hx σ C j hj, coefficient_rotate_right x hx σ D j hj,
    profile_at, profile_at, profile_next, profile_next,
    inner_real_smul, inner_real_smul, inner_real_smul] at h
  exact h.symm

private lemma sum_above_succ (f : AncL x → ℂ) (j : ℕ) (hj : j + 1 < HubbardLCU.NT x) :
    (∑ i : AncL x, if j < (i : ℕ) then f i else 0) =
      f ⟨j + 1,hj⟩ + ∑ i : AncL x, if j + 1 < (i : ℕ) then f i else 0 := by
  have hsplit : ∀ i : AncL x,
      (if j < (i : ℕ) then f i else 0) =
        (if i = ⟨j + 1,hj⟩ then f ⟨j + 1,hj⟩ else 0) +
          (if j + 1 < (i : ℕ) then f i else 0) := by
    intro i
    by_cases hi : i = ⟨j + 1,hj⟩
    · subst hi
      simp
    · have hne : (i : ℕ) ≠ j + 1 := fun h => hi (Fin.ext h)
      by_cases hji : j < (i : ℕ)
      · rw [if_pos hji, if_neg hi, if_pos (by omega), zero_add]
      · rw [if_neg hji, if_neg hi, if_neg (by omega), zero_add]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ (⟨j + 1,hj⟩ : AncL x), if_pos (mem_univ _)]

/-- Finite weighted-variance decomposition of a tail; it depends only on sums. -/
lemma tail_variance (C D : AncL x → E) (j : ℕ) (hj : j < HubbardLCU.NT x) :
    tailSum x hx σ (fun i => (⟪C i,D i⟫ : ℂ)) j =
      ((tl x hx σ j ^ 2 : ℝ) : ℂ) * ⟪mean x hx σ C j,mean x hx σ D j⟫ +
        ∑ i : AncL x, if j < (i : ℕ) then
          (⟪detail x hx σ C i,detail x hx σ D i⟫ : ℂ) else 0 := by
  have hlast : HubbardLCU.NT x - 1 < HubbardLCU.NT x := by have := NT_pos x hx; omega
  induction (show j ≤ HubbardLCU.NT x - 1 by omega) using Nat.decreasingInduction with
  | self =>
      rw [tailSum_last x hx σ _ hlast]
      have hc := profile_full x hx σ C (⟨HubbardLCU.NT x - 1,hlast⟩ : AncL x)
      have hd := profile_full x hx σ D (⟨HubbardLCU.NT x - 1,hlast⟩ : AncL x)
      rw [profile_at] at hc hd
      have hv := congrArg₂ (fun u v : E => (⟪u,v⟫ : ℂ)) hc hd
      rw [inner_real_smul, inner_real_smul] at hv
      have hzero : (∑ i : AncL x, if HubbardLCU.NT x - 1 < (i : ℕ) then
          (⟪detail x hx σ C i,detail x hx σ D i⟫ : ℂ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact if_neg (by have := i.isLt; omega)
      rw [hzero, add_zero, hv, smul_eq_mul]
  | of_succ k hk ih =>
      have hk' : k + 1 < HubbardLCU.NT x := by omega
      rw [tailSum_succ x hx σ _ k (by omega), ih hk',
        sum_above_succ x (fun i => (⟪detail x hx σ C i,detail x hx σ D i⟫ : ℂ)) k hk',
        smul_eq_mul]
      have hv := local_weighted_variance x hx σ C D k hk'
      change _ = _
      linear_combination -hv

/-- Every profile has the same Gram form as the full weighted coefficient array. -/
lemma profile_inner_sum (C D : AncL x → E) (j : ℕ) :
    (∑ i : AncL x, (⟪profile x hx σ C j i,profile x hx σ D j i⟫ : ℂ)) =
      ∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ) * ⟪C i,D i⟫ := by
  by_cases hj : j < HubbardLCU.NT x
  · have hsplit : ∀ i : AncL x,
        (⟪profile x hx σ C j i,profile x hx σ D j i⟫ : ℂ) =
          (if (i : ℕ) < j then ((am x hx σ i ^ 2 : ℝ) : ℂ) * ⟪C i,D i⟫ else 0) +
          (if i = ⟨j,hj⟩ then ((tl x hx σ j ^ 2 : ℝ) : ℂ) *
            ⟪mean x hx σ C j,mean x hx σ D j⟫ else 0) +
          (if j < (i : ℕ) then (⟪detail x hx σ C i,detail x hx σ D i⟫ : ℂ) else 0) := by
      intro i
      by_cases hi : (i : ℕ) < j
      · have hne : i ≠ ⟨j,hj⟩ := fun h => by
          have hval := congrArg Fin.val h
          change (i : ℕ) = j at hval
          omega
        simp only [profile, hi, hne, show ¬j < (i : ℕ) by omega,
          if_true, if_false, add_zero, inner_real_smul]
      · by_cases heq : i = ⟨j,hj⟩
        · subst heq
          simp only [profile, lt_self_iff_false, if_false,
            if_true, zero_add, add_zero, inner_real_smul]
        · have hne : (i : ℕ) ≠ j := fun h => heq (Fin.ext h)
          simp [profile, hi, heq, hne, show j < (i : ℕ) by omega]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq' univ (⟨j,hj⟩ : AncL x),
      if_pos (mem_univ _), add_assoc,
      ← tail_variance x hx σ C D j hj]
    unfold tailSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℕ) < j
    · simp [hi, show ¬j ≤ (i : ℕ) by omega]
    · simp [hi, show j ≤ (i : ℕ) by omega, smul_eq_mul]
  · apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < j := by have := i.isLt; omega
    simp only [profile, hi, if_true, inner_real_smul]

end Gram

end Qhl.HubbardLCUTail
