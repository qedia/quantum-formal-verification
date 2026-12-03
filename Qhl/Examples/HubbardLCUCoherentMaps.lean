import Qhl.Examples.HubbardLCUCoherentData
import Qhl.Examples.HubbardLCUTail
import Qhl.HSpace.LCUWeightedVariance
import Qhl.HSpace.RectangularEffect

/-! Explicit weighted-tail maps and their local physical-gate identities. -/
namespace Qhl.HubbardLCUCoherent
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Qhl.HubbardLCUTail Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (x : ℕ) (hx : 0 < x)

/-- The pattern of a walker branch: the one-hot flag with cell `a₀` set. -/
def failurePattern (i : AncL x) : AncL x → Bool :=
  Function.update (oneHot x i) (a0 x hx) true

theorem upd_anc0_false :
    Function.update (anc0 x) (a0 x hx) false = anc0 x :=
  Function.update_eq_self _ _

theorem upd_oneHot_a0_false :
    Function.update (oneHot x (a0 x hx)) (a0 x hx) false = anc0 x := by
  funext a
  rcases eq_or_ne a (a0 x hx) with rfl | h
  · rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne h, oneHot_ne x h]
    rfl

/-- **The walker representation**: vacuum component plus branches whose
patterns all have cell `a₀` set. -/
noncomputable def walkerState (u : AncL x → HS (QubitCells (SysL x)) (univ : Finset (SysL x))) :
    HS (QubitCells (WL x)) (univ : Finset (WL x)) :=
  ancEmbed (L₁ := SysL x) (anc0 x) (u (a0 x hx))
    + ∑ i ∈ (univ : Finset (AncL x)).erase (a0 x hx),
        ancEmbed (L₁ := SysL x) (failurePattern x hx i) (u i)

/-- `X(a₀)` carries the one-hot sector to the walker representation: the
`a₀`-flag branch becomes the vacuum, every other branch keeps its flag and
sets cell `a₀`. -/
theorem x_arrayState (u : AncL x → HS (QubitCells (SysL x)) (univ : Finset (SysL x))) :
    xLift x hx (arrayState x u) = walkerState x hx u := by
  rw [arrayState, map_sum,
    ← Finset.add_sum_erase _ (fun i => xLift x hx
      (ancEmbed (L₁ := SysL x) (oneHot x i) (u i))) (mem_univ (a0 x hx)),
    walkerState]
  congr 1
  · have hU : (X : 𝕢 →ₗ[ℂ] 𝕢) (EuclideanSpace.single (oneHot x (a0 x hx) (a0 x hx)) 1)
        = (1 : ℂ) • EuclideanSpace.single false 1 := by
      rw [oneHot_self, one_smul]
      exact X_q1
    have h := gateAt_inr_ancEmbed (L₁ := SysL x) (a0 x hx) X (oneHot x (a0 x hx)) hU
      (u (a0 x hx))
    rw [one_smul, upd_oneHot_a0_false] at h
    exact h
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a0 x hx := (Finset.mem_erase.mp hi).1
    have hU : (X : 𝕢 →ₗ[ℂ] 𝕢) (EuclideanSpace.single (oneHot x i (a0 x hx)) 1)
        = (1 : ℂ) • EuclideanSpace.single true 1 := by
      rw [oneHot_ne x (Ne.symm hne), one_smul]
      exact X_q0
    have h := gateAt_inr_ancEmbed (L₁ := SysL x) (a0 x hx) X (oneHot x i) hU (u i)
    rw [one_smul] at h
    exact h

theorem failurePattern_a0 (i : AncL x) : failurePattern x hx i (a0 x hx) = true :=
  Function.update_self _ _ _

theorem anc0_ne_failurePattern (i : AncL x) : anc0 x ≠ failurePattern x hx i := by
  intro hc
  have h := congrFun hc (a0 x hx)
  rw [failurePattern_a0] at h
  exact Bool.false_ne_true h


/-- The independent vacuum embedding. -/
noncomputable def vacuumMap : System x →ₗ[ℂ] World x :=
  ancEmbed (L₁ := SysL x) (anc0 x)

/-- The weighted-tail complementary map on the actual ancilla array. -/
noncomputable def failureMap (σ : ST) : System x →ₗ[ℂ] World x :=
  ∑ i ∈ (univ : Finset (AncL x)).erase (a0 x hx),
    ancEmbed (L₁ := SysL x) (failurePattern x hx i) ∘ₗ
      detail x hx σ (signedTerm x σ) i

noncomputable def coherentMap (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    System x →ₗ[ℂ] World x :=
  vacuumMap x ∘ₗ A + failureMap x hx σ ∘ₗ B

/-- Every preparation cut is the explicit coefficient array of weighted tails. -/
noncomputable def preparationMap (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (j : ℕ) : System x →ₗ[ℂ] World x :=
  ∑ i : AncL x, ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ
    profile x hx σ (coefficient x hx σ A B) j i

noncomputable def selectionMap (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : ℕ) : System x →ₗ[ℂ] World x :=
  ∑ i : AncL x, ((am x hx σ i : ℝ) : ℂ) •
    (ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ selW x σ l i ∘ₗ
      coefficient x hx σ A B i)

noncomputable def selectionMiddleMap (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) (s : ℕ) : System x →ₗ[ℂ] World x :=
  ∑ i : AncL x, ((am x hx σ i : ℝ) : ℂ) •
    (ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ selMidW x σ l s i ∘ₗ
      coefficient x hx σ A B i)

private def evaluate (v : System x) :
    (System x →ₗ[ℂ] System x) →ₗ[ℂ] System x where
  toFun T := T v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem preparationMap_apply (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (j : ℕ) (v : System x) :
    preparationMap x hx σ A B j v =
      arrayState x (profile x hx σ (fun i => coefficient x hx σ A B i v) j) := by
  simp only [preparationMap, LinearMap.sum_apply, LinearMap.comp_apply, arrayState]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact map_profile x hx σ (evaluate x v) (coefficient x hx σ A B) j i

theorem selectionMap_apply (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : ℕ) (v : System x) :
    selectionMap x hx σ A B l v =
      selectState x hx (fun i => coefficient x hx σ A B i v) σ l := by
  simp only [selectionMap, selectState, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem selectionMiddleMap_apply (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) (s : ℕ) (v : System x) :
    selectionMiddleMap x hx σ A B l s v =
      selectMiddle x hx (fun i => coefficient x hx σ A B i v) σ l s := by
  simp only [selectionMiddleMap, selectMiddle, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem coefficient_as_shift (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (i : AncL x) :
    coefficient x hx σ A B i =
      (A - normalizedHamiltonian x hx σ ∘ₗ B) + signedTerm x σ i ∘ₗ B := by
  simp only [coefficient, LinearMap.sub_comp]
  abel

theorem mean_coefficient_zero (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    mean x hx σ (coefficient x hx σ A B) 0 = A := by
  have hw : (∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast sum_am_sq x hx σ
  have hright : (∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ) •
      (signedTerm x σ i ∘ₗ B)) = normalizedHamiltonian x hx σ ∘ₗ B := by
    refine LinearMap.ext fun v => ?_
    simp only [normalizedHamiltonian, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
  rw [mean_zero]
  simp_rw [coefficient_as_shift, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul, hright]
  abel

theorem detail_coefficient (σ : ST) (A B : System x →ₗ[ℂ] System x) (j : ℕ) :
    detail x hx σ (coefficient x hx σ A B) j =
      detail x hx σ (signedTerm x σ) j ∘ₗ B := by
  let right : (System x →ₗ[ℂ] System x) →ₗ[ℂ] (System x →ₗ[ℂ] System x) :=
    { toFun := fun T => T ∘ₗ B
      map_add' := fun _ _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => LinearMap.smul_comp _ _ _ }
  have hcoeff : coefficient x hx σ A B = fun i =>
      (A-normalizedHamiltonian x hx σ ∘ₗ B) + signedTerm x σ i ∘ₗ B :=
    funext (coefficient_as_shift x hx σ A B)
  rw [hcoeff]
  rw [detail_add, detail_const, zero_add]
  exact (map_detail x hx σ right (signedTerm x σ) j).symm

/-- The weighted-tail map equals the displayed coefficient formula even when
the tail vanishes. No positivity of individual Hamiltonian weights is needed. -/
theorem tail_mean_coefficient (σ : ST) (A B : System x →ₗ[ℂ] System x) (j : ℕ) :
    (tl x hx σ j : ℂ) • mean x hx σ (coefficient x hx σ A B) j =
      (tl x hx σ j : ℂ) • (A +
        (mean x hx σ (signedTerm x σ) j - normalizedHamiltonian x hx σ) ∘ₗ B) := by
  by_cases ht : tl x hx σ j = 0
  · simp only [ht, Complex.ofReal_zero, zero_smul]
  · let right : (System x →ₗ[ℂ] System x) →ₗ[ℂ] (System x →ₗ[ℂ] System x) :=
      { toFun := fun T => T ∘ₗ B
        map_add' := fun _ _ => LinearMap.add_comp _ _ _
        map_smul' := fun _ _ => LinearMap.smul_comp _ _ _ }
    have hcoeff : coefficient x hx σ A B = fun i =>
        (A-normalizedHamiltonian x hx σ ∘ₗ B) + signedTerm x σ i ∘ₗ B :=
      funext (coefficient_as_shift x hx σ A B)
    rw [hcoeff, mean_add, mean_const x hx σ _ j ht]
    have hm := map_mean x hx σ right (signedTerm x σ) j
    change mean x hx σ (signedTerm x σ) j ∘ₗ B =
      mean x hx σ (fun i => signedTerm x σ i ∘ₗ B) j at hm
    rw [← hm]
    congr 1
    simp only [LinearMap.sub_comp]
    abel

theorem preparation_step (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (j : Fin (HubbardLCU.NT x - 1)) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens (ang x hx σ j (jA_lt x j)))) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _) ∘ₗ
        preparationMap x hx σ A B j = preparationMap x hx σ A B (j+1) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, preparationMap_apply, preparationMap_apply]
  apply prep_array_step x
  · intro i hiA hiB
    have hia : (i : ℕ) ≠ (j : ℕ) := fun h => hiA (Fin.ext h)
    have hib : (i : ℕ) ≠ (j : ℕ)+1 := fun h => hiB (Fin.ext h)
    by_cases hl : (i : ℕ) < (j : ℕ)
    · have hl' : (i : ℕ) < (j : ℕ)+1 := by omega
      simp only [profile, if_pos hl, if_pos hl']
    · have hl' : ¬ (i : ℕ) < (j : ℕ)+1 := by omega
      simp only [profile, if_neg hl, if_neg hl', if_neg hia, if_neg hib]
  · have ht : profile x hx σ (fun i => coefficient x hx σ A B i v)
        (j+1) (jA x j) = (am x hx σ (jA x j) : ℂ) •
          coefficient x hx σ A B (jA x j) v := by
      simp [profile, jA]
    rw [ht]
    exact coefficient_rotate_left x hx σ (fun i => coefficient x hx σ A B i v)
      j (jB_lt x j)
  · simpa only [jA, jB, profile_at] using
      coefficient_rotate_right x hx σ (fun i => coefficient x hx σ A B i v)
        j (jB_lt x j)

end Qhl.HubbardLCUCoherent
