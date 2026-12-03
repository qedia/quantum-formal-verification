import Qhl.Examples.HubbardLCUCoherentMaps

/-! Endpoint and effect identities for the explicit coherent LCU arrays. -/
namespace Qhl.HubbardLCUCoherent
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Qhl.HubbardLCUTail Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (x : ℕ) (hx : 0 < x)

theorem vacuum_isometry : LinearMap.adjoint (vacuumMap x) ∘ₗ vacuumMap x = 1 := by
  refine LinearMap.ext fun v => ?_
  simp only [vacuumMap, LinearMap.comp_apply, adjoint_ancEmbed_comp,
    if_pos rfl, if_true, Module.End.one_apply]

theorem xLift_preparation_zero (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    xLift x hx ∘ₗ preparationMap x hx σ A B 0 = coherentMap x hx σ A B := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply]
  have hp : preparationMap x hx σ A B 0 v = arrayState x
      (fun i => profile x hx σ (coefficient x hx σ A B) 0 i v) := by
    simp only [preparationMap, LinearMap.sum_apply, LinearMap.comp_apply, arrayState]
  rw [hp]
  change xLift x hx (arrayState x
    (fun i => profile x hx σ (coefficient x hx σ A B) 0 i v)) = _
  rw [x_arrayState, walkerState]
  simp only [coherentMap, vacuumMap, failureMap, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sum_apply]
  congr 1
  · rw [profile_zero, if_pos (show (a0 x hx : ℕ) = 0 from rfl),
      mean_coefficient_zero]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi0 : (i : ℕ) ≠ 0 := fun h =>
      (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [profile_zero, if_neg hi0, detail_coefficient, LinearMap.comp_apply]

theorem xLift_coherent (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    xLift x hx ∘ₗ coherentMap x hx σ A B = preparationMap x hx σ A B 0 := by
  rw [← xLift_preparation_zero, ← LinearMap.comp_assoc, xLift_comp_self,
    Module.End.one_eq_id, LinearMap.id_comp]

theorem preparation_full (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    preparationMap x hx σ A B (HubbardLCU.NT x-1) =
      ∑ i : AncL x, ((am x hx σ i : ℝ) : ℂ) •
        (ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ coefficient x hx σ A B i) := by
  simp only [preparationMap, profile_full, LinearMap.comp_smul]

theorem selection_zero (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    selectionMap x hx σ A B 0 = preparationMap x hx σ A B (HubbardLCU.NT x-1) := by
  rw [preparation_full]
  simp only [selectionMap, selW, Nat.not_lt_zero, if_false,
    Module.End.one_eq_id, LinearMap.id_comp]

theorem selection_full (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    selectionMap x hx σ A B (HubbardLCU.NT x) =
      preparationMap x hx σ
        (LCUCoherent.first (normalizedHamiltonian x hx σ) A B)
        (LCUCoherent.second (normalizedHamiltonian x hx σ) A B)
        (HubbardLCU.NT x-1) := by
  rw [preparation_full]
  apply Finset.sum_congr rfl
  intro i _
  change ((am x hx σ i : ℝ) : ℂ) •
      (ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ selW x σ (HubbardLCU.NT x) i ∘ₗ
        coefficient x hx σ A B i) = _
  rw [selW, if_pos i.isLt]
  change ((am x hx σ i : ℝ) : ℂ) •
      (ancEmbed (L₁ := SysL x) (oneHot x i) ∘ₗ signedTerm x σ i ∘ₗ
        coefficient x hx σ A B i) = _
  rw [select_coefficient]

theorem selection_sign_step (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) :
    regLift (Reg.single (aC x l))
        ((singleGate (QubitCells (WL x)) (aC x l) (sgnGate (cf x σ l)) :
          UnitaryOp (TSpace (QubitCells (WL x)) (Reg.single (aC x l)).toFun)) :
          TSpace (QubitCells (WL x)) (Reg.single (aC x l)).toFun →ₗ[ℂ] _) ∘ₗ
        selectionMap x hx σ A B l = selectionMiddleMap x hx σ A B l 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, selectionMap_apply, selectionMiddleMap_apply]
  exact HubbardLCUArray.sign_step x hx σ l _

theorem selection_letter_step (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) (s : ℕ) (hs : s < 2^x) :
    regLift (ctrlReg x l ⟨s,hs⟩)
        ((pairGate (D := QubitCells (WL x)) (aC x l) (sC x ⟨s,hs⟩) Sum.inr_ne_inl
          (control (str x l ⟨s,hs⟩).gate)) :
          TSpace (QubitCells (WL x)) (ctrlReg x l ⟨s,hs⟩).toFun →ₗ[ℂ] _) ∘ₗ
        selectionMiddleMap x hx σ A B l s = selectionMiddleMap x hx σ A B l (s+1) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, selectionMiddleMap_apply, selectionMiddleMap_apply]
  exact HubbardLCUArray.letter_step x hx σ l s hs _

theorem selectionMiddle_full (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) :
    selectionMiddleMap x hx σ A B l (2^x) = selectionMap x hx σ A B (l+1) := by
  refine LinearMap.ext fun v => ?_
  rw [selectionMap_apply, selectionMiddleMap_apply]
  exact HubbardLCUArray.selectMiddle_top x hx σ l _

theorem preparation_inverse_step (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (j : Fin (HubbardLCU.NT x - 1)) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens (-(ang x hx σ j (jA_lt x j))))) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _) ∘ₗ
        preparationMap x hx σ A B (j+1) = preparationMap x hx σ A B j := by
  let G := regLift (prepReg x j)
    ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
      (jA_ne_jB x j) (givens (-(ang x hx σ j (jA_lt x j))))) :
      TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _)
  have h := congrArg (fun T : System x →ₗ[ℂ] World x => G ∘ₗ T)
    (preparation_step x hx σ A B j)
  have hinv : G ∘ₗ regLift (prepReg x j)
      ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
        (jA_ne_jB x j) (givens (ang x hx σ j (jA_lt x j)))) :
        TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _) = 1 := by
    dsimp only [G]
    rw [regLift_comp, pairGate_coe_comp, givens_neg_mul,
      pairGate_coe_one, regLift_one]
  rw [← LinearMap.comp_assoc, hinv, Module.End.one_eq_id, LinearMap.id_comp] at h
  exact h.symm

theorem preparation_inner (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (j : ℕ) (u v : System x) :
    (⟪preparationMap x hx σ A B j u, preparationMap x hx σ A B j v⟫ : ℂ) =
      ⟪A u,A v⟫ + ⟪B u,B v⟫ -
        ⟪normalizedHamiltonian x hx σ (B u),normalizedHamiltonian x hx σ (B v)⟫ := by
  rw [preparationMap_apply, preparationMap_apply]
  have he := inner_sum_emb x (fun _ => 1) (fun _ => 1)
    (profile x hx σ (fun i => coefficient x hx σ A B i u) j)
    (profile x hx σ (fun i => coefficient x hx σ A B i v) j)
  simp only [one_smul, map_one, one_mul] at he
  rw [arrayState, arrayState, he, profile_inner_sum]
  simpa only [coefficient, LinearMap.add_apply, LinearMap.comp_apply,
    normalizedHamiltonian] using
    LCUCoherent.weighted_coefficient_inner (fun i => am x hx σ i ^ 2)
      (sum_am_sq x hx σ) (signedTerm x σ) (isUnitary_signedTerm x σ)
      (A u) (A v) (B u) (B v)

theorem preparation_gram (σ : ST) (A B : System x →ₗ[ℂ] System x) (j : ℕ) :
    LinearMap.adjoint (preparationMap x hx σ A B j) ∘ₗ preparationMap x hx σ A B j =
      LinearMap.adjoint A ∘ₗ A + LinearMap.adjoint B ∘ₗ
        (1-normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ) ∘ₗ B := by
  refine LinearMap.ext fun v => ?_
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, preparation_inner]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_sub, inner_add_right, inner_sub_right,
    LinearMap.adjoint_inner_right]
  have hh : (⟪B u, normalizedHamiltonian x hx σ (normalizedHamiltonian x hx σ (B v))⟫ : ℂ) =
      ⟪normalizedHamiltonian x hx σ (B u),normalizedHamiltonian x hx σ (B v)⟫ := by
    rw [← LinearMap.adjoint_inner_left, adjoint_normalizedHamiltonian]
  rw [hh]
  ring

theorem coherent_gram (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    LinearMap.adjoint (coherentMap x hx σ A B) ∘ₗ coherentMap x hx σ A B =
      LinearMap.adjoint A ∘ₗ A + LinearMap.adjoint B ∘ₗ
        (1-normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ) ∘ₗ B := by
  rw [← preparation_gram x hx σ A B 0]
  refine LinearMap.ext fun v => ?_
  apply ext_inner_left ℂ
  intro u
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [← xLift_preparation_zero]
  simp only [LinearMap.comp_apply]
  exact (isUnitary_xLift x hx).isIsometryOp _ _

theorem vacuum_adjoint_failure (σ : ST) :
    LinearMap.adjoint (vacuumMap x) ∘ₗ failureMap x hx σ = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [failureMap, vacuumMap, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [adjoint_ancEmbed_comp, if_neg (anc0_ne_failurePattern x hx i)]

theorem failure_gram (σ : ST) :
    LinearMap.adjoint (failureMap x hx σ) ∘ₗ failureMap x hx σ =
      1-normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ := by
  simpa only [coherentMap, LinearMap.comp_zero, zero_add, Module.End.one_eq_id,
    LinearMap.comp_id, map_zero, LinearMap.zero_comp, LinearMap.adjoint_id,
    LinearMap.id_comp] using
      coherent_gram x hx σ 0 1

/-- The normalized Hamiltonian is a contraction, by the closed failure-array Gram identity. -/
theorem normalizedHamiltonian_contractive (σ : ST) :
    LinearMap.adjoint (normalizedHamiltonian x hx σ) ∘ₗ
      normalizedHamiltonian x hx σ ≤ 1 := by
  rw [adjoint_normalizedHamiltonian, ← sub_nonneg, ← failure_gram]
  exact (LinearMap.nonneg_iff_isPositive _).mpr
    (LinearMap.isPositive_adjoint_comp_self (failureMap x hx σ))

theorem isUnitary_selW (σ : ST) (l : ℕ) (i : AncL x) : IsUnitary (selW x σ l i) := by
  unfold selW
  split_ifs
  · exact isUnitary_signedTerm x σ i
  · exact isUnitary_one

theorem isUnitary_selMidW (σ : ST) (l : AncL x) (s : ℕ) (i : AncL x) :
    IsUnitary (selMidW x σ l s i) := by
  unfold selMidW
  split_ifs
  · exact isUnitary_signedTerm x σ i
  · apply isUnitary_of_adjoint_comp_self
    apply IsIsometryOp.adjoint_comp_self
    intro u v
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, sg_sq, Complex.ofReal_one, one_mul]
    exact (isUnitary_stringTake (str x l) s).isIsometryOp u v
  · exact isUnitary_one

theorem weighted_array_inner (σ : ST) (C W : AncL x → System x →ₗ[ℂ] System x)
    (hW : ∀ i, IsUnitary (W i)) (u v : System x) :
    (⟪∑ i : AncL x, (am x hx σ i : ℂ) •
          ancEmbed (L₁ := SysL x) (oneHot x i) (W i (C i u)),
      ∑ i : AncL x, (am x hx σ i : ℂ) •
          ancEmbed (L₁ := SysL x) (oneHot x i) (W i (C i v))⟫ : ℂ) =
      ∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ) * ⟪C i u,C i v⟫ := by
  rw [inner_sum_emb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_ofReal, (hW i).isIsometryOp, Complex.ofReal_pow, pow_two]

theorem selection_inner_eq_preparation (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : ℕ) (u v : System x) :
    (⟪selectionMap x hx σ A B l u,selectionMap x hx σ A B l v⟫ : ℂ) =
      ⟪preparationMap x hx σ A B 0 u,preparationMap x hx σ A B 0 v⟫ := by
  simp only [selectionMap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [weighted_array_inner x hx σ (coefficient x hx σ A B) (selW x σ l)
    (isUnitary_selW x σ l)]
  rw [preparationMap_apply, preparationMap_apply]
  have he := inner_sum_emb x (fun _ => 1) (fun _ => 1)
    (profile x hx σ (fun i => coefficient x hx σ A B i u) 0)
    (profile x hx σ (fun i => coefficient x hx σ A B i v) 0)
  simp only [one_smul, map_one, one_mul] at he
  rw [arrayState, arrayState, he, profile_inner_sum]

theorem selectionMiddle_inner_eq_preparation (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) (s : ℕ) (u v : System x) :
    (⟪selectionMiddleMap x hx σ A B l s u,selectionMiddleMap x hx σ A B l s v⟫ : ℂ) =
      ⟪preparationMap x hx σ A B 0 u,preparationMap x hx σ A B 0 v⟫ := by
  simp only [selectionMiddleMap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [weighted_array_inner x hx σ (coefficient x hx σ A B) (selMidW x σ l s)
    (isUnitary_selMidW x σ l s)]
  rw [preparationMap_apply, preparationMap_apply]
  have he := inner_sum_emb x (fun _ => 1) (fun _ => 1)
    (profile x hx σ (fun i => coefficient x hx σ A B i u) 0)
    (profile x hx σ (fun i => coefficient x hx σ A B i v) 0)
  simp only [one_smul, map_one, one_mul] at he
  rw [arrayState, arrayState, he, profile_inner_sum]

theorem selection_gram (σ : ST) (A B : System x →ₗ[ℂ] System x) (l : ℕ) :
    LinearMap.adjoint (selectionMap x hx σ A B l) ∘ₗ selectionMap x hx σ A B l =
      LinearMap.adjoint A ∘ₗ A + LinearMap.adjoint B ∘ₗ
        (1-normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ) ∘ₗ B := by
  rw [← preparation_gram x hx σ A B 0]
  refine LinearMap.ext fun v => ?_
  apply ext_inner_left ℂ
  intro u
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact selection_inner_eq_preparation x hx σ A B l u v

theorem selectionMiddle_gram (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (l : AncL x) (s : ℕ) :
    LinearMap.adjoint (selectionMiddleMap x hx σ A B l s) ∘ₗ
        selectionMiddleMap x hx σ A B l s =
      LinearMap.adjoint A ∘ₗ A + LinearMap.adjoint B ∘ₗ
        (1-normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ) ∘ₗ B := by
  rw [← preparation_gram x hx σ A B 0]
  refine LinearMap.ext fun v => ?_
  apply ext_inner_left ℂ
  intro u
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact selectionMiddle_inner_eq_preparation x hx σ A B l s u v

end Qhl.HubbardLCUCoherent
