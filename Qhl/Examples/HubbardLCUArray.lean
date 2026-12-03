import Qhl.Examples.HubbardLCUProgram

/-! Local physical-gate identities for branch-dependent LCU arrays. These
lemmas describe one Givens or controlled Pauli gate; they do not define a
program's accumulated or remaining unitary. -/
namespace Qhl.HubbardLCUArray
open Qhl Qhl.HubbardLCU Qhl.BravyiKitaev Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (x : ℕ) (hx : 0 < x)

abbrev System := HS (QubitCells (SysL x)) (univ : Finset (SysL x))
abbrev World := HS (QubitCells (WL x)) (univ : Finset (WL x))

noncomputable def arrayState (C : AncL x → System x) : World x :=
  ∑ i : AncL x, ancEmbed (L₁ := SysL x) (oneHot x i) (C i)

/-- The second affected one-hot branch of a physical Givens gate. -/
theorem prep_gate_next (θ : ℝ) (j : Fin (HubbardLCU.NT x - 1)) (w : System x) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens θ)) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _)
        (ancEmbed (L₁ := SysL x) (oneHot x (jB x j)) w)
      = -(Real.sin θ : ℂ) • ancEmbed (L₁ := SysL x) (oneHot x (jA x j)) w
        + (Real.cos θ : ℂ) • ancEmbed (L₁ := SysL x) (oneHot x (jB x j)) w := by
  have hbc : oneHot x (jB x j) (jA x j) = false :=
    oneHot_ne x (jA_ne_jB_fin x j)
  have hbd : oneHot x (jB x j) (jB x j) = true := oneHot_self x _
  have hpair_ne : ((true, false) : Bool × Bool) ≠ (false, true) := by decide
  have hG : (givens θ : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool))
      (vpair (qbit (oneHot x (jB x j) (jA x j))) (qbit (oneHot x (jB x j) (jB x j))))
      = ∑ q ∈ ({(true, false), (false, true)} : Finset (Bool × Bool)),
          (if q.1 then -(Real.sin θ : ℂ) else (Real.cos θ : ℂ)) •
            vpair (qbit (id q).1) (qbit (id q).2) := by
    rw [hbc, hbd, Finset.sum_pair hpair_ne]
    simp only [id_eq, if_true, if_false, Bool.false_eq_true]
    exact givens_vpair_01 θ
  have h := pairGate_anc_ancEmbed (L₁ := SysL x) (jA x j) (jB x j) (jA_ne_jB x j)
    (givens θ) (oneHot x (jB x j)) ({(true, false), (false, true)} : Finset (Bool × Bool))
    (fun q => if q.1 then -(Real.sin θ : ℂ) else (Real.cos θ : ℂ)) id hG w
  rw [Finset.sum_pair hpair_ne] at h
  simp only [id_eq, if_true, if_false, Bool.false_eq_true] at h
  have hshift : Function.update (Function.update (oneHot x (jB x j)) (jA x j) true)
      (jB x j) false = oneHot x (jA x j) := by
    funext a
    by_cases ha : a = jB x j
    · subst ha
      simp [oneHot, Ne.symm (jA_ne_jB_fin x j)]
    · by_cases hb : a = jA x j
      · subst hb
        simp [oneHot, jA_ne_jB_fin x j]
      · simp [Function.update_of_ne ha, Function.update_of_ne hb, oneHot, ha, hb]
  have hstay : Function.update (Function.update (oneHot x (jB x j)) (jA x j) false)
      (jB x j) true = oneHot x (jB x j) := by
    funext a
    by_cases ha : a = jB x j
    · subst ha
      simp [oneHot]
    · by_cases hb : a = jA x j
      · subst hb
        simp [oneHot, jA_ne_jB_fin x j]
      · simp [Function.update_of_ne ha, Function.update_of_ne hb, oneHot, ha]
  rw [hshift, hstay] at h
  exact h

/-- A Givens gate changes precisely two entries of a branch array. -/
theorem prep_array_step (θ : ℝ) (j : Fin (HubbardLCU.NT x - 1))
    (C D : AncL x → System x)
    (hoff : ∀ i, i ≠ jA x j → i ≠ jB x j → C i = D i)
    (hleft : (Real.cos θ : ℂ) • C (jA x j) -
      (Real.sin θ : ℂ) • C (jB x j) = D (jA x j))
    (hright : (Real.sin θ : ℂ) • C (jA x j) +
      (Real.cos θ : ℂ) • C (jB x j) = D (jB x j)) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens θ)) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _)
        (arrayState x C) = arrayState x D := by
  rw [arrayState, arrayState, map_sum]
  apply sum_eq_of_eq_off_pair x (jA x j) (jB x j) (jA_ne_jB_fin x j)
  · intro i hiA hiB
    rw [prep_gate_off x θ j i hiA hiB, hoff i hiA hiB]
  · rw [prep_gate_at x θ j, prep_gate_next x θ j, ← hleft, ← hright]
    simp only [map_sub, map_add, map_smul, neg_smul]
    abel

noncomputable def selectState (C : AncL x → System x) (σ : ST) (l : ℕ) : World x :=
  ∑ i : AncL x, ((am x hx σ i : ℝ) : ℂ) •
    ancEmbed (L₁ := SysL x) (oneHot x i) (selW x σ l i (C i))

noncomputable def selectMiddle (C : AncL x → System x) (σ : ST)
    (l : AncL x) (m : ℕ) : World x :=
  ∑ i : AncL x, ((am x hx σ i : ℝ) : ℂ) •
    ancEmbed (L₁ := SysL x) (oneHot x i) (selMidW x σ l m i (C i))

theorem sign_step (σ : ST) (l : AncL x)
    (C : AncL x → System x) :
    regLift (Reg.single (aC x l))
        ((singleGate (QubitCells (WL x)) (aC x l) (sgnGate (cf x σ l)) :
          UnitaryOp (TSpace (QubitCells (WL x)) (Reg.single (aC x l)).toFun)) :
          TSpace (QubitCells (WL x)) (Reg.single (aC x l)).toFun →ₗ[ℂ] _)
        (selectState x hx C σ (l : ℕ))
      = selectMiddle x hx C σ l 0 := by
  rw [selectState, selectMiddle, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  have hU : (sgnGate (cf x σ l) : 𝕢 →ₗ[ℂ] 𝕢)
      (EuclideanSpace.single (oneHot x i l) 1)
      = (if oneHot x i l then (if cf x σ l < 0 then (-1 : ℂ) else 1) else 1) •
          EuclideanSpace.single (oneHot x i l) 1 := sgnGate_single _ _
  have h := gateAt_inr_ancEmbed (L₁ := SysL x) l (sgnGate (cf x σ l)) (oneHot x i) hU
    (selW x σ (l : ℕ) i (C i))
  rw [Function.update_eq_self] at h
  refine h.trans ?_
  by_cases hil : i = l
  · subst hil
    have hW1 : selW x σ (i : ℕ) i (C i) = (C i) := by
      rw [selW, if_neg (lt_irrefl _), Module.End.one_apply]
    have hW2 : selMidW x σ i 0 i (C i) = ((sg x σ i : ℝ) : ℂ) • (C i) := by
      rw [selMidW, if_neg (lt_irrefl _), if_pos rfl, stringTake_zero,
        LinearMap.smul_apply, Module.End.one_apply]
    rw [hW1, hW2, map_smul, oneHot_self]
    congr 1
    rw [if_pos rfl, sg]
    split_ifs <;> norm_num
  · rw [oneHot_ne x (Ne.symm hil), if_neg Bool.false_ne_true, one_smul]
    refine congrArg _ ?_
    rw [selMidW, selW]
    by_cases h2 : (i : ℕ) < (l : ℕ)
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg hil]

theorem letter_step (σ : ST) (l : AncL x) (m : ℕ) (hm : m < 2 ^ x)
    (C : AncL x → System x) :
    regLift (ctrlReg x l ⟨m, hm⟩)
        ((pairGate (D := QubitCells (WL x)) (aC x l) (sC x ⟨m, hm⟩) Sum.inr_ne_inl
          (control (str x l ⟨m, hm⟩).gate)) :
          TSpace (QubitCells (WL x)) (ctrlReg x l ⟨m, hm⟩).toFun →ₗ[ℂ] _)
        (selectMiddle x hx C σ l m)
      = selectMiddle x hx C σ l (m + 1) := by
  rw [selectMiddle, selectMiddle, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  refine congrArg (_ • ·) ?_
  have h := pairGate_ctrl_ancEmbed (L₁ := SysL x) l ⟨m, hm⟩ (str x l ⟨m, hm⟩).gate
    (oneHot x i) (selMidW x σ l m i (C i))
  refine h.trans ?_
  by_cases hil : i = l
  · subst hil
    rw [oneHot_self, if_pos rfl]
    refine congrArg _ ?_
    have hW1 : selMidW x σ i m i (C i) = ((sg x σ i : ℝ) : ℂ) • stringTake (str x i) m (C i) := by
      rw [selMidW, if_neg (lt_irrefl _), if_pos rfl, LinearMap.smul_apply]
    have hW2 : selMidW x σ i (m + 1) i (C i)
        = ((sg x σ i : ℝ) : ℂ) • stringTake (str x i) (m + 1) (C i) := by
      rw [selMidW, if_neg (lt_irrefl _), if_pos rfl, LinearMap.smul_apply]
    rw [hW1, hW2, map_smul]
    refine congrArg (_ • ·) ?_
    rw [stringTake_succ (str x i) m hm, LinearMap.comp_apply]
  · rw [oneHot_ne x (Ne.symm hil), if_neg Bool.false_ne_true]
    refine congrArg _ ?_
    rw [selMidW, selMidW]
    by_cases h2 : (i : ℕ) < (l : ℕ)
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg hil, if_neg hil]

theorem selectMiddle_top (σ : ST) (l : AncL x)
    (C : AncL x → System x) :
    selectMiddle x hx C σ l (2 ^ x) = selectState x hx C σ ((l : ℕ) + 1) := by
  rw [selectMiddle, selectState]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (_ • ·) ?_
  refine congrArg _ ?_
  rw [selMidW, selW]
  by_cases h2 : (i : ℕ) < (l : ℕ)
  · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
  · by_cases hil : i = l
    · subst hil
      rw [if_neg h2, if_pos rfl, if_pos (Nat.lt_succ_self _), stringTake_top]
    · have h3 : ¬ (i : ℕ) < (l : ℕ) + 1 := by
        have : (i : ℕ) ≠ (l : ℕ) := fun hc => hil (Fin.ext hc)
        omega
      rw [if_neg h2, if_neg hil, if_neg h3]

end Qhl.HubbardLCUArray
