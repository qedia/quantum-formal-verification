import Qhl.Register.PauliString

/-!
# Partial Pauli strings

`stringTake P m` is the Pauli string whose factor at site `t` is `P t` when
`t < m` and the identity otherwise. This closed factor profile gives the
SELECT invariant independently of a gate list. Its local successor law changes
one factor; zero and full profiles give the loop endpoints.
-/

namespace Qhl

open Finset

section

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `stringOn` over any `Nodup` list that covers every site is the full
Pauli string (site order is immaterial). -/
theorem stringOn_eq_pauliString (P : L → PLetter) (l : List L) (hl : l.Nodup)
    (hcov : ∀ a, a ∈ l) : stringOn P l = pauliString P := by
  refine qubitEndM_ext fun f => ?_
  rw [stringOn_deltav P l hl f, pauliString_deltav]
  have h1 : l.toFinset = univ := by
    ext a
    simp [hcov a]
  have h2 : (fun k => if k ∈ l then xor (P k).flips (f k) else f k)
      = fun k => xor (P k).flips (f k) := by
    funext k
    rw [if_pos (hcov k)]
  rw [h1, h2]

/-- The all-identity factor profile is the identity operator. -/
theorem pauliString_one :
    pauliString (fun _ : L => PLetter.one) = 1 := by
  refine qubitEndM_ext fun f => ?_
  simp [pauliString_deltav, PLetter.ph, PLetter.flips]

/-- Replacing one identity factor is a local one-site gate action. -/
theorem pauliString_update_one (P : L → PLetter) (a : L)
    (p : PLetter) (ha : P a = PLetter.one) :
    pauliString (Function.update P a p) =
      gateAt L a p.gate ∘ₗ pauliString P := by
  refine qubitEndM_ext fun f => ?_
  have hprod : (∏ k, (Function.update P a p k).ph (f k)) =
      p.ph (f a) * ∏ k, (P k).ph (f k) := by
    rw [← Finset.mul_prod_erase univ
      (fun k => (Function.update P a p k).ph (f k)) (mem_univ a),
      Function.update_self,
      ← Finset.mul_prod_erase univ (fun k => (P k).ph (f k)) (mem_univ a),
      ha, PLetter.ph, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hfa : xor (P a).flips (f a) = f a := by
    simp [ha, PLetter.flips]
  have hket : (fun k => xor (Function.update P a p k).flips (f k)) =
      Function.update (fun k => xor (P k).flips (f k)) a
        (xor p.flips (f a)) := by
    funext k
    by_cases hk : k = a
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rw [LinearMap.comp_apply, pauliString_deltav, pauliString_deltav,
    map_smul, gateAt_letter_deltav, hfa, smul_smul, hprod, hket, mul_comm]

end

section Take

variable {n : ℕ}

/-- The closed Pauli factor profile: `P t` below `m`, identity elsewhere. -/
noncomputable def stringTake (P : Fin n → PLetter) (m : ℕ) :
    EndM (QubitCells (Fin n)) (univ : Finset (Fin n)) :=
  pauliString (fun t => if (t : ℕ) < m then P t else PLetter.one)

@[simp]
theorem stringTake_zero (P : Fin n → PLetter) : stringTake P 0 = 1 := by
  simpa [stringTake] using (pauliString_one (L := Fin n))

/-- One rung changes just the factor at its current site. -/
theorem stringTake_succ (P : Fin n → PLetter) (m : ℕ) (hm : m < n) :
    stringTake P (m + 1)
      = gateAt (Fin n) ⟨m, hm⟩ (P ⟨m, hm⟩).gate ∘ₗ stringTake P m := by
  have hprofile : (fun t : Fin n => if (t : ℕ) < m + 1 then P t else PLetter.one) =
      Function.update (fun t : Fin n => if (t : ℕ) < m then P t else PLetter.one)
        ⟨m, hm⟩ (P ⟨m, hm⟩) := by
    funext t
    by_cases ht : t = ⟨m, hm⟩
    · subst ht
      simp
    · rw [Function.update_of_ne ht]
      have htm : (t : ℕ) ≠ m := fun h => ht (Fin.ext h)
      have hi : ((t : ℕ) < m + 1) ↔ (t : ℕ) < m := by omega
      simp only [hi]
  unfold stringTake
  rw [hprofile]
  apply pauliString_update_one
  simp

/-- The full factor profile is the target Pauli string. -/
theorem stringTake_top (P : Fin n → PLetter) : stringTake P n = pauliString P := by
  unfold stringTake
  congr 1
  funext t
  exact if_pos t.isLt

/-- Every partial factor profile is unitary. -/
theorem isUnitary_stringTake (P : Fin n → PLetter) (m : ℕ) :
    IsUnitary (stringTake P m) :=
  isUnitary_pauliString _

end Take

end Qhl
