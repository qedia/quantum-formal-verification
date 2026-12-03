import Qhl.Logic.CountedWhile
import Qhl.Logic.AncillaEmbed
import Qhl.Gate.Givens
import Qhl.Register.HubbardBK
import Qhl.Register.PauliChain

/-! # LCU program, coefficient data, and local gate mathematics

The literal preparation, SELECT, and inverse-preparation loops are shared by
both the coherent source proof and compatibility results. The Hamiltonian
coefficients, closed tail arrays, and branch operators are mathematical data;
this module contains no whole-program proof or execution-chain assertion.
-/

namespace Qhl.HubbardLCU
open Qhl Qhl.BravyiKitaev Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal

section
variable (x : ℕ)

/-! ## §1. The world and the LCU term data -/

/-- The number of LCU terms: six Pauli strings per adjacent pair. -/
abbrev NT : ℕ := nPairs x * 6

/-- The system labels. -/
abbrev SysL : Type := Fin (2 ^ x)

/-- The ancilla labels: one one-hot cell per LCU term. -/
abbrev AncL : Type := Fin (NT x)

/-- The world: system block ⊕ ancilla block, every cell a qubit. -/
abbrev WL : Type := SysL x ⊕ AncL x

/-- The classical store: the Hamiltonian coefficients `(t, U)`. -/
abbrev ST : Type := ℝ × ℝ

/-- The widened classical store of the counted loops: outer counter, inner
counter, Hamiltonian coefficients.  The outer counter is
`CounterLens.fst3 ST`, the inner (letter) counter `CounterLens.snd3 ST`. -/
abbrev STc : Type := ℕ × ℕ × ST

/-- The named accessor of the coefficient block of the widened store: every
state family and every semantic fact below reads the store only through
`coef`. -/
abbrev coef (σ : STc) : ST := σ.2.2

/-- The linear indexing of the term family. -/
def tIdx : Fin (NT x) ≃ Fin (nPairs x) × Fin 6 := finProdFinEquiv.symm

/-- The `i`-th Pauli string of the Hamiltonian. -/
noncomputable def str (i : Fin (NT x)) : Fin (2 ^ x) → PLetter :=
  termString x (tIdx x i)

/-- The `i`-th real coefficient, read from the store. -/
noncomputable def cf (σ : ST) (i : Fin (NT x)) : ℝ :=
  termCoef x σ.1 σ.2 (tIdx x i)

/-- The one-norm `λ = ∑ |c_l|` of the coefficient family. -/
noncomputable def lam (σ : ST) : ℝ := ∑ i : Fin (NT x), |cf x σ i|

/-- The sign of the `i`-th coefficient. -/
noncomputable def sg (σ : ST) (i : Fin (NT x)) : ℝ :=
  if cf x σ i < 0 then -1 else 1

theorem sg_mul_abs (σ : ST) (i : Fin (NT x)) :
    sg x σ i * |cf x σ i| = cf x σ i := by
  rw [sg]
  rcases lt_or_ge (cf x σ i) 0 with h | h
  · rw [if_pos h, abs_of_neg h]
    ring
  · rw [if_neg (not_lt.mpr h), abs_of_nonneg h, one_mul]

theorem sg_sq (σ : ST) (i : Fin (NT x)) : sg x σ i * sg x σ i = 1 := by
  rw [sg]
  split_ifs <;> norm_num

/-- The linear-index form of the faithfulness theorem `hubbardBK_eq`. -/
theorem hubbard_sum_eq (σ : ST) :
    (∑ i : Fin (NT x), ((cf x σ i : ℝ) : ℂ) • pauliString (str x i))
      = hubbardOp x σ.1 σ.2 := by
  rw [← hubbardBK_eq]
  exact Equiv.sum_comp (tIdx x)
    (fun l => ((termCoef x σ.1 σ.2 l : ℝ) : ℂ) • pauliString (termString x l))

theorem NT_pos (hx : 0 < x) : 0 < NT x := by
  have h1 : 1 < 2 ^ x := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h2 : 0 < nPairs x := by
    unfold nPairs
    omega
  exact Nat.mul_pos h2 (by norm_num)

theorem NT_gt_one (hx : 0 < x) : 1 < NT x := by
  have h1 : 1 < 2 ^ x := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h2 : 0 < nPairs x := by
    unfold nPairs
    omega
  show 1 < nPairs x * 6
  omega

variable (hx : 0 < x)

/-! ## §2. The amplitude profile, tails, and rotation angles -/

/-- The preparation amplitudes `a_i = √(|c_i|/λ)`, with the normalized
one-hot fallback at `λ = 0` (so the profile is a unit vector for **every**
store value). -/
noncomputable def am (σ : ST) (i : Fin (NT x)) : ℝ :=
  if 0 < lam x σ then Real.sqrt (|cf x σ i| / lam x σ)
  else if i = ⟨0, NT_pos x hx⟩ then 1 else 0

theorem am_nonneg (σ : ST) (i : Fin (NT x)) : 0 ≤ am x hx σ i := by
  rw [am]
  split_ifs <;> first | exact Real.sqrt_nonneg _ | norm_num

theorem sum_am_sq (σ : ST) : ∑ i : Fin (NT x), am x hx σ i ^ 2 = 1 := by
  by_cases h : 0 < lam x σ
  · simp only [am, if_pos h]
    have hterm : ∀ i : Fin (NT x),
        Real.sqrt (|cf x σ i| / lam x σ) ^ 2 = |cf x σ i| / lam x σ := fun i =>
      Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt h))
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div, ← lam,
      div_self (ne_of_gt h)]
  · simp only [am, if_neg h]
    rw [Finset.sum_congr rfl (g := fun i => if i = ⟨0, NT_pos x hx⟩ then 1 else 0)
      fun i _ => by split_ifs <;> norm_num]
    rw [Finset.sum_ite_eq' univ (⟨0, NT_pos x hx⟩ : Fin (NT x)) (fun _ => (1 : ℝ)),
      if_pos (mem_univ _)]

/-- The tail norm `tail_k = √(∑_{i ≥ k} a_i²)`. -/
noncomputable def tl (σ : ST) (k : ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin (NT x), if k ≤ (i : ℕ) then am x hx σ i ^ 2 else 0)

theorem tl_nonneg (σ : ST) (k : ℕ) : 0 ≤ tl x hx σ k := Real.sqrt_nonneg _

theorem tl_sum_nonneg (σ : ST) (k : ℕ) :
    0 ≤ ∑ i : Fin (NT x), if k ≤ (i : ℕ) then am x hx σ i ^ 2 else 0 :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · positivity
    · exact le_refl 0

theorem tl_zero (σ : ST) : tl x hx σ 0 = 1 := by
  rw [tl]
  rw [Finset.sum_congr rfl (g := fun i => am x hx σ i ^ 2)
    fun i _ => if_pos (Nat.zero_le _)]
  rw [sum_am_sq x hx σ, Real.sqrt_one]

/-- The tail recursion: `tail_k² = a_k² + tail_{k+1}²`. -/
theorem tl_sq_succ (σ : ST) (k : ℕ) (hk : k < NT x) :
    tl x hx σ k ^ 2 = am x hx σ ⟨k, hk⟩ ^ 2 + tl x hx σ (k + 1) ^ 2 := by
  rw [tl, tl, Real.sq_sqrt (tl_sum_nonneg x hx σ k),
    Real.sq_sqrt (tl_sum_nonneg x hx σ (k + 1))]
  have hsplit : ∀ i : Fin (NT x),
      (if k ≤ (i : ℕ) then am x hx σ i ^ 2 else 0)
        = (if i = ⟨k, hk⟩ then am x hx σ ⟨k, hk⟩ ^ 2 else 0)
          + (if k + 1 ≤ (i : ℕ) then am x hx σ i ^ 2 else 0) := by
    intro i
    by_cases h1 : i = ⟨k, hk⟩
    · subst h1
      simp
    · have h2 : (i : ℕ) ≠ k := fun hc => h1 (Fin.ext hc)
      by_cases h3 : k ≤ (i : ℕ)
      · rw [if_pos h3, if_neg h1, if_pos (by omega), zero_add]
      · rw [if_neg h3, if_neg h1, if_neg (by omega), zero_add]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ (⟨k, hk⟩ : Fin (NT x)), if_pos (mem_univ _)]

theorem tl_top (σ : ST) : tl x hx σ (NT x) = 0 := by
  rw [tl]
  rw [Finset.sum_congr rfl (g := fun _ => (0 : ℝ))
    fun i _ => if_neg (by have := i.isLt; omega)]
  rw [Finset.sum_const_zero, Real.sqrt_zero]

theorem am_le_tl (σ : ST) (k : ℕ) (hk : k < NT x) :
    am x hx σ ⟨k, hk⟩ ≤ tl x hx σ k := by
  rw [tl, show am x hx σ ⟨k, hk⟩ = Real.sqrt (am x hx σ ⟨k, hk⟩ ^ 2) from
    (Real.sqrt_sq (am_nonneg x hx σ _)).symm]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.single_le_sum (f := fun i : Fin (NT x) =>
    if k ≤ (i : ℕ) then am x hx σ i ^ 2 else 0) (fun i _ => ?_) (mem_univ ⟨k, hk⟩)
    |>.trans_eq' ?_
  · split_ifs
    · positivity
    · exact le_refl 0
  · rw [if_pos (le_refl k)]

/-- The last tail is the last amplitude. -/
theorem tl_last (σ : ST) (hk : NT x - 1 < NT x) :
    tl x hx σ (NT x - 1) = am x hx σ ⟨NT x - 1, hk⟩ := by
  have h1 := tl_sq_succ x hx σ (NT x - 1) hk
  have h2 : NT x - 1 + 1 = NT x := by have := NT_pos x hx; omega
  rw [h2, tl_top] at h1
  have h3 : tl x hx σ (NT x - 1) ^ 2 = am x hx σ ⟨NT x - 1, hk⟩ ^ 2 := by
    rw [h1]
    ring
  calc tl x hx σ (NT x - 1) = Real.sqrt (tl x hx σ (NT x - 1) ^ 2) :=
        (Real.sqrt_sq (tl_nonneg x hx σ _)).symm
    _ = Real.sqrt (am x hx σ ⟨NT x - 1, hk⟩ ^ 2) := by rw [h3]
    _ = am x hx σ ⟨NT x - 1, hk⟩ := Real.sqrt_sq (am_nonneg x hx σ _)

/-- The chain angle of step `j`. -/
noncomputable def ang (σ : ST) (j : ℕ) (hj : j < NT x) : ℝ :=
  Real.arccos (am x hx σ ⟨j, hj⟩ / tl x hx σ j)

theorem div_am_tl_mem (σ : ST) (j : ℕ) (hj : j < NT x) :
    0 ≤ am x hx σ ⟨j, hj⟩ / tl x hx σ j ∧ am x hx σ ⟨j, hj⟩ / tl x hx σ j ≤ 1 := by
  rcases eq_or_lt_of_le (tl_nonneg x hx σ j) with h0 | h0
  · rw [← h0, div_zero]
    norm_num
  · exact ⟨div_nonneg (am_nonneg x hx σ _) (le_of_lt h0),
      (div_le_one h0).mpr (am_le_tl x hx σ j hj)⟩

/-- The cosine step law: `cos θⱼ · tailⱼ = aⱼ`. -/
theorem cos_ang_mul (σ : ST) (j : ℕ) (hj : j < NT x) :
    Real.cos (ang x hx σ j hj) * tl x hx σ j = am x hx σ ⟨j, hj⟩ := by
  rcases eq_or_lt_of_le (tl_nonneg x hx σ j) with h0 | h0
  · have ham : am x hx σ ⟨j, hj⟩ = 0 :=
      le_antisymm (by rw [h0]; exact am_le_tl x hx σ j hj) (am_nonneg x hx σ _)
    rw [← h0, mul_zero, ham]
  · rw [ang, Real.cos_arccos (by linarith [(div_am_tl_mem x hx σ j hj).1])
      (div_am_tl_mem x hx σ j hj).2]
    field_simp

/-- The sine step law: `sin θⱼ · tailⱼ = tailⱼ₊₁`. -/
theorem sin_ang_mul (σ : ST) (j : ℕ) (hj : j < NT x) :
    Real.sin (ang x hx σ j hj) * tl x hx σ j = tl x hx σ (j + 1) := by
  have hy := div_am_tl_mem x hx σ j hj
  have hsin : Real.sin (ang x hx σ j hj)
      = Real.sqrt (1 - (am x hx σ ⟨j, hj⟩ / tl x hx σ j) ^ 2) := by
    rw [ang, Real.sin_arccos]
  have hnn : 0 ≤ Real.sin (ang x hx σ j hj) * tl x hx σ j := by
    rw [hsin]
    exact mul_nonneg (Real.sqrt_nonneg _) (tl_nonneg x hx σ j)
  have hsq : (Real.sin (ang x hx σ j hj) * tl x hx σ j) ^ 2
      = tl x hx σ (j + 1) ^ 2 := by
    rw [mul_pow, hsin, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
    rcases eq_or_lt_of_le (tl_nonneg x hx σ j) with h0 | h0
    · have h1 := tl_sq_succ x hx σ j hj
      have ham : am x hx σ ⟨j, hj⟩ = 0 :=
        le_antisymm (by rw [h0]; exact am_le_tl x hx σ j hj) (am_nonneg x hx σ _)
      rw [← h0, ham] at h1
      rw [← h0]
      nlinarith [h1]
    · have h1 := tl_sq_succ x hx σ j hj
      field_simp
      nlinarith [h1]
  calc Real.sin (ang x hx σ j hj) * tl x hx σ j
      = Real.sqrt ((Real.sin (ang x hx σ j hj) * tl x hx σ j) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (tl x hx σ (j + 1) ^ 2) := by rw [hsq]
    _ = tl x hx σ (j + 1) := Real.sqrt_sq (tl_nonneg x hx σ _)

/-! ## §3. The registers and the program -/

/-- An ancilla cell, as a world label. -/
abbrev aC (i : AncL x) : WL x := Sum.inr i

/-- A system cell, as a world label. -/
abbrev sC (s : SysL x) : WL x := Sum.inl s

/-- The left cell of preparation step `j`. -/
def jA (j : Fin (NT x - 1)) : AncL x := ⟨(j : ℕ), by have := j.isLt; omega⟩

/-- The right cell of preparation step `j`. -/
def jB (j : Fin (NT x - 1)) : AncL x := ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩

theorem jA_ne_jB (j : Fin (NT x - 1)) : aC x (jA x j) ≠ aC x (jB x j) := by
  intro hc
  have h1 := Sum.inr_injective hc
  have h2 : ((j : ℕ) : ℕ) = (j : ℕ) + 1 := congrArg Fin.val h1
  omega

theorem jB_lt (j : Fin (NT x - 1)) : (j : ℕ) + 1 < NT x := by
  have := j.isLt
  omega

theorem jA_lt (j : Fin (NT x - 1)) : (j : ℕ) < NT x := by
  have := j.isLt
  omega

/-! The total counter-to-cell conversions (the library `cell` pattern): each
loop body reads its register from the store counters through these, so the
register expressions are total; below the loop bound they read back the
counter exactly. -/

/-- The store-read preparation step: the `k % (N-1)`-th Givens position. -/
def jCell (k : ℕ) : Fin (NT x - 1) :=
  ⟨k % (NT x - 1), Nat.mod_lt _ (by have := NT_gt_one x hx; omega)⟩

theorem jCell_val {k : ℕ} (hk : k < NT x - 1) : ((jCell x hx k : Fin (NT x - 1)) : ℕ) = k :=
  Nat.mod_eq_of_lt hk

theorem jCell_eq_mk {k : ℕ} (hk : k < NT x - 1) : jCell x hx k = ⟨k, hk⟩ :=
  Fin.ext (jCell_val x hx hk)

/-- The store-read SELECT rung: the `k % N`-th term cell. -/
def lCell (k : ℕ) : AncL x := ⟨k % NT x, Nat.mod_lt _ (NT_pos x hx)⟩

theorem lCell_val {k : ℕ} (hk : k < NT x) : ((lCell x hx k : AncL x) : ℕ) = k :=
  Nat.mod_eq_of_lt hk

theorem lCell_eq_mk {k : ℕ} (hk : k < NT x) : lCell x hx k = ⟨k, hk⟩ :=
  Fin.ext (lCell_val x hx hk)

/-- The store-read system site: the `k % 2^x`-th mode. -/
def sCell (k : ℕ) : SysL x := ⟨k % 2 ^ x, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩

theorem sCell_val {k : ℕ} (hk : k < 2 ^ x) : ((sCell x k : SysL x) : ℕ) = k :=
  Nat.mod_eq_of_lt hk

theorem sCell_eq_mk {k : ℕ} (hk : k < 2 ^ x) : sCell x k = ⟨k, hk⟩ :=
  Fin.ext (sCell_val x hk)

/-- The two-cell register of preparation step `j`. -/
noncomputable def prepReg (j : Fin (NT x - 1)) : Reg (WL x) 2 :=
  Reg.pair (aC x (jA x j)) (aC x (jB x j)) (jA_ne_jB x j)

/-- The `X` gate on ancilla cell `0`. -/
noncomputable def xProg0 : Prog STc (QubitCells (WL x)) :=
  Prog.unitary 1 (RegExpr.const (Reg.single (aC x ⟨0, NT_pos x hx⟩)))
    (fun _ => singleGate (QubitCells (WL x)) _ X)

/-- The PREPARE body's register expression: the Givens pair at the outer
counter. -/
noncomputable def prepRegE : RegExpr STc (WL x) 2 :=
  fun σ => (prepReg x (jCell x hx σ.1)).toFun

/-- The Givens gate at the outer counter, its angle computed from the
coefficient block of the store. -/
noncomputable def prepGateE (σ : STc) :
    UnitaryOp (TSpace (QubitCells (WL x)) (prepRegE x hx σ)) :=
  pairGate (D := QubitCells (WL x)) (aC x (jA x (jCell x hx σ.1)))
    (aC x (jB x (jCell x hx σ.1))) (jA_ne_jB x (jCell x hx σ.1))
    (givens (ang x hx (coef σ) ((jCell x hx σ.1 : Fin (NT x - 1)) : ℕ)
      (jA_lt x (jCell x hx σ.1))))

/-- The PREPARE loop body: one store-read Givens gate. -/
noncomputable def prepBody : Prog STc (QubitCells (WL x)) :=
  Prog.unitary 2 (prepRegE x hx) (prepGateE x hx)

/-- **PREPARE**: `X` on ancilla `0`, then the counted Givens chain. -/
noncomputable def prepProg : Prog STc (QubitCells (WL x)) :=
  (xProg0 x hx).seq
    (countedProg (CounterLens.fst3 ST) (fun _ => NT x - 1) (prepBody x hx))

/-- The sign body's register expression: the term cell at the outer
counter. -/
def sgnRegE : RegExpr STc (WL x) 1 :=
  fun σ => (Reg.single (aC x (lCell x hx σ.1))).toFun

/-- The sign gate at the outer counter, its sign computed from the
coefficient block of the store. -/
noncomputable def sgnGateE (σ : STc) :
    UnitaryOp (TSpace (QubitCells (WL x)) (sgnRegE x hx σ)) :=
  singleGate (QubitCells (WL x)) (aC x (lCell x hx σ.1))
    (sgnGate (cf x (coef σ) (lCell x hx σ.1)))

/-- The sign step of the SELECT rung. -/
noncomputable def sgnBody : Prog STc (QubitCells (WL x)) :=
  Prog.unitary 1 (sgnRegE x hx) (sgnGateE x hx)

/-- The controlled-letter register of rung `i` at system site `s`. -/
noncomputable def ctrlReg (i : AncL x) (s : SysL x) : Reg (WL x) 2 :=
  Reg.pair (aC x i) (sC x s) Sum.inr_ne_inl

/-- The controlled-letter body's register expression: the outer-counter term
cell paired with the inner-counter system site. -/
noncomputable def ctrlRegE : RegExpr STc (WL x) 2 :=
  fun σ => (ctrlReg x (lCell x hx σ.1) (sCell x σ.2.1)).toFun

/-- The controlled letter gate at the two counters. -/
noncomputable def ctrlGateE (σ : STc) :
    UnitaryOp (TSpace (QubitCells (WL x)) (ctrlRegE x hx σ)) :=
  pairGate (D := QubitCells (WL x)) (aC x (lCell x hx σ.1))
    (sC x (sCell x σ.2.1)) Sum.inr_ne_inl
    (control (str x (lCell x hx σ.1) (sCell x σ.2.1)).gate)

/-- The letter step of the SELECT rung. -/
noncomputable def ctrlBody : Prog STc (QubitCells (WL x)) :=
  Prog.unitary 2 (ctrlRegE x hx) (ctrlGateE x hx)

/-- **One SELECT rung**: the sign gate, then the counted letter loop over the
system sites (the inner counter). -/
noncomputable def rungBody : Prog STc (QubitCells (WL x)) :=
  (sgnBody x hx).seq
    (countedProg (CounterLens.snd3 ST) (fun _ => 2 ^ x) (ctrlBody x hx))

/-- **SELECT**: the counted rung loop over the term cells. -/
noncomputable def selProg : Prog STc (QubitCells (WL x)) :=
  countedProg (CounterLens.fst3 ST) (fun _ => NT x) (rungBody x hx)

/-- The UNPREPARE body's register expression: the Givens pair at the
**reversed** outer counter `N - 2 - c`. -/
noncomputable def unprepRegE : RegExpr STc (WL x) 2 :=
  fun σ => (prepReg x (jCell x hx (NT x - 2 - σ.1))).toFun

/-- The inverse Givens gate at the reversed outer counter. -/
noncomputable def unprepGateE (σ : STc) :
    UnitaryOp (TSpace (QubitCells (WL x)) (unprepRegE x hx σ)) :=
  pairGate (D := QubitCells (WL x)) (aC x (jA x (jCell x hx (NT x - 2 - σ.1))))
    (aC x (jB x (jCell x hx (NT x - 2 - σ.1)))) (jA_ne_jB x (jCell x hx (NT x - 2 - σ.1)))
    (givens (-(ang x hx (coef σ) ((jCell x hx (NT x - 2 - σ.1) : Fin (NT x - 1)) : ℕ)
      (jA_lt x (jCell x hx (NT x - 2 - σ.1))))))

/-- The UNPREPARE loop body: one store-read inverse Givens gate. -/
noncomputable def unprepBody : Prog STc (QubitCells (WL x)) :=
  Prog.unitary 2 (unprepRegE x hx) (unprepGateE x hx)

/-- **UNPREPARE**: the counted reversed inverse Givens chain, then `X` on
ancilla `0`. -/
noncomputable def unprepProg : Prog STc (QubitCells (WL x)) :=
  (countedProg (CounterLens.fst3 ST) (fun _ => NT x - 1) (unprepBody x hx)).seq
    (xProg0 x hx)

/-- **The LCU block-encoding program.** -/
noncomputable def lcuProg : Prog STc (QubitCells (WL x)) :=
  (prepProg x hx).seq ((selProg x hx).seq (unprepProg x hx))

/-! ## §4. The one-hot states and structural helpers -/

/-- The one-hot ancilla pattern. -/
def oneHot (i : AncL x) : AncL x → Bool := fun a => decide (a = i)

/-- The all-zero ancilla pattern. -/
def anc0 : AncL x → Bool := fun _ => false

theorem oneHot_self (i : AncL x) : oneHot x i i = true := by simp [oneHot]

theorem oneHot_ne {i a : AncL x} (h : a ≠ i) : oneHot x i a = false := by
  simp [oneHot, h]

theorem oneHot_injective : Function.Injective (oneHot x) := by
  intro i i' h
  have h2 := congrFun h i
  rw [oneHot_self] at h2
  have h3 : decide (i = i') = true := h2.symm
  exact of_decide_eq_true h3

/-- Sums agreeing off a pair of indices and in aggregate on the pair agree. -/
theorem sum_eq_of_eq_off_pair {V : Type*} [AddCommMonoid V] (a b : AncL x)
    (hab : a ≠ b) (G G' : AncL x → V)
    (hoff : ∀ i, i ≠ a → i ≠ b → G i = G' i)
    (hpair : G a + G b = G' a + G' b) :
    ∑ i : AncL x, G i = ∑ i : AncL x, G' i := by
  have hbm : b ∈ (univ : Finset (AncL x)).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
  rw [← Finset.add_sum_erase _ G (mem_univ a), ← Finset.add_sum_erase _ G hbm,
    ← Finset.add_sum_erase _ G' (mem_univ a), ← Finset.add_sum_erase _ G' hbm]
  rw [← add_assoc, ← add_assoc, hpair]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := Finset.mem_erase.mp hi
  have h2 := Finset.mem_erase.mp h1.2
  exact hoff i h2.1 h1.1

/-- The inner product of two one-hot superpositions with per-branch system
vectors: branches are orthogonal, matching branches contract. -/
theorem inner_sum_emb (c d : AncL x → ℂ)
    (u v : AncL x → HS (QubitCells (SysL x)) (univ : Finset (SysL x))) :
    (⟪∑ i : AncL x, c i • ancEmbed (L₁ := SysL x) (oneHot x i) (u i),
      ∑ i : AncL x, d i • ancEmbed (L₁ := SysL x) (oneHot x i) (v i)⟫ : ℂ)
      = ∑ i : AncL x, (starRingEnd ℂ) (c i) * d i * ⟪u i, v i⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum]
  have hterm : ∀ i' : AncL x,
      (⟪ancEmbed (L₁ := SysL x) (oneHot x i) (u i),
        d i' • ancEmbed (L₁ := SysL x) (oneHot x i') (v i')⟫ : ℂ)
      = if i = i' then d i' * ⟪u i, v i'⟫ else 0 := by
    intro i'
    rw [inner_smul_right, inner_ancEmbed]
    by_cases h : i = i'
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun hc => h (oneHot_injective x hc)), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun i' _ => hterm i',
    Finset.sum_ite_eq univ i (fun i' => d i' * (⟪u i, v i'⟫ : ℂ)), if_pos (mem_univ i)]
  ring

/-- A one-hot superposition of unit branches with a unit coefficient profile
is a unit vector. -/
theorem norm_sum_emb (c : AncL x → ℝ)
    (u : AncL x → HS (QubitCells (SysL x)) (univ : Finset (SysL x)))
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∑ i : AncL x, c i ^ 2 = 1) :
    ‖∑ i : AncL x, ((c i : ℝ) : ℂ) • ancEmbed (L₁ := SysL x) (oneHot x i) (u i)‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [inner_sum_emb]
  have hterm : ∀ i : AncL x,
      (starRingEnd ℂ) ((c i : ℝ) : ℂ) * ((c i : ℝ) : ℂ) * (⟪u i, u i⟫ : ℂ)
        = ((c i ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu i]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum, hc,
    Complex.ofReal_one]

/-! ## Local one-hot and gate identities -/

/-- Ancilla cell `0`. -/
def a0 : AncL x := ⟨0, NT_pos x hx⟩

theorem jA_ne_jB_fin (j : Fin (NT x - 1)) : jA x j ≠ jB x j := by
  intro hc
  have h2 : ((j : ℕ) : ℕ) = (j : ℕ) + 1 := congrArg Fin.val hc
  omega

/-- The two-update collapse: writing the resting pattern back. -/
theorem upd_at_self (j : Fin (NT x - 1)) :
    Function.update (Function.update (oneHot x (jA x j)) (jA x j) true) (jB x j) false
      = oneHot x (jA x j) := by
  funext a
  rcases eq_or_ne a (jB x j) with rfl | h1
  · rw [Function.update_self, oneHot_ne x (Ne.symm (jA_ne_jB_fin x j))]
  · rw [Function.update_of_ne h1]
    rcases eq_or_ne a (jA x j) with rfl | h2
    · rw [Function.update_self, oneHot_self]
    · rw [Function.update_of_ne h2]

/-- The two-update collapse: moving the flag one cell down. -/
theorem upd_at_shift (j : Fin (NT x - 1)) :
    Function.update (Function.update (oneHot x (jA x j)) (jA x j) false) (jB x j) true
      = oneHot x (jB x j) := by
  funext a
  rcases eq_or_ne a (jB x j) with rfl | h1
  · rw [Function.update_self, oneHot_self]
  · rw [Function.update_of_ne h1, oneHot_ne x h1]
    rcases eq_or_ne a (jA x j) with rfl | h2
    · rw [Function.update_self]
    · rw [Function.update_of_ne h2, oneHot_ne x h2]

/-- The two-update collapse on an untouched pattern. -/
theorem upd_off (j : Fin (NT x - 1)) (i : AncL x) (hiA : i ≠ jA x j)
    (hiB : i ≠ jB x j) :
    Function.update (Function.update (oneHot x i) (jA x j) false) (jB x j) false
      = oneHot x i := by
  funext a
  rcases eq_or_ne a (jB x j) with rfl | h1
  · rw [Function.update_self, oneHot_ne x (Ne.symm hiB)]
  · rw [Function.update_of_ne h1]
    rcases eq_or_ne a (jA x j) with rfl | h2
    · rw [Function.update_self, oneHot_ne x (Ne.symm hiA)]
    · rw [Function.update_of_ne h2]

/-- A Givens step fixes every branch whose flag is away from its two cells. -/
theorem prep_gate_off (θ : ℝ) (j : Fin (NT x - 1)) (i : AncL x)
    (hiA : i ≠ jA x j) (hiB : i ≠ jB x j)
    (w : HS (QubitCells (SysL x)) (univ : Finset (SysL x))) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens θ)) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _)
        (ancEmbed (L₁ := SysL x) (oneHot x i) w)
      = ancEmbed (L₁ := SysL x) (oneHot x i) w := by
  have hbc : oneHot x i (jA x j) = false := oneHot_ne x (Ne.symm hiA)
  have hbd : oneHot x i (jB x j) = false := oneHot_ne x (Ne.symm hiB)
  have hG : (givens θ : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool))
      (vpair (qbit (oneHot x i (jA x j))) (qbit (oneHot x i (jB x j))))
      = ∑ q ∈ ({(false, false)} : Finset (Bool × Bool)),
          (1 : ℂ) • vpair (qbit (id q).1) (qbit (id q).2) := by
    rw [hbc, hbd, Finset.sum_singleton, one_smul]
    exact givens_vpair_00 θ
  have h := pairGate_anc_ancEmbed (L₁ := SysL x) (jA x j) (jB x j) (jA_ne_jB x j)
    (givens θ) (oneHot x i) ({(false, false)} : Finset (Bool × Bool))
    (fun _ => (1 : ℂ)) id hG w
  rw [Finset.sum_singleton, one_smul] at h
  rw [show Function.update (Function.update (oneHot x i) (jA x j)
      ((id ((false : Bool), (false : Bool))).1)) (jB x j) ((id ((false : Bool), (false : Bool))).2)
      = oneHot x i from upd_off x j i hiA hiB] at h
  exact h

/-- **The Givens step on the flag branch**: amplitude moves one cell down. -/
theorem prep_gate_at (θ : ℝ) (j : Fin (NT x - 1))
    (w : HS (QubitCells (SysL x)) (univ : Finset (SysL x))) :
    regLift (prepReg x j)
        ((pairGate (D := QubitCells (WL x)) (aC x (jA x j)) (aC x (jB x j))
          (jA_ne_jB x j) (givens θ)) :
          TSpace (QubitCells (WL x)) (prepReg x j).toFun →ₗ[ℂ] _)
        (ancEmbed (L₁ := SysL x) (oneHot x (jA x j)) w)
      = (Real.cos θ : ℂ) • ancEmbed (L₁ := SysL x) (oneHot x (jA x j)) w
        + (Real.sin θ : ℂ) • ancEmbed (L₁ := SysL x) (oneHot x (jB x j)) w := by
  have hbc : oneHot x (jA x j) (jA x j) = true := oneHot_self x _
  have hbd : oneHot x (jA x j) (jB x j) = false :=
    oneHot_ne x (Ne.symm (jA_ne_jB_fin x j))
  have hpair_ne : ((true, false) : Bool × Bool) ≠ (false, true) := by decide
  have hG : (givens θ : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Bool))
      (vpair (qbit (oneHot x (jA x j) (jA x j))) (qbit (oneHot x (jA x j) (jB x j))))
      = ∑ q ∈ ({(true, false), (false, true)} : Finset (Bool × Bool)),
          (if q.1 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) •
            vpair (qbit (id q).1) (qbit (id q).2) := by
    rw [hbc, hbd, Finset.sum_pair hpair_ne]
    simp only [id_eq, if_true, if_false, Bool.false_eq_true]
    exact givens_vpair_10 θ
  have h := pairGate_anc_ancEmbed (L₁ := SysL x) (jA x j) (jB x j) (jA_ne_jB x j)
    (givens θ) (oneHot x (jA x j)) ({(true, false), (false, true)} : Finset (Bool × Bool))
    (fun q => if q.1 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) id hG w
  rw [Finset.sum_pair hpair_ne] at h
  simp only [id_eq, if_true, if_false, Bool.false_eq_true] at h
  rw [show Function.update (Function.update (oneHot x (jA x j)) (jA x j) true)
        (jB x j) false = oneHot x (jA x j) from upd_at_self x j,
    show Function.update (Function.update (oneHot x (jA x j)) (jA x j) false)
        (jB x j) true = oneHot x (jB x j) from upd_at_shift x j] at h
  exact h

/-- The branch operator after `l` full rungs: the first `l` branches carry
their signed Pauli strings. -/
noncomputable def selW (σ : ST) (l : ℕ) (i : AncL x) :
    EndM (QubitCells (SysL x)) (univ : Finset (SysL x)) :=
  if (i : ℕ) < l then ((sg x σ i : ℝ) : ℂ) • pauliString (str x i) else 1

/-- The branch operator inside rung `l`, after the sign gate and `m` letter
gates. -/
noncomputable def selMidW (σ : ST) (l : AncL x) (m : ℕ) (i : AncL x) :
    EndM (QubitCells (SysL x)) (univ : Finset (SysL x)) :=
  if (i : ℕ) < (l : ℕ) then ((sg x σ i : ℝ) : ℂ) • pauliString (str x i)
  else if i = l then ((sg x σ l : ℝ) : ℂ) • stringTake (str x l) m
  else 1

/-- The lifted `X` on ancilla cell `0`. -/
noncomputable def xLift : EndM (QubitCells (WL x)) (univ : Finset (WL x)) :=
  regLift (Reg.single (aC x (a0 x hx)))
    ((singleGate (QubitCells (WL x)) (aC x (a0 x hx)) X :
      UnitaryOp (TSpace (QubitCells (WL x)) (Reg.single (aC x (a0 x hx))).toFun)) :
      TSpace (QubitCells (WL x)) (Reg.single (aC x (a0 x hx))).toFun →ₗ[ℂ] _)

theorem isUnitary_xLift : IsUnitary (xLift x hx) := isUnitary_regLift _ _

theorem X_mul_X : (X : UnitaryOp 𝕢) * X = 1 := by
  refine Subtype.ext ?_
  rw [UnitaryOp.coe_mul, UnitaryOp.coe_one]
  exact X_comp_X

theorem xLift_comp_self : xLift x hx ∘ₗ xLift x hx = 1 := by
  rw [xLift, regLift_comp, singleGate_coe_comp, X_mul_X, singleGate_coe_one, regLift_one]

theorem adjoint_xLift : LinearMap.adjoint (xLift x hx) = xLift x hx :=
  adjoint_eq_of_comp_eq_one (isUnitary_xLift x hx) (xLift_comp_self x hx)

variable (ψ : HS (QubitCells (SysL x)) (univ : Finset (SysL x)))

/-- The vacuum-block vector of the output. -/
noncomputable def beVec (σ : ST) : HS (QubitCells (SysL x)) (univ : Finset (SysL x)) :=
  ∑ i : AncL x, ((am x hx σ i ^ 2 * sg x σ i : ℝ) : ℂ) • pauliString (str x i) ψ

theorem beVec_eq (σ : ST) (hlam : 0 < lam x σ) :
    beVec x hx ψ σ = (((lam x σ)⁻¹ : ℝ) : ℂ) • hubbardOp x σ.1 σ.2 ψ := by
  rw [beVec, ← hubbard_sum_eq x σ, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, smul_smul]
  congr 1
  have ham : am x hx σ i ^ 2 = |cf x σ i| / lam x σ := by
    rw [am, if_pos hlam]
    exact Real.sq_sqrt (div_nonneg (abs_nonneg _) hlam.le)
  have hreal : am x hx σ i ^ 2 * sg x σ i = (lam x σ)⁻¹ * cf x σ i := by
    rw [ham, div_mul_eq_mul_div, mul_comm (|cf x σ i|) (sg x σ i), sg_mul_abs,
      div_eq_inv_mul]
  rw [show ((am x hx σ i ^ 2 * sg x σ i : ℝ) : ℂ)
      = (((lam x σ)⁻¹ * cf x σ i : ℝ) : ℂ) from congrArg _ hreal]
  push_cast
  ring

end

end Qhl.HubbardLCU
