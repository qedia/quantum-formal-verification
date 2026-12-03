import Qhl.Logic.Syntax.Counted
import Qhl.Logic.Syntax.ProductRules
import Qhl.Logic.Source.CountedWhile
import Qhl.Logic.ProductStateFam
import Qhl.Logic.Soundness
import Qhl.Logic.CountedProdChain
import Qhl.Gate.Qubit
import Qhl.HSpace.LocalGate
import Qhl.Register.Qubits

/-!
# E-4 / L-7f: the parallel Hadamard, as a total-correctness triple

CoqQ's `RS_ParaHadamard_tuple0` (`example.v`): the program that hits every cell
of an `n`-qubit world with a Hadamard,

```
{⊗ᵢ ∣0⟩}  for i do  ut x[i] := H  {⊗ᵢ ∣+⟩}
```

CoqQ's `for` loop is rendered here as the counted `while` loop

```
i := 0;  while i < n do  x[i] *= H;  i := i + 1  od
```

over the classical state space `σT = ℕ` (the loop counter), and the triple is
derived in `Qhl⁺_tot` with the source **(R-Loop-tot)** —
`TotDerivable.whileLoop` — with the
interpolating product state

```
∣φ_σ⟩ = ∣+⟩^{⊗σ} ⊗ ∣0⟩^{⊗(n-σ)}   (`plusAt σ`)
```

as the closed loop invariant and the ranking function `t σ = n - σ`. The single
piece of state algebra is `K_plusAt`: one Hadamard on the cell `σ` turns
`∣φ_σ⟩` into `∣φ_{σ+1}⟩` — and that is now one application of the library
one-site bridge `gateAt_prodV` (`Qhl/Register/Qubits.lean`), the interpolant
itself being the library product state `prodV`. Everything else is the proof
system: two axioms (Ax-Uni, Ax-Ass), (R-Seq), (R-Conseq) and the loop rule —
the triple is never unfolded by induction on the program.

The **fixture** — the standard `n`-qubit world `QubitL n`/`QubitD n`, the
endpoint states `allZeros n = ⊗ᵢ ∣0⟩` and `allPlus n = ⊗ᵢ ∣+⟩` with their
norms and coordinates (`allPlus_apply`: every coordinate is `2^{-n/2}`), their
assertion forms, and the one-site gate `gateAt a U` with its unitarity and its
action on a product state — is the library module `Qhl/Register/Qubits.lean`.
What is genuinely this example's own content is the interpolant `plusAt` and
the loop derivation, glued to the library endpoints by `plusAt_zero`
(`plusAt 0 = ⊗ᵢ ∣0⟩`) and `plusAt_top` (`plusAt n = ⊗ᵢ ∣+⟩`) — the literal
CoqQ endpoints.
-/

namespace Qhl.ParallelHadamardTriple

open Qhl Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal

section

variable (n : ℕ) [NeZero n]

/-! ## §1. The fixture: `n` qubit cells, the counter as classical state -/

/-- The register expression `x[i]` of the loop body (W3): the one-cell
register naming the cell `i`. -/
def regE : RegExpr ℕ (QubitL n) 1 := fun σ => (Reg.single (cell n σ)).toFun

/-- The paper's `Dist(q̄)` (eq (2)) is free for a one-cell register. -/
theorem distE (σ : ℕ) : Function.Injective (regE n σ) := (Reg.single (cell n σ)).inj

/-- The library Hadamard on the tuple space of the one-cell register (R-2). -/
noncomputable def gate (σ : ℕ) : UnitaryOp (TSpace (QubitD n) (regE n σ)) :=
  singleGate (QubitD n) (cell n σ) H

/-- `H` on the cell `σ`, extended to the whole world (W6): the library one-site
gate `gateAt`. -/
noncomputable def K (σ : ℕ) : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  gateAt (QubitL n) (cell n σ) H

theorem regLift_regE (σ : ℕ) : regLift ⟨regE n σ, distE n σ⟩ (gate n σ) = K n σ := rfl

theorem isUnitary_K (σ : ℕ) : IsUnitary (K n σ) := isUnitary_gateAt (QubitL n) (cell n σ) H

/-- The loop guard `i < n`. -/
def bGuard (σ : ℕ) : Bool := decide (σ < n)

/-- The loop body `x[i] *= H; i := i + 1`. -/
noncomputable def body : Prog ℕ (QubitD n) :=
  (Prog.unitary 1 (regE n) (gate n)).seq (Prog.assign fun σ => σ + 1)

/-- E-4: the program `i := 0; while i < n do x[i] *= H; i := i + 1 od`. -/
noncomputable def phProg : Prog ℕ (QubitD n) :=
  (Prog.assign fun _ => 0).seq (Prog.while (bGuard n) (body n))

/-! ## §2. The interpolating product state `∣+⟩^{⊗σ} ⊗ ∣0⟩^{⊗(n-σ)}` -/

/-- The `j`-th factor of the interpolating state: already Hadamarded below
`σ`, still `∣0⟩` from `σ` on. -/
noncomputable def cellVec (σ : ℕ) (j : Fin n) : 𝕢 := if (j : ℕ) < σ then qplus else q0

/-- The interpolating product state `∣+⟩^{⊗σ} ⊗ ∣0⟩^{⊗(n-σ)}`: the library
per-cell product state (`prodV`) of those factors. -/
noncomputable def plusAt (σ : ℕ) : HS (QubitD n) (univ : Finset (QubitL n)) :=
  prodV (QubitD n) (cellVec n σ)

omit [NeZero n] in
/-- At `σ = 0` the interpolating state is the library `⊗ᵢ ∣0⟩`: every factor is
still `∣0⟩`. -/
theorem plusAt_zero : plusAt n 0 = allZeros n := by
  rw [plusAt, allZeros, allZerosOn]
  exact prodV_congr (QubitD n) fun j _ => by simp [cellVec]

omit [NeZero n] in
/-- At `σ = n` the interpolating state is the library `⊗ᵢ ∣+⟩`: every factor
has been Hadamarded. -/
theorem plusAt_top : plusAt n n = allPlus n := by
  rw [plusAt, allPlus, allPlusOn]
  exact prodV_congr (QubitD n) fun j _ => by simp only [cellVec, if_pos j.isLt]

omit [NeZero n] in
/-- Beyond `σ = n` nothing moves: every factor is already `∣+⟩`. -/
theorem plusAt_of_ge {σ : ℕ} (h : n ≤ σ) : plusAt n σ = plusAt n n :=
  prodV_congr (QubitD n) fun j _ => by
    simp only [cellVec, if_pos (lt_of_lt_of_le j.isLt h), if_pos j.isLt]

/-- The interpolating states are unit vectors: every factor is (library
`norm_prodV`). -/
theorem norm_plusAt (σ : ℕ) : ‖plusAt n σ‖ = 1 := by
  rw [plusAt, norm_prodV (QubitD n) (W := (univ : Finset (QubitL n))) (cellVec n σ)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [cellVec]
  split <;> simp

/-! ## §3. The one real computation: one Hadamard advances the interpolant -/

/-- **The computation**: the Hadamard on the cell `σ` advances the
interpolating state one step, `∣φ_σ⟩ ↦ ∣φ_{σ+1}⟩`. This is the library one-site
bridge `gateAt_prodV` (CoqQ `tentf_tuple_apply` under `lift_lf`) plus the
one-line check that updating the `σ`-th factor of `cellVec σ` gives
`cellVec (σ+1)`. -/
theorem K_plusAt {σ : ℕ} (hσ : σ < n) : K n σ (plusAt n σ) = plusAt n (σ + 1) := by
  have hb := gateAt_prodV (QubitL n) (cell n σ) H (cellVec n σ)
  refine hb.trans (prodV_congr (QubitD n) fun j _ => ?_)
  rcases eq_or_ne j (cell n σ) with rfl | hj
  · have h0 : cellVec n σ (cell n σ) = q0 := by simp [cellVec, cell_val n hσ]
    rw [Function.update_self, h0, H_q0]
    simp [cellVec, cell_val n hσ]
  · have hne : (j : ℕ) ≠ σ := fun hv => hj (Fin.ext (hv.trans (cell_val n hσ).symm))
    rw [Function.update_of_ne hj]
    simp only [cellVec,
      show ((j : ℕ) < σ + 1) = ((j : ℕ) < σ) by simp only [eq_iff_iff]; omega]

/-! ## §4. The assertions, the loop invariant, and the derivation -/

/-- The precondition "the world is in `⊗ᵢ ∣0⟩`" — the library assertion. -/
noncomputable def P0 : Assn ℕ (QubitD n) := allZerosA (QubitL n) ℕ

omit [NeZero n] in
@[simp] theorem P0_op (σ : ℕ) : (P0 n).op σ = outerLM (allZeros n) (allZeros n) := rfl

/-- The postcondition "the world is in `⊗ᵢ ∣+⟩`" — the library assertion. -/
noncomputable def Pplus : Assn ℕ (QubitD n) := allPlusA (QubitL n) ℕ

@[simp] theorem Pplus_op (σ : ℕ) : (Pplus n).op σ = outerLM (allPlus n) (allPlus n) := rfl


end

/-! Both headline theorems are axiom-clean:
`[propext, Classical.choice, Quot.sound]`. -/

/-! ## §5. The sub-register-generic form (the derivation QPE consumes)

The whole-register instance is CoqQ's `RS_ParaHadamard_tuple0` on the standard
`n`-qubit world. A larger circuit reuses it **as a subroutine**: the same
counted Hadamard loop runs over the `n` cells a register `r : Reg L n` names
inside a bigger all-qubit world `L`, every unnamed cell carrying an arbitrary
unit frame factor `g` — the `{P} S {Q} ⊢ {P ⊗ R} S {Q ⊗ R}` shape of the
frame reuse (CoqQ `RV_Frame` / `QFT_sub_cast`: the recast is the reindexing
`r`), realised by generalising the derivation itself over the placement. The
loop is discharged by ONE `TotDerivable.countedWhile` call — printed
constructors only — along the interpolating family `phFamOn`, the
sub-register reading of `plusAt`. `Qhl/Examples/QPETriple.lean` consumes
`phDerivOn` at the counting register of the `(n+1)`-qubit world, the
eigenstate cell as the frame; the identity placement gives back the flagship
triple (the closing `example`). -/

section Generic

variable {L : Type*} [Fintype L] [DecidableEq L] {σT : Type*}
variable (n : ℕ) [NeZero n] (r : Reg L n)

/-- The interpolating family at the placement `r`: the first `m` named cells
already Hadamarded, the remaining named cells still `∣0⟩`, the frame `g`
untouched on every unnamed cell — `plusAt`, read on a sub-register. -/
noncomputable def phFamOn (g : L → 𝕢) (m : ℕ) : L → 𝕢 := fun i =>
  if h : i ∈ r.sig then
    (if ((r.equivSig.symm ⟨i, h⟩ : Fin n) : ℕ) < m then qplus else q0)
  else g i

/-- The family read at a named cell: the `j`-th cell of the placement. -/
theorem phFamOn_reg (g : L → 𝕢) (m : ℕ) (j : Fin n) :
    phFamOn n r g m (r j) = if (j : ℕ) < m then qplus else q0 := by
  have hmem : r j ∈ r.sig := r.apply_mem_sig j
  have hidx : r.equivSig.symm ⟨r j, hmem⟩ = j := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (r.coe_equivSig j).symm
  simp only [phFamOn]
  rw [dif_pos hmem, hidx]

/-- The family off the placement: the frame factor. -/
theorem phFamOn_off (g : L → 𝕢) (m : ℕ) {i : L} (h : i ∉ r.sig) :
    phFamOn n r g m i = g i := by
  simp only [phFamOn]
  rw [dif_neg h]

/-- Every factor is a unit vector (the frame factors by hypothesis). -/
theorem norm_phFamOn (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1) (m : ℕ) (i : L) :
    ‖phFamOn n r g m i‖ = 1 := by
  simp only [phFamOn]
  split
  · split
    · exact norm_qplus
    · exact norm_q0
  · exact hg i

/-- Entry: no named cell is Hadamarded yet. -/
theorem phFamOn_zero (g : L → 𝕢) :
    phFamOn n r g 0 = fun i => if i ∈ r.sig then q0 else g i := by
  funext i
  simp only [phFamOn]
  by_cases h : i ∈ r.sig
  · rw [dif_pos h, if_neg (Nat.not_lt_zero _), if_pos h]
  · rw [dif_neg h, if_neg h]

/-- Exit: every named cell is Hadamarded. -/
theorem phFamOn_full (g : L → 𝕢) :
    phFamOn n r g n = fun i => if i ∈ r.sig then qplus else g i := by
  funext i
  simp only [phFamOn]
  by_cases h : i ∈ r.sig
  · rw [dif_pos h, if_pos (r.equivSig.symm ⟨i, h⟩).isLt, if_pos h]
  · rw [dif_neg h, if_neg h]

/-- The touched cell still carries `∣0⟩`. -/
theorem phFamOn_ctrl (g : L → 𝕢) {k : ℕ} (hk : k < n) :
    phFamOn n r g k (r (cell n k)) = q0 := by
  rw [phFamOn_reg n r g k (cell n k), cell_val n hk, if_neg (lt_irrefl k)]

/-- One Hadamard advances the family — `K_plusAt`, read on a sub-register. -/
theorem phFamOn_step (g : L → 𝕢) {k : ℕ} (hk : k < n) :
    Function.update (phFamOn n r g k) (r (cell n k)) qplus
      = phFamOn n r g (k + 1) := by
  funext i
  by_cases hik : i = r (cell n k)
  · rw [hik, Function.update_self, phFamOn_reg n r g (k + 1) (cell n k), cell_val n hk,
      if_pos (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hik]
    by_cases hmem : i ∈ r.sig
    · obtain ⟨j₀, rfl⟩ := Reg.mem_sig.mp hmem
      have hjk : (j₀ : ℕ) ≠ k := fun hc =>
        hik (congrArg r (Fin.ext (hc.trans (cell_val n hk).symm)))
      simp only [phFamOn_reg n r g,
        show ((j₀ : ℕ) < k + 1) = ((j₀ : ℕ) < k) from by
          simp only [eq_iff_iff]; omega]
    · rw [phFamOn_off n r g k hmem, phFamOn_off n r g (k + 1) hmem]

variable (c : CounterLens σT)

/-- The register expression of the generic loop: the store-read counted cell,
placed by `r` (the paper's `q̄(t̄)`). -/
def phRegOn : RegExpr σT L 1 := fun σ => (Reg.single (r (cell n (c.get σ)))).toFun

/-- The Hadamard on the store-read placed cell. -/
noncomputable def phGateOn (σ : σT) :
    UnitaryOp (TSpace (QubitCells L) (phRegOn n r c σ)) :=
  singleGate (QubitCells L) (r (cell n (c.get σ))) H

/-- The generic counted parallel-Hadamard loop at the placement `r`:
`cnt := 0 ; while cnt < n do q[r (cell cnt)] *= H ; cnt := cnt + 1 od`. -/
noncomputable def phProgOn : Prog σT (QubitCells L) :=
  countedProg c (fun _ => n) (.unitary 1 (phRegOn n r c) (phGateOn n r c))

end Generic

end Qhl.ParallelHadamardTriple

namespace Qhl.ParallelHadamardSource
open Finset
open ParallelHadamardTriple

variable {L : Type*} [Fintype L] [DecidableEq L] {σT : Type*}

/-- A placed PH assertion retains every local state as a tensor child. -/
noncomputable abbrev phFormula (n : ℕ) [NeZero n] (r : Reg L n)
    (g : L → 𝕢) (k : σT → ℕ)
    (φ : Syntax.ClassicalFormula σT (QubitCells L)) :
    Syntax.AssertionFormula σT (QubitCells L) :=
  ⟨φ, fun _ => univ, Syntax.ambientProductFormula (fun s => phFamOn n r g (k s))⟩

theorem phFormula_defined (n : ℕ) [NeZero n] (r : Reg L n)
    (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1) (k : σT → ℕ)
    (φ : Syntax.ClassicalFormula σT (QubitCells L)) (s : σT) :
    (phFormula n r g k φ).quantum.Defined s :=
  Syntax.defined_ambientProductFormula _ (fun s => norm_phFamOn n r g hg (k s)) s

theorem phFormula_eval (n : ℕ) [NeZero n] (r : Reg L n)
    (g : L → 𝕢) (k : σT → ℕ)
    (φ : Syntax.ClassicalFormula σT (QubitCells L)) (s : σT) :
    (phFormula n r g k φ).quantum.eval s =
      outerLM (prodV (QubitCells L) (phFamOn n r g (k s)))
        (prodV (QubitCells L) (phFamOn n r g (k s))) :=
  Syntax.eval_ambientProductFormula _ s

/-- The formula proof uses the product invariant in the local gate step and
the counted-loop rule. The mathematical step is still `phFamOn_step`. -/
theorem phFormulaDerivOnWith (n : ℕ) [NeZero n] (r : Reg L n) (c : CounterLens σT)
    (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1)
    (φ : Syntax.ClassicalFormula σT (QubitCells L))
    (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s) :
    TotDerivable (phFormula n r g (fun _ => 0) φ).toSource
      (phProgOn n r c)
      (phFormula n r g (fun _ => n)
        (.and φ (.relation "counter = bound" (fun k : ULift ℕ => k.down = n)
          (.parameter "counter" (fun s => ⟨c.get s⟩))))).toSource := by
  apply Syntax.QuantumPredicate.countedClosed
    (hF := fun k => phFormula_defined n r g hg k φ)
    c n φ (fun k => (phFormula n r g k φ).quantum)
    (fun k s v => by simp only [Syntax.eval_ambientProductFormula])
    (.unitary 1 (phRegOn n r c) (phGateOn n r c)) hφ ?_ (by trivial)
  apply Syntax.productUnitary (phRegOn n r c) (phGateOn n r c)
    (φ := .and φ (Syntax.ClassicalFormula.counterBelow c (fun _ => n)))
    (fun s => norm_phFamOn n r g hg (c.get s+1))
  intro s hs
  simp only [Syntax.ClassicalFormula.counterBelow, Syntax.ClassicalFormula.eval,
    Syntax.ClassicalTerm.eval] at hs
  refine ⟨(Reg.single (r (cell n (c.get s)))).inj, ?_⟩
  change regLift (D := QubitCells L) (Reg.single (r (cell n (c.get s))))
    (singleGate (QubitCells L) (r (cell n (c.get s))) H)
    (prodV (QubitCells L) (phFamOn n r g (c.get s))) = _
  rw [regLift_singleGate_prodV, phFamOn_ctrl n r g hs.2,
    H_q0, phFamOn_step n r g hs.2]

/-- Existing callers retain the identical semantic endpoints, interpreted from
the formula-based program proof. -/
theorem phDerivOnWith (n : ℕ) [NeZero n] (r : Reg L n) (c : CounterLens σT)
    (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1)
    (φ : σT → Prop) (hφ : ∀ s k, φ (c.set s k) ↔ φ s) :
    TotDerivable (σT := σT)
      (CQAssertion.ofAssn
        (prodA (QubitCells L) (phFamOn n r g 0) (norm_phFamOn n r g hg 0)) φ)
      (phProgOn n r c)
      (CQAssertion.ofAssn
        (prodA (QubitCells L) (phFamOn n r g n) (norm_phFamOn n r g hg n))
        (fun s => φ s ∧ c.get s = n)) := by
  let f : Syntax.ClassicalFormula σT (QubitCells L) :=
    .relation "preserved condition" φ (.parameter "state" id)
  have h := phFormulaDerivOnWith n r c g hg f hφ
  change TotDerivable ((phFormula n r g (fun _ => 0) f).quantum.toSource φ) _
    ((phFormula n r g (fun _ => n) _).quantum.toSource (fun s => φ s ∧ c.get s = n)) at h
  rw [Syntax.QuantumPredicate.toSource_eq_of_eval _ (phFormula_defined n r g hg _ _)
    (prodA (QubitCells L) (phFamOn n r g 0) (norm_phFamOn n r g hg 0))
    (phFormula_eval n r g _ _),
    Syntax.QuantumPredicate.toSource_eq_of_eval _ (phFormula_defined n r g hg _ _)
      (prodA (QubitCells L) (phFamOn n r g n) (norm_phFamOn n r g hg n))
      (phFormula_eval n r g _ _)] at h
  exact h

/-- The true-classical specialization uses the same formula derivation. -/
theorem phDerivOn (n : ℕ) [NeZero n] (r : Reg L n) (c : CounterLens σT)
    (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1) :
    TotDerivable (σT := σT)
      (CQAssertion.ofAssn
        (prodA (QubitCells L) (phFamOn n r g 0) (norm_phFamOn n r g hg 0))
        (fun _ => True))
      (phProgOn n r c)
      (CQAssertion.ofAssn
        (prodA (QubitCells L) (phFamOn n r g n) (norm_phFamOn n r g hg n))
        (fun s => c.get s = n)) := by
  simpa only [true_and] using phDerivOnWith n r c g hg (fun _ => True) (fun _ _ => Iff.rfl)



/-- The original whole-register program and its original True/projector endpoints. -/
theorem phDeriv (n : ℕ) [NeZero n] : TotDerivable
    (CQAssertion.ofAssn (P0 n) (fun _ => True)) (phProg n)
    (CQAssertion.ofAssn (Pplus n) (fun _ => True)) := by
  let r : Reg (QubitL n) n := ⟨fun i => i, fun _ _ h => h⟩
  have h0 : phFamOn n r (fun _ => q0) 0 = fun _ : QubitL n => q0 := by
    funext i
    simp only [phFamOn]
    split
    · rw [if_neg (Nat.not_lt_zero _)]
    · rfl
  have h1 : phFamOn n r (fun _ => q0) n = fun _ : QubitL n => qplus := by
    funext i
    simp only [phFamOn]
    rw [dif_pos (Reg.mem_sig.mpr ⟨i, rfl⟩), if_pos (Fin.isLt _)]
  refine TotDerivable.conseq ?_
    (phDerivOn n r CounterLens.nat (fun _ => q0) (fun _ => norm_q0)) ?_
  · apply CQAssertion.entails_ofAssn
    · intro _ _; trivial
    · intro σ _
      apply le_of_eq
      rw [P0_op, prodA_op, h0, allZeros, allZerosOn]
  · apply CQAssertion.entails_ofAssn
    · intro _ _; trivial
    · intro σ _
      apply le_of_eq
      rw [prodA_op, Pplus_op, h1, allPlus, allPlusOn]


/-- Compatibility with the exact pre-existing semantic triple, through source soundness. -/
theorem phValid (n : ℕ) [NeZero n] : validTot (P0 n) (phProg n) (Pplus n) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (phDeriv n).sound

/-- The generic source derivation interprets to the existing counter-masked triple. -/
theorem phValidOn (n : ℕ) [NeZero n] (r : Reg L n) (c : CounterLens σT)
    (g : L → 𝕢) (hg : ∀ i, ‖g i‖ = 1) :
    validTot
      (prodA (QubitCells L) (phFamOn n r g 0) (norm_phFamOn n r g hg 0))
      (phProgOn n r c)
      ((prodA (QubitCells L) (phFamOn n r g n) (norm_phFamOn n r g hg n)).mask
        fun σ => c.get σ = n) := by
  have h := (phDerivOn n r c g hg).sound
  rw [CQAssertion.toAssn_ofAssn_true] at h
  simpa only [CQAssertion.toAssn_ofAssn] using h

end Qhl.ParallelHadamardSource

/-- The original semantic endpoint, obtained from the source derivation. -/
theorem Qhl.ParallelHadamardTriple.phValid (n : ℕ) [NeZero n] :
    Qhl.validTot (Qhl.ParallelHadamardTriple.P0 n)
      (Qhl.ParallelHadamardTriple.phProg n) (Qhl.ParallelHadamardTriple.Pplus n) :=
  Qhl.ParallelHadamardSource.phValid n

#print axioms Qhl.ParallelHadamardSource.phDerivOn
#print axioms Qhl.ParallelHadamardSource.phDerivOnWith
#print axioms Qhl.ParallelHadamardSource.phDeriv
