import Qhl.Logic.Syntax.ProductFrame
import Qhl.Logic.Source.QuantumInstantiation
import Qhl.Logic.Source.ReadOnly
import Qhl.Logic.Source.CountedStateChain
import Qhl.Logic.ProductStateFam
import Qhl.Examples.ParallelHadamardTriple
import Qhl.Examples.InverseQFTTriple
import Qhl.Logic.CountedProdChain
import Qhl.Logic.SubroutineState
import Mathlib.Data.Nat.Pairing
import Qhl.Logic.Soundness
import Qhl.Gate.ControlledU
import Qhl.Register.Fourier

/-! # The quantum phase estimation triple (exact case)

CoqQ's phase-estimation case study (`src/example/coqq_paper/example.v:980-1035`,
`RS_QPE_exact`) in `Qhl⁺_tot`, rendered as the standard **multi-qubit binary
QPE** on the `(n+1)`-qubit world: cells `0..n-1` (`Fin.castSucc k`) are the
counting register, cell `n` (`Fin.last n`) is the target qubit carrying an
eigenstate `ψ` of the single-qubit gate `U`, `U ψ = e^{2πiθ} ψ`. In the exact
case `θ = natVal x / 2^n` (CoqQ's hypothesis `a%:R = theta * n.+1%:R`), for
every width `n ≥ 1`, **every** bit vector `x`, every `U` and every unit
eigenstate `ψ`:

```
⊨ₜ { ∣0⟩^n ⊗ ∣ψ⟩ }  qpeCir n U  { ∣x⟩ ⊗ ∣ψ⟩ }.
```

**The loops are genuine `while` loops.** The printed system of the Qhl⁺ paper
has no `for` rule, so both bounded loops of QPE are the counted `qWhile⁺` loop
`cnt := 0 ; while cnt < n do BODY ; cnt := cnt + 1 od` over the store `σT = ℕ`
(`CounterLens.nat`), discharged through the packaged rule
`TotDerivable.countedStateChain` (`Qhl/Logic/Source/CountedStateChain.lean`) — built from
the printed constructors only: (Ax-Ass), (R-Seq), (R-Conseq), **(R-Loop-tot)**
with ranking function `t σ = n - cnt`.

**The subroutines are LITERALLY reused** (the charter's §Subroutine REUSE):

* **Stage 1 is the imported parallel-Hadamard triple.** `phCtrl n` is the
  generic loop `ParallelHadamardTriple.phProgOn` at the counting register
  `ctrlReg n`, and its stage triple `phDeriv` is discharged by the **proved
  derivation `ParallelHadamardSource.phDerivOn`**
  (`Qhl/Examples/ParallelHadamardTriple.lean` §5) at that placement — the
  eigenstate cell riding through as the frame — plus two (R-Conseq) endpoint
  recasts (`mem_sig_ctrlReg`). No Hadamard-loop content is derived here.
* **Stage 2** (the kickback, whose passes share the target wire) is one
  `TotDerivable.countedStateChain` call along the library invariant `qpeKickFam`;
  each pass is one two-cell rung (`TotDerivable.countedRung_pair_fam`) whose action
  facts are the phase kickback `control_pow_vpair_phaseKet`
  (`Qhl/Gate/ControlledU.lean`) and the exact-case arithmetic `phaseKet_kick`
  (`Qhl/Register/Fourier.lean` §11).
* **Stage 3 reuses the inverse-QFT source specification.** The proved IQFT
  triple is transported through `Nat.pair` and `Nat.unpair` and instantiated
  on the control register. The target eigenstate is retained by the derived
  constant quantum Frame rule. The program still contains the inverse-QFT
  circuit's counted `while` loops and elementary gates.

| here | CoqQ (`example.v`) |
|---|---|
| `phCtrl` | `[ut x := 'Hn]` (`:1003`) — uniform superposition on the counting register |
| `kickCir` | `[ut (x,y) := Uf]`, `Uf = Multiplexer (U ^+ i)` (`:997-1004`) |
| `iqftCtrl` | `[ut x := IQFT]` (`:1005`) |
| `qpeCir` | `QPE` (`:1001`) |
| `hU` | `eigU` (`:984`) + exactness (`:1030`) |
| `qpeDeriv`/`qpeValid` | `RS_QPE_exact` (`:1029`) |

CoqQ opens with the initialisation `[it x := 0]`; here the all-zeros counting
register is part of the precondition instead — the same non-vacuous input
state. Two outer stages followed by the inverse-QFT circuit, **no example-level
induction**. Soundness is wired by `qpeValid`; both endpoint assertions are
projector effects `∣·⟩⟨·∣` over the density-matrix semantics, store-constant
over `σT = ℕ`, so the triple holds at an arbitrary initial counter value (each
loop initialises its own counter).
-/

namespace Qhl.QPETriple

open Finset

/-! ## §1. The registers of the `(n+1)`-qubit world -/

/-- The counting cells lie strictly below the target. -/
theorem castSucc_ne_last {n : ℕ} (k : Fin n) : k.castSucc ≠ Fin.last n :=
  Fin.ne_of_lt (Fin.castSucc_lt_last k)

/-- The **counting register**: cells `0..n-1` of the `(n+1)`-qubit world, in
order. CoqQ's control register `x` of `'QReg['I_n * T]` (`example.v:987`). -/
noncomputable def ctrlReg (n : ℕ) : Reg (QubitL (n + 1)) n :=
  ⟨Fin.castSucc, Fin.castSucc_injective n⟩

/-- A cell lies in the counting register iff its index is below `n`. -/
theorem mem_sig_ctrlReg {n : ℕ} {i : Fin (n + 1)} :
    i ∈ (ctrlReg n).sig ↔ (i : ℕ) < n := by
  rw [Reg.mem_sig]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨(i : ℕ), h⟩, Fin.ext rfl⟩

/-- The full register of the IQFT's own `n`-qubit world (as in
`Qhl/Examples/InverseQFTTriple.lean`). -/
noncomputable def fullRegN (n : ℕ) : Reg (QubitL n) n := Reg.ofEquiv (Equiv.refl (Fin n))

/-- Operator form retained for the legacy approximate-QPE examples. The exact
QPE circuit below instead reuses `iqftRevCir` and its Hoare derivation.
**The inverse QFT as a gate of the counting block**: `iqftOp n` (§10, CoqQ
`IQFT`) through `Reg.fullGate` — the tuple space of `ctrlReg n` **is**
definitionally that of the full `n`-qubit register, so no cast is needed. -/
noncomputable def iqftGate (n : ℕ) : UnitaryOp (TSpace (QubitD (n + 1)) (ctrlReg n).toFun) :=
  (fullRegN n).fullGate (QubitD n) (Reg.sig_ofEquiv _) (iqftOp n)

/-- Placement of the IQFT's qubits on the counting register. -/
def ctrlEmb (n : ℕ) : QubitL n ↪ QubitL (n + 1) :=
  ⟨Fin.castSucc, Fin.castSucc_injective n⟩

/-- Encode the IQFT's two local counters in QPE's natural-number store. -/
def iqftStore : StoreLens ℕ (ℕ × ℕ) where
  get := Nat.unpair
  put := fun _ s => Nat.pair s.1 s.2

/-! ## §2. The store-read counting cell (the library `cell`, `castSucc`-ed) -/

/-- The cell the loops touch: the `cell n σ`-th counting cell of the
`(n+1)`-qubit world; the target `Fin.last n` is never named by either loop. -/
def qpeCell (n : ℕ) [NeZero n] (σ : ℕ) : Fin (n + 1) := (cell n σ).castSucc

/-- The loops never name the target cell. -/
theorem qpeCell_ne_last (n : ℕ) [NeZero n] (σ : ℕ) : qpeCell n σ ≠ Fin.last n :=
  castSucc_ne_last (cell n σ)

/-- Below the loop bound the store-read cell is the `σ`-th counting cell. -/
theorem qpeCell_of_lt (n : ℕ) [NeZero n] {σ : ℕ} (hσ : σ < n) :
    qpeCell n σ = (⟨σ, hσ⟩ : Fin n).castSucc :=
  congrArg Fin.castSucc (cell_eq_mk n hσ)

/-! ## §3. The programs (CoqQ `QPE`, `example.v:1001-1005`) -/

/-- The preparation body's register expression: the store-read counting cell. -/
def phRegE (n : ℕ) [NeZero n] : RegExpr ℕ (QubitL (n + 1)) 1 :=
  fun σ => (Reg.single (qpeCell n σ)).toFun

/-- The Hadamard on the store-read counting cell. -/
noncomputable def phGate (n : ℕ) [NeZero n] (σ : ℕ) :
    UnitaryOp (TSpace (QubitD (n + 1)) (phRegE n σ)) :=
  singleGate (QubitD (n + 1)) (qpeCell n σ) H

/-- **The uniform-superposition stage** — CoqQ `[ut x := 'Hn]` (`:1003`): the
counted loop `cnt := 0 ; while cnt < n do q[cnt] *= H ; cnt := cnt + 1 od`. -/
noncomputable def phCtrl (n : ℕ) [NeZero n] : Prog ℕ (QubitD (n + 1)) :=
  countedProg CounterLens.nat (fun _ => n) (.unitary 1 (phRegE n) (phGate n))

/-- The kickback body's register expression: the store-read counting cell
(control) paired with the target (eigenstate). -/
def kickRegE (n : ℕ) [NeZero n] : RegExpr ℕ (QubitL (n + 1)) 2 :=
  fun σ => (Reg.pair (qpeCell n σ) (Fin.last n) (qpeCell_ne_last n σ)).toFun

/-- The controlled power `U^{2^{n-1-cnt}}` on that pair; big-endian: bit `k`
has weight `2^{n-1-k}`. -/
noncomputable def kickGate (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) (σ : ℕ) :
    UnitaryOp (TSpace (QubitD (n + 1)) (kickRegE n σ)) :=
  pairGate (qpeCell n σ) (Fin.last n) (qpeCell_ne_last n σ) (control (U ^ 2 ^ (n - 1 - σ)))

/-- **The phase-kickback stage** — CoqQ `[ut (x,y) := Uf]`,
`Uf = Multiplexer (fun i => U ^+ i)` (`:997-1004`): the counted `while` loop of
the controlled powers. The passes **share the target wire**, so the loop
invariant is the sequential family `qpeKickFam`. -/
noncomputable def kickCir (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) : Prog ℕ (QubitD (n + 1)) :=
  countedProg CounterLens.nat (fun _ => n) (.unitary 2 (kickRegE n) (kickGate n U))

/-- The readout stage runs the verified inverse-QFT circuit on the counting
register, with its two counters encoded in the natural-number store. -/
noncomputable def iqftCtrl (n : ℕ) [NeZero n] : Prog ℕ (QubitD (n + 1)) :=
  ((InverseQFTTriple.iqftRevCir n).mapStore iqftStore).onReg (ctrlEmb n)

/-- **CoqQ `QPE`** (`example.v:1001`): uniform superposition, kickback, inverse
QFT. The first two stages and the inverse-QFT circuit use counted `while`
loops; no measurement. -/
noncomputable def qpeCir (n : ℕ) [NeZero n] (U : UnitaryOp 𝕢) : Prog ℕ (QubitD (n + 1)) :=
  (phCtrl n).seq ((kickCir n U).seq (iqftCtrl n))

/-! ## §4. The stage triples -/

section Triple

variable (n : ℕ) [NeZero n] (x : Fin n → Bool) (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)

/- The exact-case eigenstate hypothesis: `U ψ = e^{2πi·(natVal x/2^n)} ψ` —
CoqQ `eigU` (`example.v:984`) at the exactness `a%:R = theta * n.+1%:R`
(`:1030`). -/
variable (hU : (U : 𝕢 →ₗ[ℂ] 𝕢) ψ
    = Complex.exp (((2 * Real.pi * ((natVal x : ℝ) / 2 ^ n) : ℝ) : ℂ) * Complex.I) • ψ)

/-! ## §5. The QPE triple (CoqQ `RS_QPE_exact`) -/

omit [NeZero n] in
/-- **Non-vacuity of the readout**: on every counting wire the postcondition is
literally the basis ket of the bit of `x` — the measurement-free readout of the
phase (library `qpeOutFam_castSucc`). -/
theorem qpeOut_readout (j : Fin n) : qpeOutFam n x ψ j.castSucc = qbit (x j) :=
  qpeOutFam_castSucc n x ψ j

end Triple

/-- **Non-vacuity of the postcondition, closed form**: when the eigenstate is
itself a basis ket, the postcondition is the full computational basis state
(CoqQ `t2tv_tuple`), hence in particular a nonzero effect; together with
`norm_prodV_eq_one` at the precondition the triple is genuine in both
directions. -/
theorem prodV_qpeOutFam_eq_deltav (n : ℕ) (x : Fin n → Bool) (b : Bool) :
    prodV (QubitD (n + 1)) (W := (univ : Finset (QubitL (n + 1))))
        (qpeOutFam n x (qbit b))
      = deltav (QubitD (n + 1))
          (fun i : ↥(univ : Finset (QubitL (n + 1))) =>
            if h : ((i : QubitL (n + 1)) : ℕ) < n then x ⟨_, h⟩ else b) := by
  have h : qpeOutFam n x (qbit b)
      = fun i : Fin (n + 1) =>
          EuclideanSpace.single (if h : (i : ℕ) < n then x ⟨(i : ℕ), h⟩ else b) 1 := by
    funext i
    by_cases h : (i : ℕ) < n
    · rw [qpeOutFam, dif_pos h, dif_pos h]
      rfl
    · rw [qpeOutFam, dif_neg h, dif_neg h]
      rfl
  rw [h]
  exact prodV_single (QubitD (n + 1)) _

end Qhl.QPETriple

namespace Qhl.InverseQFTPlacedSource
open Finset QPETriple
namespace Literal
open QFTTriple InverseQFTTriple
variable (n : ℕ) [NeZero n] (x : Fin n → Bool)
variable (R : EndM (QubitD (n + 1)) (univ \ embRange (ctrlEmb n))) (hR : IsEffect R)

/-- The literal mapped inverse circuit at framed product-state endpoints. -/
theorem iqftProdDeriv :
    TotDerivable
      (CQAssertion.ofAssn
        ((prodA (σT := ℕ) (QubitD n)
          (fun i => phaseKet (qftAngle x (n - 1 - (i : ℕ))))
          (fun _ => norm_phaseKet _)).embFrame (emb := ctrlEmb n) R hR) (fun _ => True))
      (QPETriple.iqftCtrl n)
      (CQAssertion.ofAssn
        ((prodA (σT := ℕ) (QubitD n) (fun i => qbit (x i))
          (fun _ => norm_qbit _)).embFrame (emb := ctrlEmb n) R hR) (fun _ => True)) := by
  have h := (InverseQFTSource.iqftProdDeriv n x).mapStore_pull
    QPETriple.iqftStore (fun _ s => Nat.unpair_pair s.1 s.2)
    (fun s => Nat.pair_unpair s) (fun _ _ _ => rfl)
  change TotDerivable
    (CQAssertion.ofAssn (prodA (σT := ℕ) (QubitD n)
      (fun i => phaseKet (qftAngle x (n - 1 - (i : ℕ))))
      (fun _ => norm_phaseKet _)) (fun _ => True))
    ((InverseQFTTriple.iqftRevCir n).mapStore QPETriple.iqftStore)
    (CQAssertion.ofAssn (prodA (σT := ℕ) (QubitD n) (fun i => qbit (x i))
      (fun _ => norm_qbit _)) (fun _ => True)) at h
  exact TotDerivable.onRegFrame (ctrlEmb n) h R hR
end Literal
end Qhl.InverseQFTPlacedSource

namespace Qhl.QPESource
open Finset QPETriple
open scoped ComplexInnerProductSpace ComplexOrder
variable (n : ℕ) [NeZero n] (x : Fin n → Bool) (U : UnitaryOp 𝕢)
variable (ψ : 𝕢) (hψ : ‖ψ‖ = 1)
variable (hU : (U : 𝕢 →ₗ[ℂ] 𝕢) ψ =
  Complex.exp (((2 * Real.pi * ((natVal x : ℝ) / 2 ^ n) : ℝ) : ℂ) * Complex.I) • ψ)

open Syntax

noncomputable abbrev initialAssertion (φ : ClassicalFormula ℕ (QubitD (n+1))) :
    AssertionFormula ℕ (QubitD (n+1)) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun _ : ℕ => qpeInitFam n ψ)⟩
noncomputable abbrev plusAssertion (φ : ClassicalFormula ℕ (QubitD (n+1))) :
    AssertionFormula ℕ (QubitD (n+1)) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun _ : ℕ => qpePlusFam n ψ)⟩
noncomputable abbrev phasedAssertion (φ : ClassicalFormula ℕ (QubitD (n+1))) :
    AssertionFormula ℕ (QubitD (n+1)) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun _ : ℕ => qpePhasedFam n x ψ)⟩
noncomputable abbrev outputAssertion (φ : ClassicalFormula ℕ (QubitD (n+1))) :
    AssertionFormula ℕ (QubitD (n+1)) :=
  ⟨φ, fun _ => univ, ambientProductFormula (fun _ : ℕ => qpeOutFam n x ψ)⟩

def counterDone : ClassicalFormula ℕ (QubitD (n+1)) :=
  .relation "counter = width" (fun k : ℕ => k = n) (.parameter "counter" id)

include hψ in
theorem phFormulaDeriv :
    TotDerivable (initialAssertion n ψ .truth).toSource (phCtrl n)
      (plusAssertion n ψ (counterDone n)).toSource := by
  have h0 : qpeInitFam n ψ
      = ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) 0 := by
    rw [ParallelHadamardTriple.phFamOn_zero]
    funext i
    by_cases h : (i : ℕ) < n
    · rw [if_pos (mem_sig_ctrlReg.mpr h)]
      simp only [qpeInitFam]
      rw [if_pos h]
    · rw [if_neg fun hc => h (mem_sig_ctrlReg.mp hc)]
      simp only [qpeInitFam]
      rw [if_neg h]
  have h1 : ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) n
      = qpePlusFam n ψ := by
    rw [ParallelHadamardTriple.phFamOn_full]
    funext i
    by_cases h : (i : ℕ) < n
    · rw [if_pos (mem_sig_ctrlReg.mpr h)]
      simp only [qpePlusFam]
      rw [if_pos h]
    · rw [if_neg fun hc => h (mem_sig_ctrlReg.mp hc)]
      simp only [qpePlusFam]
      rw [if_neg h]
  refine .conseqDomain ?_
    (ParallelHadamardSource.phFormulaDerivOnWith n (ctrlReg n) CounterLens.nat
      (fun _ => ψ) (fun _ => hψ) .truth (fun _ _ => Iff.rfl)) ?_
  · apply productConsequence (D := QubitD (n+1))
      (fun _ : ℕ => qpeInitFam n ψ)
      (fun _ : ℕ => ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) 0)
      (fun _ => ParallelHadamardTriple.norm_phFamOn n (ctrlReg n) (fun _ => ψ) (fun _ => hψ) 0)
      _ _ (fun _ h => h)
    exact fun _ _ => congrArg (prodV (QubitD (n+1)) (W := univ)) h0
  · apply productConsequence (D := QubitD (n+1))
      (fun _ : ℕ => ParallelHadamardTriple.phFamOn n (ctrlReg n) (fun _ => ψ) n)
      (fun _ : ℕ => qpePlusFam n ψ) (fun _ => norm_qpePlusFam n ψ hψ)
      _ _ (fun _ h => h.2)
    exact fun _ _ => congrArg (prodV (QubitD (n+1)) (W := univ)) h1

include hψ hU in
theorem kickFormulaDeriv :
    TotDerivable (plusAssertion n ψ .truth).toSource (kickCir n U)
      (phasedAssertion n x ψ (counterDone n)).toSource := by
  refine .conseqDomain ?_
    (QuantumPredicate.countedClosedVar CounterLens.nat (fun _ => n) .truth
      (fun k => ambientProductFormula (fun s : ℕ => qpeKickFam n x ψ (k s)))
      (fun k => defined_ambientProductFormula _ (fun s => norm_qpeKickFam n x ψ hψ (k s)))
      (fun _ _ => by simp only [eval_ambientProductFormula])
      (fun _ _ _ => by simp only [eval_ambientProductFormula])
      (.unitary 2 (kickRegE n) (kickGate n U))
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) ?_ (by trivial)) ?_
  · exact productConsequence (D := QubitD (n+1))
      (fun _ : ℕ => qpePlusFam n ψ) (fun _ : ℕ => qpeKickFam n x ψ 0)
      (fun _ => norm_qpeKickFam n x ψ hψ 0) _ _ (fun _ h => h)
      (fun _ _ => congrArg _ (qpeKickFam_zero n x ψ).symm)
  · exact productPair (kickRegE n) (kickGate n U)
      (φ := .and .truth (ClassicalFormula.counterBelow CounterLens.nat (fun _ => n)))
      (qpeCell n) (fun _ => Fin.last n) (fun σ _ => qpeCell_ne_last n σ)
      (fun σ => control (U ^ 2 ^ (n - 1 - σ)))
      (fun σ => norm_qpeKickFam n x ψ hψ (σ+1))
      (fun σ _ => ⟨(Reg.pair _ _ (qpeCell_ne_last n σ)).inj, rfl⟩)
      (fun σ hσ => by
        have hk : σ < n := hσ.2
        refine ⟨phaseKet (qftAngle x (n - 1 - σ)), ψ, ?_, ?_⟩
        · have hctrl : qpeKickFam n x ψ σ (qpeCell n σ) = qplus := by
            rw [qpeCell_of_lt n hk]
            exact qpeKickFam_ctrl n x ψ ⟨σ, hk⟩
          simp only [CounterLens.nat] at *
          rw [hctrl, qpeKickFam_last n x ψ σ, ← phaseKet_zero,
            control_pow_vpair_phaseKet U hU (2 ^ (n - 1 - σ)) 0, zero_add,
            phaseKet_kick n x (show n - 1 - σ < n by omega)]
        · rw [qpeCell_of_lt n hk]
          exact qpeKickFam_step n x ψ ⟨σ, hk⟩)
  · exact productConsequence (D := QubitD (n+1))
      (fun _ : ℕ => qpeKickFam n x ψ n) (fun _ : ℕ => qpePhasedFam n x ψ)
      (fun _ => norm_qpePhasedFam n x ψ hψ) _ _ (fun _ h => h.2)
      (fun _ _ => congrArg _ (qpeKickFam_full n x ψ))

omit [NeZero n] in
private theorem outside_target (i : Fin (n + 1)) (hi : i ∈ univ \ embRange (ctrlEmb n)) :
    i = Fin.last n := by
  have hns : ¬ (i : ℕ) < n := by
    intro hc
    exact (mem_sdiff.mp hi).2 (mem_map.mpr
      ⟨⟨i.val, hc⟩, mem_univ _, Fin.ext rfl⟩)
  exact Fin.ext (by have := i.isLt; simp; omega)

include hψ in
theorem iqftCtrlFormulaDeriv :
    TotDerivable (phasedAssertion n x ψ .truth).toSource (iqftCtrl n)
      (outputAssertion n x ψ .truth).toSource := by
  apply productFrame (ctrlEmb n)
    (fun _ : ℕ => qpePhasedFam n x ψ) (fun _ : ℕ => qpeOutFam n x ψ) (qpeInitFam n ψ)
    (fun _ => norm_qpePhasedFam n x ψ hψ) (fun _ => norm_qpeOutFam n x ψ hψ)
    (norm_qpeInitFam n ψ hψ)
  · intro _ i hi
    rw [outside_target n i hi, qpePhasedFam_last]
    simp [qpeInitFam]
  · intro _ i hi
    rw [outside_target n i hi, qpeOutFam_last]
    simp [qpeInitFam]
  · have h := (InverseQFTSource.iqftRevFormulaDeriv n x).mapStore_pull
      iqftStore (fun _ s => Nat.unpair_pair s.1 s.2)
      (fun s => Nat.pair_unpair s) (fun _ _ _ => rfl)
    dsimp only [InverseQFTSource.inputAssertion, InverseQFTSource.outputAssertion,
      InverseQFTSource.inputFormula, InverseQFTSource.outputFormula,
      AssertionFormula.toSource, ClassicalFormula.eval] at h
    rw [product_pull iqftStore.get _, product_pull iqftStore.get _] at h
    simpa only [ctrlEmb, Function.Embedding.coeFn_mk, qpePhasedFam_castSucc,
      qpeOutFam_castSucc, ClassicalFormula.eval] using h


include hψ hU in
theorem qpeFormulaDeriv :
    TotDerivable (initialAssertion n ψ .truth).toSource (qpeCir n U)
      (outputAssertion n x ψ .truth).toSource := by
  refine (phFormulaDeriv n ψ hψ).seq
    ((TotDerivable.conseqDomain ?_ (kickFormulaDeriv n x U ψ hψ hU)
      (CQAssertion.domainEntails_refl _)).seq
      (TotDerivable.conseqDomain ?_ (iqftCtrlFormulaDeriv n x ψ hψ) (CQAssertion.domainEntails_refl _)))
  all_goals
    exact QuantumPredicate.domainEntails_of_eval _ _ _ _
      (fun _ h => ⟨trivial, h.2⟩) (fun _ _ => le_rfl)

include hU in
theorem qpeDeriv : TotDerivable (σT := ℕ)
    (CQAssertion.ofAssn
      (prodA (QubitD (n + 1)) (qpeInitFam n ψ) (norm_qpeInitFam n ψ hψ)) (fun _ => True))
    (qpeCir n U)
    (CQAssertion.ofAssn
      (prodA (QubitD (n + 1)) (qpeOutFam n x ψ) (norm_qpeOutFam n x ψ hψ)) (fun _ => True)) := by
  have h := qpeFormulaDeriv n x U ψ hψ hU
  dsimp only [initialAssertion, outputAssertion, AssertionFormula.toSource, ClassicalFormula.eval] at h
  rw [toSource_ambientProductFormula _ (fun _ => norm_qpeInitFam n ψ hψ),
    toSource_ambientProductFormula _ (fun _ => norm_qpeOutFam n x ψ hψ)] at h
  exact h

include hU in
/-- Source soundness recovers the exact original semantic specification. -/
theorem qpeValid : validTot (σT := ℕ)
    (prodA (QubitD (n + 1)) (qpeInitFam n ψ) (norm_qpeInitFam n ψ hψ))
    (qpeCir n U)
    (prodA (QubitD (n + 1)) (qpeOutFam n x ψ) (norm_qpeOutFam n x ψ hψ)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qpeDeriv n x U ψ hψ hU).sound
end Qhl.QPESource

namespace Qhl.QPETriple
open Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (n : ℕ) [NeZero n] (x : Fin n → Bool) (U : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1)
variable (hU : (U : 𝕢 →ₗ[ℂ] 𝕢) ψ =
  Complex.exp (((2 * Real.pi * ((natVal x : ℝ) / 2 ^ n) : ℝ) : ℂ) * Complex.I) • ψ)
include hU in
theorem qpeValid :
    validTot (σT := ℕ)
      (prodA (QubitD (n + 1)) (qpeInitFam n ψ) (norm_qpeInitFam n ψ hψ))
      (qpeCir n U)
      (prodA (QubitD (n + 1)) (qpeOutFam n x ψ) (norm_qpeOutFam n x ψ hψ)) := by
  exact QPESource.qpeValid n x U ψ hψ hU
end Qhl.QPETriple

#print axioms Qhl.QPESource.qpeDeriv
#print axioms Qhl.QPESource.qpeValid
