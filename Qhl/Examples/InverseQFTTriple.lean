import Qhl.Logic.Syntax.ProductRules
import Qhl.Logic.Source.ProductStateFam
import Qhl.Logic.Source.CountedStateChain
import Qhl.Examples.QFTTriple
import Qhl.Logic.UnitaryFull
import Qhl.Logic.Soundness
import Qhl.Register.Fourier

/-! # The inverse quantum Fourier transform: the reversed circuit, verified

For every width `n ≥ 1` and **every** computational-basis input `x`,

```
⊨ₜ { fourierState n x }  iqftRevCir n  { ∣x⟩ },
```

where `iqftRevCir n` is the **genuine inverse-QFT circuit**: the exact adjoint
of the verified QFT circuit `qftCir n` (`Qhl/Examples/QFTTriple.lean`), gate by
gate — the reversal swap network first (`SWAP` is self-inverse), then the
stages in reversed order, each stage its controlled-phase ladder with
**inverted phases** `cR(−2π/2^(j+2))` in reversed rung order followed by its
Hadamard (`H` is self-inverse). Every loop is a genuine counted `while`
(`countedProg`), discharged through `Qhl/Logic/CountedProdChain.lean` — printed
constructors only: (Ax-Ass), (R-Seq), (R-Conseq), (R-Loop-tot) with the
integer variant. The store is `σT = ℕ × ℕ` exactly as in the QFT file; the
reversed stage loop's ladder bound is read **off the store**: the stage at
counter `k'` undoes original stage `n − 1 − k'`, whose ladder has `k'` rungs —
so the inner bound is literally `σ.1`.

The loop invariants are the QFT's own families traversed **backwards**
(`Qhl/Register/Fourier.lean` §9c): the reversal loop runs `qftRevFam` from the
mirrored Fourier profile to the stage-complete profile (`iqftRevFamN`), each
ladder runs `qftLadderFamN` at a *decreasing* rung index
(`qftLadderFamN_step_rev`), and each Hadamard undoes the mid-stage family
(`qftStageMidN_step_H`, from `H_phaseKet_bit`).

**The circuit agrees with the library operator.** §7 assembles the ordered
composite `iqftRevCirOp` of the circuit's own gates (`chainOp`,
`Qhl/Logic/WpChain.lean`) and proves `iqftRevCirOp n = iqftOp n = (qftOp n)†`
by basis agreement — so the reversed circuit really implements the adjoint
Fourier operator on **every** input, superposed or not.

The independent case study is the reversed circuit. QPE consumes its circuit
specification; operator clients retain the circuit-certified action
`iqftOp_prodV_phaseKet_of_circuit` and `iqftRevCirOp_eq_iqftOp`.

The triple is genuine and non-vacuous in both directions: the precondition is
the genuine DFT state `fourierState n x` (CoqQ `QFTbv`), a unit vector
(`norm_fourierState`); the postcondition is literally the computational basis
state `∣x⟩` (`prodV_qbit_eq_deltav`), a distinct unit vector. Both assertions
are the projector effects `|ψ⟩⟨ψ|` (`Assn.ofState`), and the `validTot` finals
quantify over **all** density operators through `TotDerivable.sound` — the
density-matrix semantics is untouched. -/

namespace Qhl.InverseQFTTriple

open Finset
open Qhl.QFTTriple

/-- **Non-vacuity of the postcondition**: it is literally the computational
basis state `∣x⟩` (CoqQ `t2tv_tuple`). Together with `norm_fourierState` — the
precondition is a unit vector, hence not the zero assertion — the triples of
this file are genuine in both directions. -/
theorem prodV_qbit_eq_deltav (n : ℕ) (x : Fin n → Bool) :
    prodV (QubitD n) (W := (univ : Finset (QubitL n))) (fun i => qbit (x i))
      = deltav (QubitD n) (fun i : ↥(univ : Finset (QubitL n)) => x (i : QubitL n)) :=
  prodV_single (QubitD n) (fun i => x i)

/-! ## §2. The reversed circuit: registers and gates

The store is `σT = ℕ × ℕ`: `σ.1` the (reversed) stage counter — reused first
by the swap loop — and `σ.2` the (reversed) rung counter. The stage at counter
`k'` undoes original QFT stage `k = n − 1 − k'`; its ladder pass `j'` undoes
original rung `j = k' − 1 − j'`, so the touched cells are `cell (n − 1 − σ.1)`
(the stage head) and `cell (n − 1 − σ.2)` (the rung target `k + 1 + j`). -/

section

variable (n : ℕ) [NeZero n]

/-- The stage-head cell of the reversed run: cell `n − 1 − σ.1` — original
stage `k = n − 1 − k'`. -/
def ictrl (σ : ℕ × ℕ) : QubitL n := cell n (n - 1 - σ.1)

/-- The rung-target cell of the reversed ladder: cell `n − 1 − σ.2` — the
original target `k + 1 + j` at `j = k' − 1 − j'`. -/
def itgt (σ : ℕ × ℕ) : QubitL n := cell n (n - 1 - σ.2)

/-- The one-cell register expression of the reversed Hadamard step. -/
def ihReg : RegExpr (ℕ × ℕ) (QubitL n) 1 := fun σ => (Reg.single (ictrl n σ)).toFun

/-- The Hadamard on the tuple space of the one-cell register (`H` is its own
adjoint, so the reversed circuit applies `H` itself). -/
noncomputable def ihGate (σ : ℕ × ℕ) : UnitaryOp (TSpace (QubitD n) (ihReg n σ)) :=
  singleGate (QubitD n) (ictrl n σ) H

/-- The two-cell register expression of a reversed ladder rung. -/
def iladReg : RegExpr (ℕ × ℕ) (QubitL n) 2 := fun σ => ![ictrl n σ, itgt n σ]

/-- The **inverted** controlled phase `cR(−2π/2^(j+2))` of the reversed rung
`j = σ.1 − 1 − σ.2` — the adjoint of the QFT's `cR(2π/2^(j+2))`; `1` where the
register expression degenerates (off the loop masks only). -/
noncomputable def iladGate (σ : ℕ × ℕ) : UnitaryOp (TSpace (QubitD n) (iladReg n σ)) :=
  if h : ictrl n σ ≠ itgt n σ then
    pairGate (ictrl n σ) (itgt n σ) h
      (cphase (-(2 * Real.pi / 2 ^ (σ.1 - 1 - σ.2 + 2))))
  else 1

/-! ## §3. The programs

The swap block of the adjoint circuit is **the same block** as `qftCir`'s —
its transpositions are pairwise disjoint and each is self-inverse, so the
reversed-order product equals the program `revCirc n`, which is reused
verbatim. The stage loops run in reversed order with inverted phases. -/

/-- The reversed controlled-phase ladder of the stage at counter `σ.1`: `σ.1`
rungs (original stage `n − 1 − σ.1` has `n − 1 − (n − 1 − σ.1) = σ.1` of
them), the bound read **off the store**. -/
noncomputable def iqftSub : Prog (ℕ × ℕ) (QubitD n) :=
  countedProg (.snd ℕ) (fun σ => σ.1)
    (.unitary 2 (iladReg n) (iladGate n))

/-- The reversed stage loop: each pass is the inverted ladder of the stage,
**then** its Hadamard — the exact adjoint of `qftIter`'s `H ; ladder` body,
with the stages visited in reversed order. -/
noncomputable def iqftIter : Prog (ℕ × ℕ) (QubitD n) :=
  countedProg (.fst ℕ) (fun _ => n)
    ((iqftSub n).seq (Prog.unitary 1 (ihReg n) (ihGate n)))

/-- **The inverse-QFT circuit**: the reversal swap network first (reused from
`qftCir`), then the reversed stage loop — gate for gate the adjoint of
`qftCir n`. -/
noncomputable def iqftRevCir : Prog (ℕ × ℕ) (QubitD n) := (revCirc n).seq (iqftIter n)

/-! ## §4. The mask arithmetic and the assertion families -/

theorem ictrl_ne_itgt {σ : ℕ × ℕ} (hk : σ.1 < n) (hj : σ.2 < σ.1) :
    ictrl n σ ≠ itgt n σ :=
  cell_ne n (by omega) (by omega) (by omega)

variable (x : Fin n → Bool)

/-- One inverse controlled phase advances the closed ladder profile. -/
private theorem iladder_action (σ : ℕ × ℕ) (hk : σ.1 < n) (hj : σ.2 < σ.1) :
    ∃ hinj : Function.Injective (iladReg n σ),
      regLift ⟨iladReg n σ, hinj⟩ (iladGate n σ)
        (prodV (QubitD n) (W := univ)
          (qftLadderFamN n x (n - 1 - σ.1) (σ.1 - σ.2))) =
        prodV (QubitD n) (W := univ)
          (qftLadderFamN n x (n - 1 - σ.1) (σ.1 - (σ.2 + 1))) := by
  have hne : ictrl n σ ≠ itgt n σ :=
    ictrl_ne_itgt n hk hj
  refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
  rw [show regLift ⟨iladReg n σ, (Reg.pair _ _ hne).inj⟩ (iladGate n σ)
      = regLift (D := QubitD n) (Reg.pair (ictrl n σ) (itgt n σ) hne)
          (pairGate (D := QubitD n) (ictrl n σ) (itgt n σ) hne
            (cphase (-(2 * Real.pi / 2 ^ (σ.1 - 1 - σ.2 + 2))))) from by
    rw [show iladGate n σ = pairGate (ictrl n σ) (itgt n σ) hne
        (cphase (-(2 * Real.pi / 2 ^ (σ.1 - 1 - σ.2 + 2)))) from by
      simp only [iladGate]; rw [dif_pos hne]]
    rfl]
  exact regLift_cphase_neg_qftLadderFamN n x hk hj hne

/-! ## §6. The inverse-QFT triple -/

end

/-! ## §7. The composite operator of the reversed circuit

As for the QFT (`Qhl/Examples/QFTTriple.lean` §9), the circuit's gate sequence
assembles into an operator, and basis agreement identifies it with the library
operator: `iqftRevCirOp n = iqftOp n = (qftOp n)†`. The swap block reuses the
QFT file's `passOpSwap`/`revCircOp` — the reversed circuit applies literally
the same reversal gates. -/

section

variable (n : ℕ) [NeZero n]

/-- The whole-world operator of one reversed-Hadamard pass: the program's gate
`ihGate n σ` lifted at the program's register `ihReg n σ`. -/
noncomputable def passOpIH (σ : ℕ × ℕ) : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  regLift ⟨ihReg n σ, (Reg.single (ictrl n σ)).inj⟩ (ihGate n σ)

/-- The whole-world operator of one inverted controlled-phase pass: the
program's gate `iladGate n σ` lifted at the program's register `iladReg n σ`;
`1` where the register expression degenerates, matching `iladGate`. -/
noncomputable def passOpILad (σ : ℕ × ℕ) : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  if h : ictrl n σ ≠ itgt n σ then
    regLift ⟨iladReg n σ, (Reg.pair _ _ h).inj⟩ (iladGate n σ)
  else 1

variable (x : Fin n → Bool)

/-- One reversed-Hadamard pass undoes the mid-stage family
(`qftStageMidN_step_H`). -/
theorem passOpIH_prodV {k' : ℕ} (hk : k' < n) :
    passOpIH n (k', 0) (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftStageMidN n x (n - 1 - k')))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          (qftStageFam n x (n - 1 - k')) := by
  have hop : passOpIH n (k', 0)
      = regLift (Reg.single (cell n (n - 1 - k')))
          (singleGate (QubitD n) (cell n (n - 1 - k')) H) := rfl
  rw [hop, regLift_singleGate_prodV]
  exact congrArg _ (qftStageMidN_step_H n x (by omega))

/-- One inverted controlled-phase pass walks the ladder family one step
backwards (`cphase_vpair_phaseKet` at the inverted angle +
`qftLadderFamN_step_rev`). -/
theorem passOpILad_prodV {k' j' : ℕ} (hk : k' < n) (hj : j' < k') :
    passOpILad n (k', j') (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftLadderFamN n x (n - 1 - k') (k' - j')))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          (qftLadderFamN n x (n - 1 - k') (k' - (j' + 1))) := by
  have hne : ictrl n (k', j') ≠ itgt n (k', j') := ictrl_ne_itgt n (by omega) (by omega)
  have hgate : iladGate n (k', j') = pairGate (D := QubitD n) (ictrl n (k', j'))
      (itgt n (k', j')) hne (cphase (-(2 * Real.pi / 2 ^ (k' - 1 - j' + 2)))) := by
    simp only [iladGate]
    rw [dif_pos hne]
  have hop : passOpILad n (k', j')
      = regLift (D := QubitD n) (Reg.pair (ictrl n (k', j')) (itgt n (k', j')) hne)
          (pairGate (D := QubitD n) (ictrl n (k', j')) (itgt n (k', j')) hne
            (cphase (-(2 * Real.pi / 2 ^ (k' - 1 - j' + 2))))) := by
    rw [passOpILad, dif_pos hne, hgate]
    rfl
  rw [hop]
  exact regLift_cphase_neg_qftLadderFamN n x hk hj hne

/-- The composite of the reversed ladder of the stage at counter `k'`. -/
noncomputable def iqftSubOp (k' : ℕ) : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  chainOp (List.finRange k') fun j' => passOpILad n (k', (j' : ℕ))

/-- The composite of one reversed stage: the inverted ladder, then the
Hadamard — the body of `iqftIter` in program order. -/
noncomputable def iqftStageOp (k' : ℕ) : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  passOpIH n (k', 0) ∘ₗ iqftSubOp n k'

/-- The composite of the reversed stage loop `iqftIter`. -/
noncomputable def iqftIterOp : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  chainOp (List.finRange n) fun k' => iqftStageOp n (k' : ℕ)

/-- **The composite operator of the verified circuit `iqftRevCir`**: every
gate the program applies, in the order the program applies them — the swap
block's composite is the QFT file's own `revCircOp`. -/
noncomputable def iqftRevCirOp : EndM (QubitD n) (univ : Finset (QubitL n)) :=
  iqftIterOp n ∘ₗ revCircOp n

/-- The reversed-ladder composite walks the ladder family end to end,
backwards. -/
theorem iqftSubOp_prodV {k' : ℕ} (hk : k' < n) :
    iqftSubOp n k' (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftStageFam n x (n - k')))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          (qftStageMidN n x (n - 1 - k')) := by
  have hfam : qftLadderFamN n x (n - 1 - k') (k' - 0) = qftStageFam n x (n - k') := by
    calc qftLadderFamN n x (n - 1 - k') (k' - 0)
        = qftLadderFamN n x (n - 1 - k') (n - 1 - (n - 1 - k')) := by
          rw [Nat.sub_zero]
          congr 1
          omega
      _ = qftStageFam n x ((n - 1 - k') + 1) := qftLadderFamN_full n x (by omega)
      _ = qftStageFam n x (n - k') := by
          congr 1
          omega
  have hexit : qftLadderFamN n x (n - 1 - k') (k' - k')
      = qftStageMidN n x (n - 1 - k') := by
    rw [Nat.sub_self]
    exact qftLadderFamN_zero n x (n - 1 - k')
  rw [show prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftStageFam n x (n - k'))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          (qftLadderFamN n x (n - 1 - k') (k' - 0)) from congrArg _ hfam.symm,
    iqftSubOp, chainOp_finRange_family _
      (fun m => prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftLadderFamN n x (n - 1 - k') (k' - m)))
      (fun j' => passOpILad_prodV n x hk j'.isLt)]
  exact congrArg _ hexit

/-- One reversed-stage composite steps the stage family backwards. -/
theorem iqftStageOp_prodV {k' : ℕ} (hk : k' < n) :
    iqftStageOp n k' (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftStageFam n x (n - k')))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          (qftStageFam n x (n - (k' + 1))) := by
  have hidx : n - (k' + 1) = n - 1 - k' := by omega
  rw [iqftStageOp, LinearMap.comp_apply, iqftSubOp_prodV n x hk, passOpIH_prodV n x hk,
    hidx]

/-- The reversed stage-loop composite takes the stage-complete profile back to
`∣x⟩`. -/
theorem iqftIterOp_prodV :
    iqftIterOp n (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftStageFam n x n))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n))) (qftStageFam n x 0) := by
  have h := chainOp_finRange_family (fun k' : Fin n => iqftStageOp n (k' : ℕ))
    (fun m => prodV (QubitD n) (W := (univ : Finset (QubitL n)))
      (qftStageFam n x (n - m)))
    (fun k' => iqftStageOp_prodV n x k'.isLt)
  rw [Nat.sub_self] at h
  exact h

/-- **The circuit composite inverts the DFT on every Fourier profile**: the
operator assembled from the reversed circuit's gates sends `fourierState n x`
to `∣x⟩` — the operator form of `iqftRevDeriv`'s endpoints. -/
theorem iqftRevCirOp_fourierState :
    iqftRevCirOp n (fourierState n x)
      = deltav (QubitD n)
          (fun i : ↥(univ : Finset (QubitL n)) => x (i : QubitL n)) := by
  rw [iqftRevCirOp, LinearMap.comp_apply,
    show fourierState n x = prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftRevFam (fun j : Fin n => phaseKet (qftAngle x (n - 1 - (j : ℕ)))) 0) from
      (fourierState_eq_prodV n x).trans (congrArg _ (qftRevFam_zero _).symm),
    revCircOp_prodV_fam n _,
    show prodV (QubitD n) (W := (univ : Finset (QubitL n)))
        (qftRevFam (fun j : Fin n => phaseKet (qftAngle x (n - 1 - (j : ℕ)))) (n / 2))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n))) (qftStageFam n x n) from
      congrArg _ ((iqftRevFamN_half n x).trans (qftStageFam_full n x).symm),
    iqftIterOp_prodV n x,
    show qftStageFam n x 0 = fun i => qbit (x i) from qftStageFam_zero n x]
  exact prodV_qbit_eq_deltav n x

end

/-- **The operator-level IQFT theorem**: the ordered composite of the reversed
circuit's gates **is** the library operator `iqftOp n = (qftOp n)†`
(`Qhl/Register/Fourier.lean` §10) — the operator §1's one-gate form applies
and QPE consumes. Proof: post-composing with the unitary `qftOp n`, both sides
send every basis ket `∣x⟩` through `fourierState n x` to `∣x⟩`
(`qftOp_deltav`, `iqftRevCirOp_fourierState`, `iqftOp_fourierState`), so the
composites agree on the canonical basis (`linM_ext`); cancelling the unitary
gives the operators themselves. -/
theorem iqftRevCirOp_eq_iqftOp (n : ℕ) [NeZero n] :
    iqftRevCirOp n = (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
        HS (QubitD n) (univ : Finset (QubitL n))) := by
  have hcomp : iqftRevCirOp n
        ∘ₗ (qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
            HS (QubitD n) (univ : Finset (QubitL n)))
      = (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
            HS (QubitD n) (univ : Finset (QubitL n)))
        ∘ₗ (qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
            HS (QubitD n) (univ : Finset (QubitL n))) :=
    linM_ext (QubitD n) fun m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        qftOp_deltav n (fun i => m ⟨i, Finset.mem_univ i⟩),
        iqftRevCirOp_fourierState n (fun i => m ⟨i, Finset.mem_univ i⟩),
        iqftOp_fourierState n (fun i => m ⟨i, Finset.mem_univ i⟩)]
  refine LinearMap.ext fun v => ?_
  have hUadj : (qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
        HS (QubitD n) (univ : Finset (QubitL n)))
      ((iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
        HS (QubitD n) (univ : Finset (QubitL n))) v) = v := by
    have hcoe : (qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
          HS (QubitD n) (univ : Finset (QubitL n)))
        = LinearMap.adjoint (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
            HS (QubitD n) (univ : Finset (QubitL n))) := by
      rw [coe_iqftOp, LinearMap.adjoint_adjoint]
    rw [hcoe]
    exact adjoint_apply_apply (iqftOp n).isUnitary v
  calc iqftRevCirOp n v
      = iqftRevCirOp n ((qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
          HS (QubitD n) (univ : Finset (QubitL n)))
            ((iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
              HS (QubitD n) (univ : Finset (QubitL n))) v)) := by rw [hUadj]
    _ = (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
          HS (QubitD n) (univ : Finset (QubitL n)))
        ((qftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
          HS (QubitD n) (univ : Finset (QubitL n)))
            ((iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
              HS (QubitD n) (univ : Finset (QubitL n))) v)) :=
        LinearMap.congr_fun hcomp _
    _ = (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
          HS (QubitD n) (univ : Finset (QubitL n))) v := by rw [hUadj]

/-- **The readout action, certified by the verified circuit** — the fact the
phase-estimation readout consumes (`Qhl/Examples/QPETriple.lean`): the library
operator `iqftOp n` maps the product of phase kets to the product of basis
kets. Unlike the library's own `iqftOp_prodV_phaseKet`, this is derived from
the **verified reversed circuit**: the composite of the circuit's gates sends
the Fourier state to `∣x⟩` (`iqftRevCirOp_fourierState`), and the operator
identity `iqftRevCirOp_eq_iqftOp` transfers that action to `iqftOp n` — so a
consumer of this lemma formally depends on the gate-level circuit
verification of §2–§7, not merely on the operator's definition. -/
theorem iqftOp_prodV_phaseKet_of_circuit (n : ℕ) [NeZero n] (x : Fin n → Bool) :
    (iqftOp n : HS (QubitD n) (univ : Finset (QubitL n)) →ₗ[ℂ]
        HS (QubitD n) (univ : Finset (QubitL n)))
        (prodV (QubitD n) (W := (univ : Finset (QubitL n)))
          fun j => phaseKet (qftAngle x (n - 1 - (j : ℕ))))
      = prodV (QubitD n) (W := (univ : Finset (QubitL n))) fun j => qbit (x j) := by
  rw [← iqftRevCirOp_eq_iqftOp n, ← fourierState_eq_prodV n x,
    iqftRevCirOp_fourierState n x]
  exact (prodV_qbit_eq_deltav n x).symm

end Qhl.InverseQFTTriple

namespace Qhl.InverseQFTSource
open Finset QFTTriple InverseQFTTriple
variable (n : ℕ) [NeZero n] (x : Fin n → Bool)

open Syntax

noncomputable abbrev reversalFormula (k : (ℕ × ℕ) → ℕ) :=
  ambientProductFormula (fun s => iqftRevFamN n x (k s))
noncomputable abbrev stageFormula (k : (ℕ × ℕ) → ℕ) :=
  ambientProductFormula (fun s => qftStageFam n x (k s))
noncomputable abbrev middleFormula (k : (ℕ × ℕ) → ℕ) :=
  ambientProductFormula (fun s => qftStageMidN n x (k s))
noncomputable abbrev inputFormula :=
  ambientProductFormula (fun s : (ℕ × ℕ) => fun i : Fin n => phaseKet (qftAngle x (n-1-(i : ℕ))))
noncomputable abbrev outputFormula :=
  ambientProductFormula (fun s : (ℕ × ℕ) => fun i => qbit (x i))

/-- Complete assertions retain the stored-input predicate and its classical condition. -/
noncomputable abbrev reversalAssertion (k : (ℕ × ℕ) → ℕ)
    (φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)) : AssertionFormula ((ℕ × ℕ)) (QubitD n) :=
  ⟨φ, fun _ => univ, reversalFormula n x k⟩

noncomputable abbrev stageAssertion (k : (ℕ × ℕ) → ℕ)
    (φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)) : AssertionFormula ((ℕ × ℕ)) (QubitD n) :=
  ⟨φ, fun _ => univ, stageFormula n x k⟩

noncomputable abbrev middleAssertion (k : (ℕ × ℕ) → ℕ)
    (φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)) : AssertionFormula ((ℕ × ℕ)) (QubitD n) :=
  ⟨φ, fun _ => univ, middleFormula n x k⟩

noncomputable abbrev inputAssertion (φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)) :
    AssertionFormula ((ℕ × ℕ)) (QubitD n) :=
  ⟨φ, fun _ => univ, inputFormula n x⟩

noncomputable abbrev outputAssertion (φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)) :
    AssertionFormula ((ℕ × ℕ)) (QubitD n) :=
  ⟨φ, fun _ => univ, outputFormula n x⟩

def stageGuard : ClassicalFormula ((ℕ × ℕ)) (QubitD n) :=
  .and .truth (.relation "stage < width" (fun k : ℕ => k < n)
    (.parameter "stage" (fun s => s.1)))

theorem revCircBack_formula :
    TotDerivable (reversalAssertion n x (fun _ => 0) .truth).toSource
      (revCirc n) (reversalAssertion n x (fun _ => n/2) .truth).toSource := by
  apply productLoop (CounterLens.fst ℕ) (fun _ => n/2) .truth
    (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun k s => iqftRevFamN n x k) (fun k s => norm_iqftRevFamN n x k)
    (fun _ _ _ => rfl) (.unitary 2 (swapReg n) (swapGate n))
  · exact productPair (swapReg n) (swapGate n)
      (φ := .and .truth (ClassicalFormula.counterBelow (CounterLens.fst ℕ) (fun _ => n/2)))
      (fun σ => QFTTriple.ctrl n σ) (fun σ => QFTTriple.mir n σ)
      (fun σ hσ => by
        simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hσ
        exact QFTTriple.ctrl_ne_mir n (σ := σ) hσ.2) (fun _ => SWAP)
      (fun σ => norm_iqftRevFamN n x (σ.1 + 1))
      (fun σ hσ => by
        simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hσ
        have hne := QFTTriple.ctrl_ne_mir n (σ := σ) hσ.2
        refine ⟨(Reg.pair _ _ hne).inj, ?_⟩
        change regLift (D := QubitD n)
          ⟨QFTTriple.swapReg n σ, (Reg.pair _ _ hne).inj⟩
          (QFTTriple.swapGate n σ) =
          regLift (D := QubitD n)
            (Reg.pair (QFTTriple.ctrl n σ) (QFTTriple.mir n σ) hne)
            (pairGate (D := QubitD n)
              (QFTTriple.ctrl n σ) (QFTTriple.mir n σ) hne SWAP)
        rw [show QFTTriple.swapGate n σ = pairGate (D := QubitD n)
            (QFTTriple.ctrl n σ) (QFTTriple.mir n σ) hne SWAP from by
          simp only [QFTTriple.swapGate]; rw [dif_pos hne]]
        rfl)
      (fun σ hσ => by
        have hk : σ.1 < n / 2 := hσ.2
        have hc : QFTTriple.ctrl n σ = cell n σ.1 := rfl
        have hm : QFTTriple.mir n σ = cell n (n - 1 - σ.1) := rfl
        exact ⟨phaseKet (qftAngle x σ.1),
          phaseKet (qftAngle x (n - 1 - σ.1)),
          by
            change (SWAP : EuclideanSpace ℂ (Bool × Bool) →ₗ[ℂ]
              EuclideanSpace ℂ (Bool × Bool))
              (vpair (iqftRevFamN n x σ.1 (QFTTriple.ctrl n σ))
                (iqftRevFamN n x σ.1 (QFTTriple.mir n σ))) = _
            rw [hc, hm, iqftRevFamN_left n x hk, iqftRevFamN_right n x hk, SWAP_vpair],
          by rw [hc, hm]; exact iqftRevFamN_step n x hk⟩)
  · trivial

theorem iqftSub_formula {φ : ClassicalFormula ((ℕ × ℕ)) (QubitD n)}
    (hφ : ∀ σ v, φ.eval ((CounterLens.snd ℕ).set σ v) ↔ φ.eval σ)
    (hk : ∀ σ, φ.eval σ → σ.1 < n) :
    TotDerivable (stageAssertion n x (fun s => n-s.1) φ).toSource
      (iqftSub n) (middleAssertion n x (fun s => n-1-s.1) φ).toSource := by
  refine .conseqDomain ?_
    (productLoop (CounterLens.snd ℕ) (fun s => s.1) φ hφ (fun _ _ => rfl)
      (fun k s => qftLadderFamN n x (n-1-s.1) (s.1-k))
      (fun k s => norm_qftLadderFamN n x (n-1-s.1) (s.1-k))
      (fun _ _ _ => rfl) (.unitary 2 (iladReg n) (iladGate n)) ?_ (by trivial)) ?_
  · apply productConsequence (D := QubitD n)
      (fun s : (ℕ × ℕ) => qftStageFam n x (n-s.1))
      (fun s : (ℕ × ℕ) => qftLadderFamN n x (n-1-s.1) (s.1-0))
      (fun s => norm_qftLadderFamN n x (n-1-s.1) (s.1-0)) _ _ (fun _ h => h)
    intro s hs
    apply congrArg (prodV (QubitD n) (W := univ))
    have hlt := hk s hs
    symm
    calc
      qftLadderFamN n x (n-1-s.1) (s.1-0) =
          qftLadderFamN n x (n-1-s.1) (n-1-(n-1-s.1)) := by congr 1; omega
      _ = qftStageFam n x ((n-1-s.1)+1) := qftLadderFamN_full n x (by omega)
      _ = qftStageFam n x (n-s.1) := by congr 1; omega
  · exact productUnitary (iladReg n) (iladGate n)
      (φ := .and φ (ClassicalFormula.counterBelow (CounterLens.snd ℕ) (fun s => s.1)))
      (fun s => norm_qftLadderFamN n x (n-1-s.1) (s.1-(s.2+1)))
      (fun s h => iladder_action n x s (hk s h.1) h.2)
  · apply productConsequence (D := QubitD n)
      (fun s : (ℕ × ℕ) => qftLadderFamN n x (n-1-s.1) (s.1-s.1))
      (fun s : (ℕ × ℕ) => qftStageMidN n x (n-1-s.1)) (fun s => norm_qftStageMidN n x (n-1-s.1))
      _ _ (fun _ h => h)
    intro s _
    rw [Nat.sub_self, qftLadderFamN_zero]

theorem iqftIter_formula :
    TotDerivable (stageAssertion n x (fun _ => n) .truth).toSource
      (iqftIter n) (stageAssertion n x (fun _ => 0) .truth).toSource := by
  have h : TotDerivable
      ((ambientProductFormula (fun s : (ℕ × ℕ) => qftStageFam n x (n-0))).toSource
        (fun _ => True)) (iqftIter n)
      ((ambientProductFormula (fun s : (ℕ × ℕ) => qftStageFam n x (n-n))).toSource
        (fun _ => True)) := by
    apply productLoop (CounterLens.fst ℕ) (fun _ => n) .truth
      (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (fun k s => qftStageFam n x (n-k)) (fun k s => norm_qftStageFam n x (n-k))
      (fun _ _ _ => rfl) ((iqftSub n).seq (.unitary 1 (ihReg n) (ihGate n)))
    · refine .seq (iqftSub_formula n x (φ := stageGuard n)
        (fun _ _ => Iff.rfl) (fun _ h => h.2)) ?_
      exact productSingle (ihReg n) (ihGate n) (φ := stageGuard n)
        (fun σ => InverseQFTTriple.ictrl n σ) (fun _ => H)
        (fun σ => norm_qftStageFam n x (n - (σ.1 + 1)))
        (fun σ _ => ⟨(Reg.single (InverseQFTTriple.ictrl n σ)).inj, rfl⟩)
        (fun σ hσ => by
          change Function.update (qftStageMidN n x (n - 1 - σ.1))
            (cell n (n - 1 - σ.1)) _ = qftStageFam n x (n - (σ.1 + 1))
          rw [show n - (σ.1 + 1) = n - 1 - σ.1 from by omega]
          exact qftStageMidN_step_H n x (by have hk : σ.1 < n := hσ.2; omega))
    · simp [Prog.PreservesParameters, iqftSub, countedProg, CounterLens.fst, CounterLens.snd,
        Function.comp_def]
  change TotDerivable ((stageFormula n x (fun _ => n)).toSource (fun _ => True))
    (iqftIter n) ((stageFormula n x (fun _ => 0)).toSource (fun _ => True))
  simpa only [Nat.sub_zero, Nat.sub_self] using h

/-- The inverse circuit reads the stored witness in its closed product cuts. -/
theorem iqftRevFormulaDeriv :
    TotDerivable (inputAssertion n x .truth).toSource (iqftRevCir n)
      (outputAssertion n x .truth).toSource := by
  refine .seq (.conseqDomain ?_ (revCircBack_formula n x) ?_)
    (.conseqDomain (CQAssertion.domainEntails_refl _) (iqftIter_formula n x) ?_)
  · apply productConsequence (D := QubitD n)
      (fun s : (ℕ × ℕ) => fun i : Fin n => phaseKet (qftAngle x (n-1-(i : ℕ))))
      (fun s : (ℕ × ℕ) => iqftRevFamN n x 0) (fun s => norm_iqftRevFamN n x 0)
      _ _ (fun _ _ => trivial)
    intro s _
    rw [iqftRevFamN_zero]
  · apply productConsequence (D := QubitD n)
      (fun s : (ℕ × ℕ) => iqftRevFamN n x (n/2))
      (fun s : (ℕ × ℕ) => qftStageFam n x n) (fun s => norm_qftStageFam n x n)
      _ _ (fun _ _ => trivial)
    intro s _
    rw [iqftRevFamN_half, qftStageFam_full]
  · apply productConsequence (D := QubitD n)
      (fun s : (ℕ × ℕ) => qftStageFam n x 0)
      (fun s : (ℕ × ℕ) => fun i => qbit (x i)) (fun _ _ => norm_qbit _) _ _ (fun _ _ => trivial)
    intro s _
    rw [qftStageFam_zero]

theorem iqftRevDeriv : TotDerivable
    (CQAssertion.ofAssn (QFTSource.outputAssn n x) (fun _ => True)) (iqftRevCir n)
    (CQAssertion.ofAssn (QFTSource.inputAssn n x) (fun _ => True)) := by
  have h := iqftRevFormulaDeriv n x
  simpa only [inputAssertion, outputAssertion, inputFormula, outputFormula,
    AssertionFormula.toSource, ClassicalFormula.eval,
    toSource_ambientProductFormula _ (fun _ _ => norm_phaseKet _),
    toSource_ambientProductFormula _ (fun _ _ => norm_qbit _),
    QFTSource.outputAssn, QFTSource.inputAssn, fourierState_eq_prodV,
    Assn.ofState, Assn.ofStateFam] using h


theorem iqftRevValid :
    validTot (QFTSource.outputAssn n x) (iqftRevCir n) (QFTSource.inputAssn n x) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (iqftRevDeriv n x).sound
/-- Product-state form used when placing the verified inverse circuit in QPE. -/
theorem iqftProdDeriv : TotDerivable
    (CQAssertion.ofAssn
      (Assn.ofStateFam (fun σ : ℕ × ℕ => prodV (QubitD n) (W := univ)
        (fun i => phaseKet (qftAngle x (n - 1 - (i : ℕ)))))
        (fun _ => norm_prodV_eq_one _ fun _ => norm_phaseKet _)) (fun _ => True))
    (iqftRevCir n)
    (CQAssertion.ofAssn
      (Assn.ofStateFam (fun σ : ℕ × ℕ => prodV (QubitD n) (W := univ)
        (fun i => qbit (x i)))
        (fun _ => norm_prodV_eq_one _ fun _ => norm_qbit _)) (fun _ => True)) := by
  refine TotDerivable.conseq ?_ (iqftRevDeriv n x) (CQAssertion.entails_refl _)
  apply CQAssertion.entails_ofAssn
  · intro _ h; exact h
  · intro σ _
    simp only [QFTSource.outputAssn, Assn.ofState_op, Assn.ofStateFam_op]
    rw [fourierState_eq_prodV n x]


end Qhl.InverseQFTSource



#print axioms Qhl.InverseQFTSource.iqftRevDeriv
#print axioms Qhl.InverseQFTSource.iqftProdDeriv
