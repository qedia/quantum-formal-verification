import Qhl.Logic.CountedWhile
import Qhl.Logic.AncillaEmbed

/-! Non-loop pure-state gate rungs and family identities. Whole-loop
proofs are provided by `Qhl.Logic.Source.CountedStateChain`. -/

namespace Qhl

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-! ## §1. The core masked rung at state families -/

/-- **One gate step of a counted loop, at store-indexed pure states.**  If, at
every store the step mask lets through, the lifted gate sends `v σ` to `w σ`
(with the register expression distinct there), then

```
⊢ₜ {∣v σ⟩⟨v σ∣ ∧ φ}  q̄(σ) *= U(σ)  {∣w σ⟩⟨w σ∣ ∧ φ}.
```

(Ax-Uni)+(R-Conseq) via `validTot.unitary_stepMask`; the projector conjugation
is the rank-one algebra `adjoint_comp_outerLM_comp`/`adjoint_apply_apply`,
computed here once for every consumer.  The state-family counterpart of
`validTot.countedRung`. -/
theorem validTot.countedRung_fam {k : ℕ} (rE : RegExpr σT L k)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : σT → Prop}
    {v w : σT → HS D (univ : Finset L)}
    (hv : ∀ σ, ‖v σ‖ = 1) (hw : ∀ σ, ‖w σ‖ = 1)
    (hact : ∀ σ, φ σ → ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ) (v σ) = w σ) :
    validTot ((Assn.ofStateFam v hv).mask φ) (.unitary k rE gE)
      ((Assn.ofStateFam w hw).mask φ) := by
  refine validTot.unitary_stepMask rE gE fun σ hσ => ?_
  obtain ⟨hinj, hlift⟩ := hact σ hσ
  refine le_of_eq ?_
  rw [Assn.unitaryPre_op_of_dist _ rE gE hinj,
    Assn.mask_op_of_pos (A := Assn.ofStateFam w hw) (φ := φ) (σ := σ) hσ,
    Assn.ofStateFam_op, Assn.ofStateFam_op, adjoint_comp_outerLM_comp, ← hlift,
    adjoint_apply_apply (isUnitary_regLift ⟨rE σ, hinj⟩ (gE σ))]

/-! ## §2. The rung through a classical conditional -/

/-- **One conditional gate step of a counted loop**: the body
`if b then q̄(σ) *= U(σ) else skip`, at store-indexed pure states.  On the
live guard the lifted gate sends `v σ` to `w σ`; on the dead guard the family
is unchanged (`v σ = w σ`).  (R-Cond) (`validTot_cond'`) with the live branch
a `countedRung_fam` and the dead branch (Ax-Ski)+(R-Conseq). -/
theorem validTot.countedRung_ite {k : ℕ} (b : σT → Bool) (rE : RegExpr σT L k)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : σT → Prop}
    {v w : σT → HS D (univ : Finset L)}
    (hv : ∀ σ, ‖v σ‖ = 1) (hw : ∀ σ, ‖w σ‖ = 1)
    (hlive : ∀ σ, φ σ → b σ = true → ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ) (v σ) = w σ)
    (hdead : ∀ σ, φ σ → b σ = false → v σ = w σ) :
    validTot ((Assn.ofStateFam v hv).mask φ)
      (Prog.ite b (.unitary k rE gE) .skip)
      ((Assn.ofStateFam w hw).mask φ) :=
  validTot_cond'
    (validTot_conseq (Assn.le_refl' _)
      (validTot.countedRung_fam rE gE (φ := fun σ => φ σ ∧ b σ = true) hv hw
        fun σ hσ => hlive σ hσ.1 hσ.2)
      (Assn.mask_le_mask (fun _ h => h.1) fun _ _ => le_rfl))
    (validTot_conseq
      (Assn.mask_le_of_imp_le fun σ hσ => le_of_eq (by
        rw [Assn.ofStateFam_op,
          Assn.mask_op_of_pos (A := Assn.ofStateFam w hw) (φ := φ) hσ.1,
          Assn.ofStateFam_op, hdead σ hσ.1 hσ.2]))
      (validTot_skip _) (Assn.le_refl' _))

/-- Selecting a pure-state family agrees with the pure state selected at the current store. -/
theorem Assn.ofFam_ofStateFam (g : σT → ℕ)
    (fam : ℕ → σT → HS D (univ : Finset L)) (hnorm : ∀ m σ, ‖fam m σ‖ = 1) :
    Assn.ofFam g (fun m => Assn.ofStateFam (fam m) (hnorm m)) =
      Assn.ofStateFam (fun σ => fam (g σ) σ) (fun σ => hnorm (g σ) σ) := by
  apply Assn.ext
  funext σ
  rfl

end Qhl
