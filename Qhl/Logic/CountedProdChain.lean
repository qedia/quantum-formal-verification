import Qhl.Logic.CountedWhile
import Qhl.Logic.ProdChain

/-! Product-state gate rungs for counted programs. Whole-loop derivations use
`TotDerivable` and its product-store loop rule; this module retains only
independent local gate lemmas. -/

namespace Qhl

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-! ## §1. The core masked rung -/

/-- **One gate step of a counted loop, from its whole-world action.** If, at
every store the step mask lets through, the lifted gate sends the product state
`⊗ᵢ vᵢ` to `⊗ᵢ wᵢ` (with the register expression distinct there), then

```
⊢ₜ {(⊗ᵢ vᵢ) ∧ φ}  q̄(σ) *= U(σ)  {(⊗ᵢ wᵢ) ∧ φ}.
```

(Ax-Uni)+(R-Conseq) via `validTot.unitary_stepMask`; the projector conjugation
is the rank-one algebra `adjoint_comp_outerLM_comp`/`adjoint_apply_apply`,
computed here once for every consumer. -/
theorem validTot.countedRung {k : ℕ} (rE : RegExpr σT L k)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : σT → Prop}
    {v w : ∀ i, EuclideanSpace ℂ (D i)} (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hact : ∀ σ, φ σ → ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ) (prodV D (W := (univ : Finset L)) v)
        = prodV D (W := (univ : Finset L)) w) :
    validTot ((prodA D v hv).mask φ) (.unitary k rE gE) ((prodA D w hw).mask φ) := by
  refine validTot.unitary_stepMask rE gE fun σ hσ => ?_
  obtain ⟨hinj, hlift⟩ := hact σ hσ
  refine le_of_eq ?_
  rw [Assn.unitaryPre_op_of_dist _ rE gE hinj,
    Assn.mask_op_of_pos (A := prodA D w hw) (φ := φ) (σ := σ) hσ,
    prodA_op, prodA_op, adjoint_comp_outerLM_comp, ← hlift,
    adjoint_apply_apply (isUnitary_regLift ⟨rE σ, hinj⟩ (gE σ))]

/-! ## §2. The one-cell and two-cell rungs -/

/-- **The one-cell rung**: under the mask the store-read register collapses to
`Reg.single (a σ)` carrying the gate `U σ`, and the action is the one-factor
update of the invariant family (`regLift_singleGate_prodV`). The counted-loop
counterpart of `validTot.prodRung_single`. -/
theorem validTot.countedRung_single (rE : RegExpr σT L 1)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : σT → Prop}
    (a : σT → L) (U : ∀ σ, UnitaryOp (EuclideanSpace ℂ (D (a σ))))
    {v w : ∀ i, EuclideanSpace ℂ (D i)} (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hlift : ∀ σ, φ σ → ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ)
        = regLift (D := D) (Reg.single (a σ)) (singleGate D (a σ) (U σ)))
    (hstep : ∀ σ, φ σ →
      Function.update v (a σ)
        ((U σ : EuclideanSpace ℂ (D (a σ)) →ₗ[ℂ] EuclideanSpace ℂ (D (a σ)))
          (v (a σ))) = w) :
    validTot ((prodA D v hv).mask φ) (.unitary 1 rE gE) ((prodA D w hw).mask φ) :=
  validTot.countedRung rE gE hv hw fun σ hσ => by
    obtain ⟨hinj, hK⟩ := hlift σ hσ
    exact ⟨hinj, by rw [hK, regLift_singleGate_prodV, hstep σ hσ]⟩

/-- **The two-cell rung**: under the mask the store-read register collapses to
`Reg.pair (a σ) (b σ)` carrying the gate `G σ`, and the action is the two-cell
gate fact in the gate's own world `D (a σ) × D (b σ)` together with the
two-factor update of the invariant family (`regLift_pairGate_prodV`, the frame
carried through untouched). The counted-loop counterpart of
`validTot.prodRung_pair`. -/
theorem validTot.countedRung_pair (rE : RegExpr σT L 2)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : σT → Prop}
    (a b : σT → L) (hab : ∀ σ, φ σ → a σ ≠ b σ)
    (G : ∀ σ, UnitaryOp (EuclideanSpace ℂ (D (a σ) × D (b σ))))
    {v w : ∀ i, EuclideanSpace ℂ (D i)} (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hlift : ∀ σ (hσ : φ σ), ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ)
        = regLift (D := D) (Reg.pair (a σ) (b σ) (hab σ hσ))
            (pairGate (a σ) (b σ) (hab σ hσ) (G σ)))
    (hact : ∀ σ, φ σ →
      ∃ (u' : EuclideanSpace ℂ (D (a σ))) (v' : EuclideanSpace ℂ (D (b σ))),
        (G σ : EuclideanSpace ℂ (D (a σ) × D (b σ)) →ₗ[ℂ]
            EuclideanSpace ℂ (D (a σ) × D (b σ))) (vpair (v (a σ)) (v (b σ)))
            = vpair u' v'
          ∧ Function.update (Function.update v (a σ) u') (b σ) v' = w) :
    validTot ((prodA D v hv).mask φ) (.unitary 2 rE gE) ((prodA D w hw).mask φ) :=
  validTot.countedRung rE gE hv hw fun σ hσ => by
    obtain ⟨hinj, hK⟩ := hlift σ hσ
    obtain ⟨u', v', hG, hupd⟩ := hact σ hσ
    exact ⟨hinj, by
      rw [hK, regLift_pairGate_prodV (a σ) (b σ) (hab σ hσ) (G σ) v hG, hupd]⟩

end Qhl
