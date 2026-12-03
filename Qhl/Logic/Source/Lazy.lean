import Qhl.Logic.Source.MeasurementAll
import Qhl.Logic.Source.DomainEntailment

/-! Non-strict masking and the exact measurement predecessor. Strict helpers
retain their original meaning; these definitions carry separate names. -/
namespace Qhl.CQAssertion
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type*}

noncomputable def lazyMask (A : CQAssertion σ D) (b : σ → Prop) :
    CQAssertion σ D where
  classical := A.classical
  defined s := b s → A.defined s
  quantum := A.quantum.mask b

theorem lazyMask_toAssn (A : CQAssertion σ D) (b : σ → Prop) :
    (A.lazyMask b).toAssn = (A.withClassical fun s => A.classical s ∧ b s).toAssn := by
  classical
  apply Assn.ext
  funext s
  by_cases hc : A.classical s <;> by_cases hb : b s <;> by_cases hd : A.defined s <;>
    simp [lazyMask, toAssn, withClassical, Assn.mask, hc, hb, hd]

theorem strictMask_domainEntails_lazyMask (A : CQAssertion σ D) (b : σ → Prop) :
    (A.quantumMask b).DomainEntails (A.lazyMask b) := by
  exact ⟨fun _ h => ⟨h.1, fun _ => h.2⟩, fun _ _ => le_rfl⟩

/-- Guarded children have already been lifted to the common ambient world.
Every outcome contributes its totalized post-effect, including undefined outcomes
as zero. Distinctness is the only remaining quantum definedness condition. -/
noncomputable def measureExactPreSource (A : CQAssertion σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) : CQAssertion σ D where
  classical := fun _ => True
  defined s := Function.Injective (r s)
  quantum := A.toAssn.measurePre r M upd

theorem measureExactPreSource_toAssn (A : CQAssertion σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) :
    (A.measureExactPreSource r M upd).toAssn = A.toAssn.measurePre r M upd := by
  classical
  apply Assn.ext
  funext s
  by_cases hr : Function.Injective (r s)
  · simp [toAssn, measureExactPreSource, Assn.mask, hr]
  · simp [toAssn, measureExactPreSource, Assn.mask, hr,
      Assn.measurePre_op_of_not_dist _ r M upd hr]

theorem measureAll_domainEntails_exact (A : CQAssertion σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) :
    (A.measureAllPreSource r M upd).DomainEntails (A.measureExactPreSource r M upd) := by
  refine ⟨fun s h => ⟨trivial, h.2.1⟩, ?_⟩
  intro s h
  have he := A.measureAllPreSource_le r M upd s
  change ((A.measureAllPreSource r M upd).quantum.mask
    (fun t => (A.measureAllPreSource r M upd).classical t ∧
      (A.measureAllPreSource r M upd).defined t)).op s ≤ _ at he
  rw [Assn.mask_op_of_pos (φ := fun t =>
    (A.measureAllPreSource r M upd).classical t ∧
      (A.measureAllPreSource r M upd).defined t) h] at he
  exact he

end Qhl.CQAssertion
