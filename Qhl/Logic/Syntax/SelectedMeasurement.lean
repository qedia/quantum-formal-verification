import Qhl.Logic.Syntax.Measurement

/-! Selected-outcome reasoning retains strict formula operands for every
outcome. The total-operand bridge below is used by bounded RUS. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*} {m k : ℕ}

noncomputable def selectedPre (A : QuantumPredicate σ D (fun _ => univ))
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) (S : σ → Fin m → Bool) :
    QuantumPredicate σ D (fun _ => univ) :=
  .kraus (measurementModifier r M)
    (fun i => (A.subst (upd i)).mask (fun s => S s i = true))

@[simp] theorem defined_selectedPre (A : QuantumPredicate σ D (fun _ => univ))
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) (S : σ → Fin m → Bool) (s : σ) :
    (A.selectedPre r M upd S).Defined s ↔
      Function.Injective (r s) ∧ ∀ i, A.Defined (upd i s) := by
  simp only [selectedPre, Defined, defined_mask, defined_subst,
    KrausOn.defined, measurementModifier]

theorem toSource_selectedPre_of_total (A : QuantumPredicate σ D (fun _ => univ))
    (hA : ∀ s, A.Defined s) (φ : σ → Prop)
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) (S : σ → Fin m → Bool) :
    (A.selectedPre r M upd S).toSource (fun s => ∀ i, S s i = true → φ (upd i s)) =
      (A.toSource φ).measureSelectedPreSource r M upd S := by
  classical
  have lift_self (B : EndM D univ) : liftF D (subset_univ _) B = B := by
    apply liftF_injective D (subset_univ (univ : Finset L))
    exact liftF_liftF D _ _ _
  unfold toSource CQAssertion.measureSelectedPreSource
  congr 1
  · funext s
    exact propext (by simp only [defined_selectedPre, hA, implies_true, and_true])
  · apply Assn.ext
    funext s
    dsimp only
    by_cases hr : Function.Injective (r s)
    · rw [if_pos ((defined_selectedPre A r M upd S s).mpr ⟨hr, fun i => hA _⟩),
        dif_pos hr]
      simp only [lift_self, selectedPre, eval, measurementModifier_eval _ _ s hr,
        LinearMap.adjoint_adjoint, eval_mask, eval_subst, hA, if_true]
    · rw [if_neg (by simp only [defined_selectedPre, hr, false_and, not_false_eq_true]),
        dif_neg hr]


/-- Derived selected measurement, with explicit syntax at both cuts. -/
theorem selectedDeriv (A : QuantumPredicate σ D (fun _ => univ))
    (hA : ∀ s, A.Defined s) (φ : σ → Prop)
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (x : SourceVariable σ (Fin m)) (S : σ → Fin m → Bool)
    (hS : ∀ i s, S (x.set i s) = S s) :
    TotDerivable
      ((A.selectedPre r M x.set S).toSource (fun s => ∀ i, S s i = true → φ (x.set i s)))
      (.measure m k r M x.set) (A.toSource φ) := by
  rw [toSource_selectedPre_of_total A hA]
  exact .conseq (CQAssertion.entails_refl _)
    (.measureSelected r M x S (A.toSource φ) hS (fun s _ _ i => hA (x.set i s)))
    ⟨fun _ h => h.1, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩

end Qhl.Syntax.QuantumPredicate
