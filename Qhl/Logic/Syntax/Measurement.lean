import Qhl.Logic.Syntax.Unitary
import Qhl.Logic.Syntax.Mask
import Qhl.Logic.Syntax.Register
import Qhl.Logic.Source.RulesSoundness

/-! Strict all-outcome measurement on recursive predicates. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {m k : ℕ}

/-- Actual measurement operators, in the predicate direction `Fᵢ = Mᵢ†`. -/
noncomputable def measurementModifier (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) :
    KrausOn (D := D) m (fun _ : σT => univ) := by
  classical
  exact {
    arity := k
    register := r
    support_le _ := subset_univ _
    op σ i := if hr : Function.Injective (r σ) then
      LinearMap.adjoint ((⟨r σ, hr⟩ : Reg L k).op D ((M σ).M i)) else 0
    bound σ hr := by
      simp only [dif_pos hr]
      change (∑ i, LinearMap.adjoint ((⟨r σ, hr⟩ : Reg L k).op D ((M σ).M i)) ∘ₗ
        LinearMap.adjoint (LinearMap.adjoint
          ((⟨r σ, hr⟩ : Reg L k).op D ((M σ).M i)))) ≤ 1
      simp only [LinearMap.adjoint_adjoint]
      exact le_of_eq (Reg.op_isQMeasure (D := D) (⟨r σ, hr⟩ : Reg L k)
        (M := fun i : Fin m => (M σ).M i) (M σ).complete)
  }

@[simp] theorem measurementModifier_eval (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (σ : σT)
    (hr : Function.Injective (r σ)) (i : Fin m) :
    (measurementModifier r M).eval σ i =
      LinearMap.adjoint (regLift (D := D) ⟨r σ, hr⟩ ((M σ).M i)) := by
  simp only [measurementModifier, KrausOn.eval, dif_pos hr, regLift, adjoint_liftF]
  rfl

namespace QuantumPredicate

noncomputable def measureAllPre (A : QuantumPredicate σT D (fun _ => univ))
    (r : RegExpr σT L k) (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (upd : Fin m → σT → σT) : QuantumPredicate σT D (fun _ => univ) :=
  .kraus (measurementModifier r M) (fun i => A.subst (upd i))

@[simp] theorem defined_measureAllPre (A : QuantumPredicate σT D (fun _ => univ))
    (r : RegExpr σT L k) (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (upd : Fin m → σT → σT) (σ : σT) :
    (A.measureAllPre r M upd).Defined σ ↔
      Function.Injective (r σ) ∧ ∀ i, A.Defined (upd i σ) := by
  simp only [measureAllPre, Defined, defined_subst, KrausOn.defined, measurementModifier]

theorem eval_measureAllPre (A : QuantumPredicate σT D (fun _ => univ))
    (r : RegExpr σT L k) (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (upd : Fin m → σT → σT) (σ : σT) (hr : Function.Injective (r σ)) :
    (A.measureAllPre r M upd).eval σ =
      ∑ i, LinearMap.adjoint (regLift ⟨r σ, hr⟩ ((M σ).M i)) ∘ₗ
        A.eval (upd i σ) ∘ₗ regLift ⟨r σ, hr⟩ ((M σ).M i) := by
  simp only [measureAllPre, eval, eval_subst, measurementModifier_eval r M σ hr,
    LinearMap.adjoint_adjoint]

/-- The bridge is on-domain: undefined total extensions need not coincide. -/
theorem toSource_measureAllPre_op (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT)
    (σ : σT) (hd : Function.Injective (r σ) ∧ ∀ i, A.Defined (upd i σ)) :
    ((A.measureAllPre r M upd).toSource (fun σ => ∀ i, φ (upd i σ))).quantum.op σ =
      ((A.toSource φ).measureAllPreSource r M upd).quantum.op σ := by
  rw [toSource_op_of_defined _ _ _ ((defined_measureAllPre A r M upd σ).mpr hd), liftF_self]
  change (A.measureAllPre r M upd).eval σ = ((A.toSource φ).quantum.measurePre r M upd).op σ
  rw [eval_measureAllPre A r M upd σ hd.1, Assn.measurePre_op_of_dist _ _ _ _ hd.1]
  apply Finset.sum_congr rfl
  intro i _
  rw [toSource_op_of_defined A φ (upd i σ) (hd.2 i), liftF_self]

theorem toSource_measureAllPre_eqv (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :
    CQAssertion.Eqv
      ((A.measureAllPre r M upd).toSource (fun σ => ∀ i, φ (upd i σ)))
      ((A.toSource φ).measureAllPreSource r M upd) := by
  apply (CQAssertion.eqv_iff _ _).mpr
  refine ⟨fun _ => Iff.rfl, fun σ _ => ⟨?_, ?_⟩⟩
  · exact defined_measureAllPre A r M upd σ
  · intro hd
    exact toSource_measureAllPre_op A φ r M upd σ
      ((defined_measureAllPre A r M upd σ).mp hd)

/-- Total operands make the otherwise irrelevant off-domain extensions agree. -/
theorem toSource_measureAllPre_of_total (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT)
    (hA : ∀ σ, A.Defined σ) :
    (A.measureAllPre r M upd).toSource (fun σ => ∀ i, φ (upd i σ)) =
      (A.toSource φ).measureAllPreSource r M upd := by
  classical
  have hop := toSource_measureAllPre_op A φ r M upd
  unfold toSource CQAssertion.measureAllPreSource
  congr 1
  · funext σ
    exact propext (defined_measureAllPre A r M upd σ)
  · apply Assn.ext
    funext σ
    by_cases hr : Function.Injective (r σ)
    · exact hop σ ⟨hr, fun i => hA (upd i σ)⟩
    · change (if (A.measureAllPre r M upd).Defined σ then _ else 0) =
        ((A.toSource φ).quantum.measurePre r M upd).op σ
      rw [Assn.measurePre_op_of_not_dist _ _ _ _ hr]
      simp only [defined_measureAllPre, hr, false_and, if_false]

/-- Classical outcome selection is a strict mask inside every substituted child. -/
noncomputable def measurementPre (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :=
  (A.mask φ).measureAllPre r M upd

theorem toSource_measurementPre_eqv (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :
    CQAssertion.Eqv ((A.measurementPre φ r M upd).toSource (fun _ => True))
      ((((A.toSource φ).withClassical (fun _ => True)).quantumMask φ).measureAllPreSource
        r M upd) := by
  have h := toSource_measureAllPre_eqv (A.mask φ) (fun _ => True) r M upd
  rw [toSource_mask] at h
  have hc : (fun σ : σT => ∀ _ : Fin m, True) = (fun _ : σT => True) := by simp
  rw [hc] at h
  exact h

theorem toSource_measurementPre_of_total (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT)
    (hA : ∀ σ, A.Defined σ) :
    (A.measurementPre φ r M upd).toSource (fun _ => True) =
      ((((A.toSource φ).withClassical (fun _ => True)).quantumMask φ).measureAllPreSource
        r M upd) := by
  have h := toSource_measureAllPre_of_total (A.mask φ) (fun _ => True) r M upd
    (fun σ => (defined_mask A φ σ).mpr (hA σ))
  rw [toSource_mask] at h
  have hc : (fun σ : σT => ∀ _ : Fin m, True) = (fun _ : σT => True) := by simp
  rw [hc] at h
  exact h

theorem measureAllDeriv (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    TotDerivable ((A.measureAllPre r M x.set).toSource (fun σ => ∀ i, φ (x.set i σ)))
      (.measure m k r M x.set) (A.toSource φ) :=
  .conseq (toSource_measureAllPre_eqv A φ r M x.set).1
    (.measureAll r M x _) (CQAssertion.entails_refl _)

theorem measurementDeriv (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    TotDerivable ((A.measurementPre φ r M x.set).toSource (fun _ => True))
      (.measure m k r M x.set) (A.toSource φ) := by
  refine .conseq (toSource_measurementPre_eqv A φ r M x.set).1
    (.mask φ (.measureAll r M x (((A.toSource φ).withClassical (fun _ => True)).quantumMask φ))) ?_
  exact ⟨fun _ h => h.2, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩

theorem measurementSound (A : QuantumPredicate σT D (fun _ => univ))
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    validTot ((A.measurementPre φ r M x.set).toSource (fun _ => True)).toAssn
      (.measure m k r M x.set) (A.toSource φ).toAssn :=
  (measurementDeriv A φ r M x).sound

end QuantumPredicate
end Qhl.Syntax
