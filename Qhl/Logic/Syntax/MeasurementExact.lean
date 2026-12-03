import Qhl.Logic.Syntax.Unitary
import Qhl.Logic.Syntax.Measurement
import Qhl.Logic.Syntax.Conditional

/-! Exact all-outcome measurement. Outcome substitution may change a child's
signature. Every guarded child is explicitly extended to the common ambient
signature before applying the Kraus connective. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
attribute [local instance] Classical.propDecidable
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {S : Signature σT L} {m k : ℕ}

noncomputable def measureExactPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :
    QuantumPredicate σT D (fun _ => univ) :=
  .kraus (measurementModifier r M) fun j =>
    .extend ((A.guardedChild ψ).subst (upd j)) (fun _ => subset_univ _)

@[simp] theorem defined_measureExactPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) (σ : σT) :
    (A.measureExactPre ψ r M upd).Defined σ ↔ Function.Injective (r σ) := by
  simp only [measureExactPre, Defined, defined_subst, defined_guardedChild,
    implies_true, and_true, KrausOn.defined, measurementModifier]

theorem guardedChild_lift_op (A : QuantumPredicate σT D S) (ψ : σT → Prop) (σ : σT) :
    liftF D (subset_univ _) ((A.guardedChild ψ).eval σ) =
      (A.toSource ψ).toAssn.op σ := by
  by_cases hψ : ψ σ <;> by_cases hd : A.Defined σ <;>
    simp [eval_guardedChild, CQAssertion.toAssn, toSource, Assn.mask,
      hψ, hd, liftF_zero]

/-- The residual formula is exactly the guarded measurement transformer,
including outcomes with an undefined requested predicate. -/
theorem eval_measureExactPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT)
    (σ : σT) (hr : Function.Injective (r σ)) :
    (A.measureExactPre ψ r M upd).eval σ =
      ((A.toSource ψ).toAssn.measurePre r M upd).op σ := by
  simp only [measureExactPre, eval, measurementModifier_eval r M σ hr,
    LinearMap.adjoint_adjoint, eval_subst, guardedChild_lift_op]
  exact (Assn.measurePre_op_of_dist _ _ _ _ hr).symm

theorem toSource_measureExactPre_eqv (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :
    CQAssertion.Eqv ((A.measureExactPre ψ r M upd).toSource (fun _ => True))
      ((A.toSource ψ).measureExactPreSource r M upd) := by
  apply (CQAssertion.eqv_iff _ _).mpr
  refine ⟨fun _ => Iff.rfl, fun σ _ => ⟨?_, ?_⟩⟩
  · exact defined_measureExactPre A ψ r M upd σ
  · intro hd
    have hr := (defined_measureExactPre A ψ r M upd σ).mp hd
    rw [toSource_op_of_defined _ _ _ hd, QuantumPredicate.liftF_self]
    exact eval_measureExactPre A ψ r M upd σ hr

theorem measureExactDeriv (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    TotDerivable ((A.measureExactPre ψ r M x.set).toSource (fun _ => True))
      (.measure m k r M x.set) (A.toSource ψ) :=
  .conseq (toSource_measureExactPre_eqv A ψ r M x.set).1
    (.measureExact r M x (A.toSource ψ)) (CQAssertion.entails_refl _)

theorem measureExactSound (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    validTot ((A.measureExactPre ψ r M x.set).toSource (fun _ => True)).toAssn
      (.measure m k r M x.set) (A.toSource ψ).toAssn :=
  (measureExactDeriv A ψ r M x).sound

/-- All outcomes use the non-strict mask of the outcome-dependent conjunct. -/
noncomputable def measureMaskedPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) :
    QuantumPredicate σT D (fun _ => univ) :=
  (.extend (A.lazyMask ψ) (fun _ => subset_univ _) : QuantumPredicate σT D _).measureAllPre r M upd

@[simp] theorem defined_measureMaskedPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT) (σ : σT) :
    (A.measureMaskedPre ψ r M upd).Defined σ ↔
      Function.Injective (r σ) ∧ ∀ j, ψ (upd j σ) → A.Defined (upd j σ) := by
  rw [measureMaskedPre, defined_measureAllPre]
  change (_ ∧ ∀ j, (A.lazyMask ψ).Defined (upd j σ)) ↔ _
  simp only [defined_lazyMask]

/-- On its actual domain, the masked transformer agrees with the source
measurement, including outcomes where the classical mask is false. -/
theorem eval_measureMaskedPre (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (upd : Fin m → σT → σT)
    (σ : σT) (hr : Function.Injective (r σ))
    (hd : ∀ i, ψ (upd i σ) → A.Defined (upd i σ)) :
    (A.measureMaskedPre ψ r M upd).eval σ =
      ((A.toSource ψ).toAssn.measurePre r M upd).op σ := by
  rw [measureMaskedPre, eval_measureAllPre _ r M upd σ hr,
    Assn.measurePre_op_of_dist _ r M upd (σ := σ) hr]
  apply Finset.sum_congr rfl
  intro i _
  have he : (A.lazyMask ψ).eval (upd i σ) = (A.guardedChild ψ).eval (upd i σ) := by
    by_cases h : ψ (upd i σ) <;>
      simp only [eval_lazyMask, eval_guardedChild, h, hd i, and_self,
        false_and, if_true, if_false]
  rw [eval_extend, he, guardedChild_lift_op]

/-- All-outcome classical and domain premises suffice for the masked
measurement transformer. Undefined outcome predicates are never discarded. -/
theorem measureAllPreSource_entails_masked (A : QuantumPredicate σT D S)
    (φ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ s, QMeasure m (TSpace D (r s))) (upd : Fin m → σT → σT) :
    ((A.toSource φ).measureAllPreSource r M upd).DomainEntails
      ((A.measureMaskedPre φ r M upd).toSource (fun _ => True)) := by
  constructor
  · intro s h
    exact ⟨trivial, (defined_measureMaskedPre _ _ _ _ _ _).mpr
      ⟨h.2.1, fun j _ => h.2.2 j⟩⟩
  · intro s h
    have hd := (defined_measureMaskedPre A φ r M upd s).mpr
      ⟨h.2.1, fun j _ => h.2.2 j⟩
    change ((A.toSource φ).quantum.measurePre r M upd).op s ≤
      ((A.measureMaskedPre φ r M upd).toSource (fun _ => True)).quantum.op s
    rw [toSource_op_of_defined _ _ _ hd, QuantumPredicate.liftF_self,
      measureMaskedPre, eval_measureAllPre _ r M upd s h.2.1,
      Assn.measurePre_op_of_dist _ r M upd (σ := s) h.2.1]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    have hc : φ (upd j s) := h.1 j
    rw [eval, eval_lazyMask, if_pos hc]
    erw [toSource_op_of_defined A φ (upd j s) (h.2.2 j)]

theorem measureMaskedDeriv (A : QuantumPredicate σT D S)
    (ψ : σT → Prop) (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ))) (x : SourceVariable σT (Fin m)) :
    TotDerivable ((A.measureMaskedPre ψ r M x.set).toSource (fun _ => True))
      (.measure m k r M x.set) (A.toSource ψ) := by
  let C : QuantumPredicate σT D (fun _ => univ) :=
    .extend (A.lazyMask ψ) (fun _ => subset_univ _)
  have h := measureAllDeriv C (fun _ => True) r M x
  have allTrue : (fun s : σT => ∀ _ : Fin m, True) = (fun _ : σT => True) := by simp
  rw [allTrue] at h
  have masked : TotDerivable ((C.measureAllPre r M x.set).toSource (fun _ => True))
      (.measure m k r M x.set) ((A.toSource (fun _ => True)).lazyMask ψ) := by
    refine .conseqDomain (CQAssertion.domainEntails_refl _) h ⟨?_, ?_⟩
    · intro s hs
      exact ⟨trivial, (defined_lazyMask A ψ s).mp hs.2⟩
    · intro s hs
      rw [toSource_op_of_defined C _ s hs.2, QuantumPredicate.liftF_self]
      change liftF D (subset_univ _) ((A.lazyMask ψ).eval s) ≤
        ((A.toSource (fun _ => True)).quantum.mask ψ).op s
      by_cases hb : ψ s
      · rw [eval_lazyMask, if_pos hb, Assn.mask_op_of_pos hb,
          toSource_op_of_defined _ _ _ ((defined_lazyMask A ψ s).mp hs.2 hb)]
      · rw [eval_lazyMask, if_neg hb, liftF_zero, Assn.mask_op_of_neg hb]
  refine .conseqDomain (CQAssertion.domainEntails_refl _) (.maskLazy ψ masked) ?_
  exact ⟨fun _ hs => ⟨hs.1.2, hs.2⟩, fun _ _ => le_rfl⟩

end Qhl.Syntax.QuantumPredicate
