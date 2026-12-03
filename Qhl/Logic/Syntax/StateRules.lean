import Qhl.Logic.Syntax.AssertionTransformers
import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.Syntax.OperatorSymbols
import Qhl.HSpace.CoherentEffect

/-! Formula-facing pure-state rules. Formula interpretation is used only to
discharge the local gate premise; sequence and loops remain source derivations. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

namespace QuantumPredicate

/-- Consequence compares formula domains and their interpreted local effects.
The conclusion is the common source entailment, not a second proof judgment. -/
theorem domainEntails_of_eval (A B : QuantumPredicate σ D (fun _ => univ))
    (φ ψ : σ → Prop)
    (hc : ∀ s, φ s ∧ A.Defined s → ψ s ∧ B.Defined s)
    (hq : ∀ s, φ s ∧ A.Defined s → A.eval s ≤ B.eval s) :
    (A.toSource φ).DomainEntails (B.toSource ψ) := by
  refine ⟨hc, ?_⟩
  intro s hs
  rw [toSource_op_of_defined A φ s hs.2,
    toSource_op_of_defined B ψ s (hc s hs).2]
  exact (liftF_le_liftF_iff D (subset_univ (univ : Finset L)) _ _).mpr (hq s hs)

/-- A local map identity transports a sandwich constructor without exposing
its operand. The operand may have a partial domain. -/
theorem sandwich_unitaryPre {k : ℕ} {r : RegExpr σ L k}
    {U : ∀ s, UnitaryOp (TSpace D (r s))}
    {A : QuantumPredicate σ D (fun _ => univ)} {φ : σ → Prop}
    {T T' : σ → EndM D univ}
    {hT : ∀ s, T s ∘ₗ LinearMap.adjoint (T s) ≤ 1}
    {hT' : ∀ s, T' s ∘ₗ LinearMap.adjoint (T' s) ≤ 1}
    (hact : ∀ s, φ s → ∃ hi : Function.Injective (r s),
      regLift ⟨r s, hi⟩ (U s) ∘ₗ T s = T' s) :
    ((sandwich T hT A).toSource φ).DomainEntails
      (((sandwich T' hT' A).toSource φ).unitaryPreSource r U) := by
  refine ⟨fun s h => ⟨h.1, (hact s h.1).choose,
    (defined_sandwich _ _ _ _).mpr ((defined_sandwich _ _ _ _).mp h.2)⟩, ?_⟩
  intro s h
  obtain ⟨hi, he⟩ := hact s h.1
  change ((sandwich T hT A).toSource φ).quantum.op s ≤
    (((sandwich T' hT' A).toSource φ).quantum.unitaryPre r U).op s
  rw [toSource_op_of_defined _ _ _ h.2, Assn.unitaryPre_op_of_dist _ _ _ hi,
    toSource_op_of_defined (sandwich T' hT' A) φ s
      ((defined_sandwich T' hT' A s).mpr ((defined_sandwich T hT A s).mp h.2))]
  simp only [liftF_self, eval_sandwich]
  exact (unitary_coherent_pull _ (isUnitary_regLift ⟨r s, hi⟩ (U s)) _ _ he _).symm.le

/-- A total formula's semantic view needs no independently supplied effect. -/
theorem toSource_of_total {S : Signature σ L} (A : QuantumPredicate σ D S)
    (hA : ∀ s, A.Defined s) (φ : σ → Prop) :
    A.toSource φ = CQAssertion.ofAssn (A.toSource φ).quantum φ := by
  unfold toSource CQAssertion.ofAssn
  congr 1
  funext s
  exact propext ⟨fun _ => trivial, fun _ => hA s⟩

/-- A total formula agrees with a supplied mathematical effect family in all
three source components. This lemma constructs no formula and proves no program. -/
theorem toSource_eq_of_eval (A : QuantumPredicate σ D (fun _ => univ))
    (hA : ∀ s, A.Defined s) (B : Assn σ D)
    (he : ∀ s, A.eval s = B.op s) (φ : σ → Prop) :
    A.toSource φ = CQAssertion.ofAssn B φ := by
  unfold toSource CQAssertion.ofAssn
  congr 1
  · funext s
    exact propext ⟨fun _ => trivial, fun _ => hA s⟩
  · apply Assn.ext
    funext s
    simp only [hA s, if_true, he s]
    apply liftF_injective D (subset_univ (univ : Finset L))
    exact liftF_liftF D _ _ _

/-- A defined full-register operand needs no ambient lift in its source view. -/
theorem eval_eq_toSource_op (A : QuantumPredicate σ D (fun _ => univ))
    (φ : σ → Prop) (s : σ) (hA : A.Defined s) :
    A.eval s = (A.toSource φ).quantum.op s := by
  rw [toSource_op_of_defined A φ s hA, liftF_self]


end QuantumPredicate

namespace FormalState

/-- Mathematical endpoint characterization at the semantic boundary. Program
composition itself uses the original state formula. -/
theorem toSource_eq_of_eval (s : FormalState σ D (fun _ => univ))
    (v : σ → HS D univ) (hnorm : ∀ x, ‖v x‖ = 1)
    (hexists : ∀ x, s.Exists x) (heval : ∀ x, s.eval x = v x) (φ : σ → Prop) :
    (QuantumPredicate.state s).toSource φ = CQAssertion.ofAssn (Assn.ofStateFam v hnorm) φ :=
  QuantumPredicate.toSource_eq_of_eval (QuantumPredicate.state s)
    (fun x => ⟨hexists x, (heval x) ▸ hnorm x⟩) _
    (fun x => by simp only [QuantumPredicate.eval, heval, Assn.ofStateFam_op]) φ

end FormalState

namespace AssertionFormula

/-- On its domain a complete formula has its ambient interpreted effect. -/
theorem toSource_op_of_defined (A : AssertionFormula σ D) (s : σ)
    (h : A.quantum.Defined s) :
    A.toSource.quantum.op s = A.ambient.quantum.eval s :=
  QuantumPredicate.toSource_op_of_defined A.quantum A.classical.eval s h

/-- Consequence for complete formulas, with mathematical premises on their
ambient effects. Definedness is preserved under the active input condition. -/
theorem domainEntails_of_eval (A B : AssertionFormula σ D)
    (hc : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      B.classical.eval s ∧ B.quantum.Defined s)
    (hq : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      liftF D (subset_univ _) (A.quantum.eval s) ≤
        liftF D (subset_univ _) (B.quantum.eval s)) :
    A.toSource.DomainEntails B.toSource := by
  refine ⟨hc, ?_⟩
  intro s hs
  change (A.quantum.toSource A.classical.eval).quantum.op s ≤
    (B.quantum.toSource B.classical.eval).quantum.op s
  rw [QuantumPredicate.toSource_op_of_defined _ _ _ hs.2,
    QuantumPredicate.toSource_op_of_defined _ _ _ (hc s hs).2]
  exact hq s hs

/-- The same consequence interface with ambient effects exposed directly. -/
theorem domainEntails_of_ambient_eval (A B : AssertionFormula σ D)
    (hc : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      B.classical.eval s ∧ B.quantum.Defined s)
    (hq : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      A.ambient.quantum.eval s ≤ B.ambient.quantum.eval s) :
    A.toSource.DomainEntails B.toSource :=
  domainEntails_of_eval A B hc hq

/-- A local gate between complete assertions. The mathematical obligation compares
ambient extensions of their quantum operands, under the input condition and domain. -/
theorem unitary_formula {k : ℕ} (r : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (r s))) (A B : AssertionFormula σ D)
    (hc : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      B.classical.eval s ∧ B.quantum.Defined s)
    (hr : ∀ s, A.classical.eval s ∧ A.quantum.Defined s → Function.Injective (r s))
    (hq : ∀ s (h : A.classical.eval s ∧ A.quantum.Defined s),
      liftF D (subset_univ _) (A.quantum.eval s) ≤
      LinearMap.adjoint (regLift ⟨r s, hr s h⟩ (U s)) ∘ₗ
        liftF D (subset_univ _) (B.quantum.eval s) ∘ₗ regLift ⟨r s, hr s h⟩ (U s)) :
    TotDerivable A.toSource (.unitary k r U) B.toSource := by
  refine .conseqDomain ⟨?_, ?_⟩ (.unitary r U B.toSource)
    (CQAssertion.domainEntails_refl _)
  · intro s h
    exact ⟨(hc s h).1, hr s h, (hc s h).2⟩
  · intro s h
    change (A.quantum.toSource A.classical.eval).quantum.op s ≤
      (B.toSource.quantum.unitaryPre r U).op s
    rw [Assn.unitaryPre_op_of_dist _ _ _ (hr s h)]
    change (A.quantum.toSource A.classical.eval).quantum.op s ≤
      LinearMap.adjoint _ ∘ₗ (B.quantum.toSource B.classical.eval).quantum.op s ∘ₗ _
    rw [QuantumPredicate.toSource_op_of_defined _ _ _ h.2,
      QuantumPredicate.toSource_op_of_defined _ _ _ (hc s h).2]
    exact hq s h

/-- All-outcome measurement between complete formulas. Clients supply the
preserved classical conditions, operand domains and mathematical Born effect. -/
theorem measureAll_formula {m k : ℕ} (r : RegExpr σ L k)
    (M : ∀ s, QMeasure m (TSpace D (r s))) (x : SourceVariable σ (Fin m))
    (A B : AssertionFormula σ D)
    (hc : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      ∀ i, B.classical.eval (x.set i s) ∧ B.quantum.Defined (x.set i s))
    (hr : ∀ s, A.classical.eval s ∧ A.quantum.Defined s → Function.Injective (r s))
    (hq : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      A.toSource.quantum.op s ≤ (B.toSource.quantum.measurePre r M x.set).op s) :
    TotDerivable A.toSource (.measure m k r M x.set) B.toSource := by
  have pre : A.toSource.DomainEntails (B.toSource.measureAllPreSource r M x.set) := by
    constructor
    · intro s h
      exact ⟨fun i => (hc s h i).1, hr s h, fun i => (hc s h i).2⟩
    · exact hq
  exact TotDerivable.conseqDomain
    (A' := B.toSource.measureAllPreSource r M x.set) (B' := B.toSource)
    pre (TotDerivable.measureAll r M x B.toSource) (CQAssertion.domainEntails_refl _)

/-- Reset between complete formulas with its existing mathematical effect
transformer; the supplied postcondition retains its classical and domain parts. -/
theorem initialization_formula (S : σ → Finset L) (A B : AssertionFormula σ D)
    (hc : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      B.classical.eval s ∧ B.quantum.Defined s)
    (hq : ∀ s, A.classical.eval s ∧ A.quantum.Defined s →
      A.toSource.quantum.op s ≤ (B.toSource.quantum.initPre S).op s) :
    TotDerivable A.toSource (.init S) B.toSource := by
  have pre : A.toSource.DomainEntails (B.toSource.initPreSource S) := ⟨hc, hq⟩
  exact TotDerivable.conseqDomain (A' := B.toSource.initPreSource S) (B' := B.toSource)
    pre (TotDerivable.initProg S B.toSource) (CQAssertion.domainEntails_refl _)

end AssertionFormula

namespace QuantumPredicate

/-- Equal state vectors transport normalization. Only structural existence and
the classical condition remain separate premises, including on partial domains. -/
theorem state_entails (v w : FormalState σ D (fun _ => univ)) (φ ψ : σ → Prop)
    (hc : ∀ s, φ s → ψ s)
    (he : ∀ s, φ s → (v.Exists s ↔ w.Exists s))
    (ha : ∀ s, φ s → v.eval s = w.eval s) :
    ((state v).toSource φ).Entails ((state w).toSource ψ) := by
  refine ⟨hc, fun s hs => ⟨?_, ?_⟩⟩
  · change (v.Exists s ∧ ‖v.eval s‖ = 1) ↔ (w.Exists s ∧ ‖w.eval s‖ = 1)
    rw [he s hs, ha s hs]
  · intro hv
    have hw : w.Defined s := ⟨(he s hs).mp hv.1, (ha s hs) ▸ hv.2⟩
    rw [toSource_op_of_defined (state v) φ s hv, toSource_op_of_defined (state w) ψ s hw]
    simp only [QuantumPredicate.eval, ha s hs, le_refl]

/-- State consequence on the active source domain does not require the reverse
domain implication used by strict entailment. -/
theorem state_domainEntails (v w : FormalState σ D (fun _ => univ)) (φ ψ : σ → Prop)
    (hc : ∀ s, φ s → ψ s)
    (he : ∀ s, φ s → v.Exists s → w.Exists s)
    (ha : ∀ s, φ s → v.eval s = w.eval s) :
    ((state v).toSource φ).DomainEntails ((state w).toSource ψ) := by
  apply domainEntails_of_eval
  · intro s h
    exact ⟨hc s h.1, he s h.1 h.2.1, (ha s h.1) ▸ h.2.2⟩
  · intro s h
    simp only [QuantumPredicate.eval, ha s h.1, le_refl]

/-- The common backward condition for a state-action proof. Unitarity transports
normalization from the input; structural existence of the output remains required. -/
theorem state_unitaryPre {k : ℕ} (r : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (r s)))
    (v w : FormalState σ D (fun _ => univ)) (φ ψ : σ → Prop)
    (hc : ∀ s, φ s → ψ s)
    (hr : ∀ s, φ s → Function.Injective (r s))
    (he : ∀ s, φ s → v.Defined s → w.Exists s)
    (ha : ∀ s (h : φ s), regLift ⟨r s, hr s h⟩ (U s) (v.eval s) = w.eval s) :
    ((QuantumPredicate.state v).toSource φ).DomainEntails
      (((QuantumPredicate.state w).toSource ψ).unitaryPreSource r U) := by
  have hw (s : σ) (h : φ s) (hv : v.Defined s) : w.Defined s := by
    refine ⟨he s h hv, ?_⟩
    rw [← ha s h]
    exact norm_eq_one_of_isUnitary (isUnitary_regLift ⟨r s, hr s h⟩ (U s)) hv.2
  refine ⟨fun s h => ⟨hc s h.1, hr s h.1, hw s h.1 h.2⟩, ?_⟩
  intro s h
  change ((state v).toSource φ).quantum.op s ≤
    (((state w).toSource ψ).quantum.unitaryPre r U).op s
  rw [toSource_op_of_defined _ _ _ h.2, Assn.unitaryPre_op_of_dist _ _ _ (hr s h.1),
    toSource_op_of_defined (state w) ψ s (hw s h.1 h.2)]
  simp only [QuantumPredicate.eval, liftF_self]
  exact (adjoint_conj_outerLM_state ⟨r s, hr s h.1⟩ (U s) (ha s h.1)).symm.le

/-- Strict state transport keeps both directions of the structural domain.
The gate action supplies normalization equivalence, including for nonunit vectors. -/
theorem state_unitaryEntails {k : ℕ} (r : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (r s)))
    (v w : FormalState σ D (fun _ => univ)) (φ ψ : σ → Prop)
    (hc : ∀ s, φ s → ψ s)
    (he : ∀ s, φ s → (v.Exists s ↔ w.Exists s))
    (ha : ∀ s, φ s → ∃ hi : Function.Injective (r s),
      regLift ⟨r s, hi⟩ (U s) (v.eval s) = w.eval s) :
    ((state v).toSource φ).Entails (((state w).toSource ψ).unitaryPreSource r U) := by
  have hn (s : σ) (h : φ s) : ‖w.eval s‖ = ‖v.eval s‖ := by
    rw [← (ha s h).choose_spec]
    exact (LinearMap.norm_map_iff_inner_map_map _).mpr
      (isUnitary_regLift ⟨r s, (ha s h).choose⟩ (U s)).isIsometryOp _
  have hd := state_unitaryPre r U v w φ ψ hc (fun s h => (ha s h).choose)
    (fun s h hv => (he s h).mp hv.1) (fun s h => (ha s h).choose_spec)
  refine ⟨hc, fun s h => ⟨⟨fun hv => (hd.1 s ⟨h, hv⟩).2, ?_⟩,
    fun hv => hd.2 s ⟨h, hv⟩⟩⟩
  intro hw
  exact ⟨(he s h).mpr hw.2.1, (hn s h) ▸ hw.2.2⟩

/-- A one-gate rule for structured pure-state predicates. Its only quantum
premise is the action of that gate on the independently specified vectors. -/
theorem unitary_stateFormula {k : ℕ} (r : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (r s)))
    (v w : FormalState σ D (fun _ => univ))
    (φ : ClassicalFormula σ D) (hr : ∀ s, φ.eval s → Function.Injective (r s))
    (ha : ∀ s (h : φ.eval s), regLift ⟨r s, hr s h⟩ (U s) (v.eval s) = w.eval s)
    (hB : ∀ s, w.Exists s := by intros; simp) :
    TotDerivable ((QuantumPredicate.state v).toSource φ.eval) (.unitary k r U)
      ((QuantumPredicate.state w).toSource φ.eval) := by
  exact .conseqDomain
    (state_unitaryPre r U v w φ.eval φ.eval (fun _ h => h) hr (fun s _ _ => hB s) ha)
    (.unitary r U _) (CQAssertion.domainEntails_refl _)

end QuantumPredicate

/-- An independently supplied total mathematical effect with a classical formula. -/
noncomputable def effect (A : Assn σ D) (φ : ClassicalFormula σ D) : AssertionFormula σ D :=
  ⟨φ, fun _ => univ, effectFamilyParameter univ A.op A.isEffect⟩

@[simp] theorem effect_classical (A : Assn σ D) (φ : ClassicalFormula σ D) :
    (effect A φ).classical = φ := rfl

@[simp] theorem effect_defined (A : Assn σ D) (φ : ClassicalFormula σ D) (s : σ) :
    (effect A φ).quantum.Defined s :=
  defined_effectFamilyParameter univ A.op A.isEffect s

theorem effect_eval (A : Assn σ D) (φ : ClassicalFormula σ D) (s : σ) :
    (effect A φ).quantum.eval s = A.op s :=
  eval_effectFamilyParameter univ A.op A.isEffect s

theorem effect_ambient_eval (A : Assn σ D) (φ : ClassicalFormula σ D) (s : σ) :
    (effect A φ).ambient.quantum.eval s = A.op s := by
  rw [AssertionFormula.eval_ambient]
  change liftF D (show (univ : Finset L) ⊆ univ from subset_rfl)
    (A.op s) = A.op s
  exact QuantumPredicate.liftF_self (A.op s)

theorem effect_source (A : Assn σ D) (φ : ClassicalFormula σ D) :
    (effect A φ).toSource = CQAssertion.ofAssn A φ.eval :=
  QuantumPredicate.toSource_eq_of_eval _
    (defined_effectFamilyParameter univ A.op A.isEffect) A (fun _ => rfl) φ.eval

end Qhl.Syntax
