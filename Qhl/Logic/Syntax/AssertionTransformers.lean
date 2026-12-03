import Qhl.Logic.Syntax.AssertionFormula

/-! Structural transformers for public formula endpoints. These never reify a
complete interpreted assertion as an atomic predicate. -/
namespace Qhl.Syntax
open Finset
attribute [local instance] Classical.propDecidable
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type*}

namespace AssertionFormula

theorem toSource_subst (A : AssertionFormula σ D) (f : σ → σ) :
    (A.subst f).toSource = A.toSource.subst f := by
  have hc : (A.classical.subst f).eval = fun s => A.classical.eval (f s) := by
    funext s
    exact propext (ClassicalFormula.eval_subst _ _ _)
  change (A.quantum.subst f).toSource (A.classical.subst f).eval = _
  rw [hc, QuantumPredicate.toSource_subst]
  rfl

@[simp] theorem defined_withClassical (A : AssertionFormula σ D)
    (φ : ClassicalFormula σ D) (s : σ) :
    (A.withClassical φ).quantum.Defined s ↔ A.quantum.Defined s := Iff.rfl

/-- Substitution preserves the full operand domain at the updated store. -/
theorem defined_subst (A : AssertionFormula σ D) (f : σ → σ) (s : σ) :
    (A.subst f).quantum.Defined s ↔ A.quantum.Defined (f s) :=
  QuantumPredicate.defined_subst A.quantum f s

theorem toSource_withClassical (A : AssertionFormula σ D) (φ : ClassicalFormula σ D) :
    (A.withClassical φ).toSource = A.toSource.withClassical φ.eval := rfl

/-- Explicit ambient extension preserves the operand syntax as a child node. -/
abbrev ambient (A : AssertionFormula σ D) : AssertionFormula σ D :=
  ⟨A.classical, fun _ => univ, .extend A.quantum (fun _ => subset_univ _)⟩

@[simp] theorem eval_ambient (A : AssertionFormula σ D) (s : σ) :
    A.ambient.quantum.eval s = liftF D (subset_univ _) (A.quantum.eval s) := rfl

/-- Classical decoration leaves the ambient quantum operand unchanged. -/
@[simp] theorem eval_ambient_withClassical (A : AssertionFormula σ D)
    (φ : ClassicalFormula σ D) (s : σ) :
    (A.withClassical φ).ambient.quantum.eval s = A.ambient.quantum.eval s := rfl

/-- Substitution evaluates the same ambient operand at the updated store. -/
@[simp] theorem eval_ambient_subst (A : AssertionFormula σ D) (f : σ → σ) (s : σ) :
    (A.subst f).ambient.quantum.eval s = A.ambient.quantum.eval (f s) :=
  congrArg (liftF D (subset_univ _)) (QuantumPredicate.eval_subst _ _ _)

@[simp] theorem defined_ambient (A : AssertionFormula σ D) (s : σ) :
    A.ambient.quantum.Defined s ↔ A.quantum.Defined s := Iff.rfl

theorem toSource_ambient (A : AssertionFormula σ D) : A.ambient.toSource = A.toSource := by
  unfold ambient toSource QuantumPredicate.toSource
  congr 1
  apply Assn.ext
  funext s
  change (if A.quantum.Defined s then liftF D (subset_univ _) (liftF D (subset_univ _) (A.quantum.eval s)) else 0) =
    (if A.quantum.Defined s then liftF D (subset_univ _) (A.quantum.eval s) else 0)
  by_cases h : A.quantum.Defined s
  · simp only [if_pos h, liftF_liftF]
  · simp only [if_neg h]

noncomputable abbrev unitaryPre (A : AssertionFormula σ D) {k : Nat}
    (r : RegExpr σ L k) (U : ∀ s, UnitaryOp (TSpace D (r s))) : AssertionFormula σ D :=
  ⟨A.classical, fun _ => univ,
    A.ambient.quantum.unitaryPre (GateOn.ofRegister r U (fun _ => subset_univ _))⟩

@[simp] theorem defined_unitaryPre (A : AssertionFormula σ D) {k : Nat}
    (r : RegExpr σ L k) (U : ∀ s, UnitaryOp (TSpace D (r s))) (s : σ) :
    (A.unitaryPre r U).quantum.Defined s ↔
      Function.Injective (r s) ∧ A.quantum.Defined s := by
  simp only [unitaryPre, QuantumPredicate.defined_unitaryPre,
    GateOn.defined_ofRegister, ambient, QuantumPredicate.defined_extend]

/-- A fixed register carries its own distinctness proof. -/
@[simp↓] theorem defined_unitaryPre_const (A : AssertionFormula σ D) {k : Nat}
    (r : Reg L k) (U : ∀ s : σ, UnitaryOp (TSpace D (RegExpr.const r s))) (s : σ) :
    (A.unitaryPre (RegExpr.const r) U).quantum.Defined s ↔ A.quantum.Defined s := by
  exact (defined_unitaryPre A (RegExpr.const r) U s).trans (and_iff_right r.inj)

theorem eval_unitaryPre (A : AssertionFormula σ D) {k : Nat}
    (r : RegExpr σ L k) (U : ∀ s, UnitaryOp (TSpace D (r s))) (s : σ)
    (hr : Function.Injective (r s)) :
    (A.unitaryPre r U).quantum.eval s =
      LinearMap.adjoint (regLift ⟨r s, hr⟩ (U s)) ∘ₗ
        liftF D (subset_univ _) (A.quantum.eval s) ∘ₗ regLift ⟨r s, hr⟩ (U s) := by
  simp only [unitaryPre, QuantumPredicate.eval_unitaryPre,
    GateOn.eval_ofRegister_univ _ _ _ hr, ambient, QuantumPredicate.eval_extend]

/-- A gate transforms the ambient operand without exposing its constructors. -/
theorem eval_ambient_unitaryPre (A : AssertionFormula σ D) {k : Nat}
    (r : RegExpr σ L k) (U : ∀ s, UnitaryOp (TSpace D (r s))) (s : σ)
    (hr : Function.Injective (r s)) :
    (A.unitaryPre r U).ambient.quantum.eval s =
      LinearMap.adjoint (regLift ⟨r s, hr⟩ (U s)) ∘ₗ
        A.ambient.quantum.eval s ∘ₗ regLift ⟨r s, hr⟩ (U s) :=
  (QuantumPredicate.liftF_self _).trans (eval_unitaryPre A r U s hr)

/- Opt-in structural evaluation; mathematical leaves remain caller-supplied. -/
attribute [qedia_formula_eval] QuantumPredicate.eval_extend QuantumPredicate.liftF_self
  QuantumPredicate.eval_subst QuantumPredicate.eval_unitaryPre GateOn.eval_ofRegister_univ

theorem toSource_unitaryPre (A : AssertionFormula σ D) {k : Nat}
    (r : RegExpr σ L k) (U : ∀ s, UnitaryOp (TSpace D (r s))) :
    (A.unitaryPre r U).toSource = A.toSource.unitaryPreSource r U := by
  change (A.ambient.quantum.unitaryPre _).toSource A.classical.eval = _
  exact (QuantumPredicate.toSource_unitaryPre
    (A.quantum.extend (fun _ => subset_univ _)) A.classical.eval r U).trans
      (congrArg (fun C => C.unitaryPreSource r U) (toSource_ambient A))

noncomputable def initializationPre (A : AssertionFormula σ D) {k : Nat}
    (r : Reg L k) : AssertionFormula σ D :=
  ⟨A.classical, fun _ => univ, A.ambient.quantum.initializationPre r⟩

theorem toSource_initializationPre (A : AssertionFormula σ D) {k : Nat} (r : Reg L k) :
    (A.initializationPre r).toSource = A.toSource.initPreSource (fun _ => r.sig) := by
  change (A.ambient.quantum.initializationPre r).toSource A.classical.eval = _
  exact (QuantumPredicate.toSource_initializationPre r
    (A.quantum.extend (fun _ => subset_univ _)) A.classical.eval).trans
      (congrArg (fun C => C.initPreSource (fun _ => r.sig)) (toSource_ambient A))

theorem toSource_measurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) :
    CQAssertion.Eqv (A.measurementPre r M upd).toSource
      (A.toSource.measureExactPreSource r M upd) :=
  A.quantum.toSource_measureExactPre_eqv A.classical.eval r M upd

/-- Strict masking retains the operand's domain even when the guard is false. -/
noncomputable abbrev mask (A : AssertionFormula σ D) (b : ClassicalFormula σ D) :
    AssertionFormula σ D := ⟨A.classical, A.signature, A.quantum.mask b.eval⟩

theorem toSource_mask (A : AssertionFormula σ D) (b : ClassicalFormula σ D) :
    (A.mask b).toSource = A.toSource.quantumMask b.eval :=
  QuantumPredicate.toSource_mask _ _ _

@[simp] theorem toSource_mask_defined (A : AssertionFormula σ D)
    (b : ClassicalFormula σ D) (s : σ) :
    (A.mask b).toSource.defined s ↔ A.toSource.defined s := by
  rw [toSource_mask]
  rfl

/-- The strict all-outcome variant retains every substituted operand domain. -/
noncomputable abbrev strictMeasurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) : AssertionFormula σ D :=
  ⟨.truth, fun _ => univ, A.ambient.quantum.measurementPre A.classical.eval r M upd⟩

@[simp] theorem defined_strictMeasurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) (s : σ) :
    (A.strictMeasurementPre r M upd).quantum.Defined s ↔
      Function.Injective (r s) ∧ ∀ i, A.quantum.Defined (upd i s) := by
  simp [strictMeasurementPre, QuantumPredicate.measurementPre, QuantumPredicate.defined_measureAllPre,
    AssertionFormula.ambient]

theorem toSource_strictMeasurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) :
    (A.strictMeasurementPre r M upd).toSource.Eqv
      (((A.toSource.withClassical (fun _ => True)).quantumMask A.classical.eval).measureAllPreSource r M upd) := by
  have h := A.ambient.quantum.toSource_measurementPre_eqv A.classical.eval r M upd
  change (A.strictMeasurementPre r M upd).toSource.Eqv
    (((A.ambient.toSource.withClassical (fun _ => True)).quantumMask A.classical.eval).measureAllPreSource r M upd) at h
  rw [toSource_ambient] at h
  exact h

/-- Exact interpretation when every operand is defined; no classical mask can
hide an undefined measurement outcome. -/
theorem toSource_strictMeasurementPre_of_total (A : AssertionFormula σ D)
    (hA : ∀ s, A.quantum.Defined s) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) :
    (A.strictMeasurementPre r M upd).toSource =
      (((A.toSource.withClassical (fun _ => True)).quantumMask A.classical.eval).measureAllPreSource r M upd) := by
  have h := A.ambient.quantum.toSource_measurementPre_of_total A.classical.eval r M upd
    (fun s => by simpa [AssertionFormula.ambient] using hA s)
  change (A.strictMeasurementPre r M upd).toSource =
    (((A.ambient.toSource.withClassical (fun _ => True)).quantumMask A.classical.eval).measureAllPreSource r M upd) at h
  rw [toSource_ambient] at h
  exact h

/-- Both branches remain explicit children, extended to the common ambient
signature. The classical condition uses the same formula guard. -/
noncomputable def branch (b : ClassicalFormula σ D) (A B : AssertionFormula σ D) :
    AssertionFormula σ D :=
  ⟨.or (.and b A.classical) (.and (.not b) B.classical), fun _ => univ,
    QuantumPredicate.commonCond b.eval A.quantum B.quantum
      (fun _ => subset_univ _) (fun _ => subset_univ _)⟩

end AssertionFormula
end Qhl.Syntax

namespace Qhl.Syntax
universe u
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type u}
namespace ClassicalFormula
/-- Boolean test as a relation symbol applied to a named parameter term. -/
def boolean (b : σ → Bool) : ClassicalFormula σ D :=
  .relation "Bool.true" (fun a : ULift.{u} Bool => a.down = true)
    (.parameter "guard" (fun s => ⟨b s⟩))

@[simp] theorem eval_boolean (b : σ → Bool) (s : σ) :
    (boolean (D := D) b).eval s ↔ b s = true := Iff.rfl

end ClassicalFormula
namespace AssertionFormula
noncomputable def branchBool (b : σ → Bool) (A B : AssertionFormula σ D) :
    AssertionFormula σ D := branch (.boolean b) A B

/-- Branch interpretation preserves the selected classical condition, domain,
and effect. This is an equality, including outside the selected domain. -/
theorem toSource_branchBool (b : σ → Bool) (A B : AssertionFormula σ D) :
    (branchBool b A B).toSource =
      { classical := fun s => if b s then A.toSource.classical s else B.toSource.classical s
        defined := fun s => if b s then A.toSource.defined s else B.toSource.defined s
        quantum := Assn.guard b A.toSource.quantum B.toSource.quantum } := by
  classical
  unfold branchBool branch
  change CQAssertion.mk _ _ _ = _
  congr 1
  · funext s
    cases hb : b s <;>
      simp [ClassicalFormula.eval, ClassicalFormula.boolean,
        ClassicalTerm.eval, toSource, QuantumPredicate.toSource, hb]
  · funext s
    cases hb : b s <;>
      simp [ClassicalFormula.eval, ClassicalFormula.boolean,
        ClassicalTerm.eval, QuantumPredicate.commonCond, QuantumPredicate.Defined,
        toSource, QuantumPredicate.toSource, hb]
  · apply Assn.ext
    funext s
    cases hb : b s <;>
      simp [ClassicalFormula.eval, ClassicalFormula.boolean,
        ClassicalTerm.eval, QuantumPredicate.commonCond, QuantumPredicate.Defined,
        QuantumPredicate.eval, toSource, QuantumPredicate.toSource, Assn.guard, hb,
        QuantumPredicate.defined_sameCond]
    all_goals
      split <;> first | exact liftF_liftF D _ _ _ | rfl

theorem branchBool_defined (b : σ → Bool) (A B : AssertionFormula σ D) (s : σ) :
    (branchBool b A B).toSource.defined s ↔
      (b s = true ∧ A.quantum.Defined s) ∨ (¬ b s = true ∧ B.quantum.Defined s) := by
  rw [toSource_branchBool]
  change (if b s then A.quantum.Defined s else B.quantum.Defined s) ↔ _
  cases b s <;> simp

theorem branchBool_classical (b : σ → Bool) (A B : AssertionFormula σ D) (s : σ) :
    (branchBool b A B).classical.eval s ↔
      (b s = true ∧ A.classical.eval s) ∨ (¬ b s = true ∧ B.classical.eval s) := Iff.rfl

/-- Masking a conditional selects the same branch, including its definedness. -/
theorem branchBool_toAssn_op (b : σ → Bool) (A B : AssertionFormula σ D)
    (s : σ) (ρ : σ → Prop) :
    ((branchBool b A B).toSource.withClassical ρ).toAssn.op s =
      if b s = true then ((A.toSource.withClassical ρ).toAssn).op s
        else ((B.toSource.withClassical ρ).toAssn).op s := by
  classical
  let C := (branchBool b A B).toSource.withClassical ρ
  have hd : C.defined s ↔ (if b s then A else B).toSource.defined s := by
    dsimp only [C, CQAssertion.withClassical]
    rw [toSource_branchBool]
    cases hb : b s <;> simp [hb]
  have hq : C.quantum.op s = (if b s then A else B).toSource.quantum.op s := by
    dsimp only [C, CQAssertion.withClassical]
    rw [toSource_branchBool]
    cases hb : b s <;> simp [Assn.guard, hb]
  have hm : C.toAssn.op s =
      (((if b s then A else B).toSource.withClassical ρ).toAssn).op s := by
    by_cases h : ρ s ∧ C.defined s
    · rw [CQAssertion.toAssn_op_of_pos _ _ h,
        CQAssertion.toAssn_op_of_pos ((if b s then A else B).toSource.withClassical ρ) s ⟨h.1, hd.mp h.2⟩]
      exact hq
    · rw [CQAssertion.toAssn_op_of_neg _ _ h,
        CQAssertion.toAssn_op_of_neg ((if b s then A else B).toSource.withClassical ρ) s (fun h' => h ⟨h'.1, hd.mpr h'.2⟩)]
  dsimp only [C] at hm
  cases hb : b s <;> simpa only [hb, Bool.false_eq_true, if_false, if_true] using hm

theorem branchBool_select (b : σ → Bool) (A B : AssertionFormula σ D) (v : Bool) :
    ((branchBool b A B).toSource.withClassical fun s =>
      (branchBool b A B).toSource.classical s ∧ b s = v).Entails
        (if v then A else B).toSource := by
  cases v <;> constructor
  all_goals
    intro s h
    have hb := h.2
    simp_all [toSource_branchBool, CQAssertion.withClassical, Assn.guard]

theorem branchBool_true (b : σ → Bool) (A B : AssertionFormula σ D) :
    ((branchBool b A B).toSource.withClassical fun s =>
      (branchBool b A B).toSource.classical s ∧ b s = true).DomainEntails A.toSource :=
  CQAssertion.domainEntails_of_entails (branchBool_select b A B true)

theorem branchBool_false (b : σ → Bool) (A B : AssertionFormula σ D) :
    ((branchBool b A B).toSource.withClassical fun s =>
      (branchBool b A B).toSource.classical s ∧ b s = false).DomainEntails B.toSource :=
  CQAssertion.domainEntails_of_entails (branchBool_select b A B false)

end AssertionFormula
end Qhl.Syntax
