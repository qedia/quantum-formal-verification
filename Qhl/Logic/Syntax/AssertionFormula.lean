import Qhl.Logic.Syntax.MeasurementExact
import Qhl.Logic.Syntax.Initialization
import Qhl.Logic.Syntax.Unitary

/-! Public assertion and obligation syntax. Atomic classical relations retain
both their symbol and their typed argument term. Quantum predicates remain
recursive syntax; there is deliberately no constructor accepting an interpreted
source assertion or an arbitrary complete verification proposition. -/
register_simp_attr qedia_formula_eval

namespace Qhl.Syntax
open Finset
universe u v

/-- Typed classical parameter terms. Applications retain their argument syntax;
function interpretations belong to symbols, not to complete assertions. -/
inductive ClassicalTerm (σ : Type u) : Type v → Type (max u (v + 1)) where
  | parameter {α} (name : String) (value : σ → α) : ClassicalTerm σ α
  | literal {α} (value : α) : ClassicalTerm σ α
  | app {α β} (name : String) (function : α → β)
      (argument : ClassicalTerm σ α) : ClassicalTerm σ β
  | pair {α β} (left : ClassicalTerm σ α) (right : ClassicalTerm σ β) :
      ClassicalTerm σ (α × β)

namespace ClassicalTerm
def eval {σ : Type u} {α : Type v} : ClassicalTerm σ α → σ → α
  | .parameter _ f, s => f s
  | .literal a, _ => a
  | .app _ f a, s => f (a.eval s)
  | .pair a b, s => (a.eval s, b.eval s)

def subst {σ : Type u} {α : Type v} (f : σ → σ) :
    ClassicalTerm σ α → ClassicalTerm σ α
  | .parameter n g => .parameter n (g ∘ f)
  | .literal a => .literal a
  | .app n g a => .app n g (a.subst f)
  | .pair a b => .pair (a.subst f) (b.subst f)

@[simp] theorem eval_subst {σ : Type u} {α : Type v}
    (a : ClassicalTerm σ α) (f : σ → σ) (s : σ) :
    (a.subst f).eval s = a.eval (f s) := by
  induction a <;> simp_all [subst, eval]
end ClassicalTerm

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type u}

/-- Classical formula syntax, including quantum well-definedness as an explicit
node retaining the quantum formula whose domain is asserted. -/
inductive ClassicalFormula (σ : Type u) {L : Type*} [Fintype L] [DecidableEq L]
    (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Inhabited (D i)] where
  | truth : ClassicalFormula σ D
  | falsity : ClassicalFormula σ D
  | relation {α : Type u} (name : String) (interpret : α → Prop)
      (arguments : ClassicalTerm σ α) : ClassicalFormula σ D
  | defined {S : Signature σ L} (A : QuantumPredicate σ D S) : ClassicalFormula σ D
  | and (a b : ClassicalFormula σ D) : ClassicalFormula σ D
  | or (a b : ClassicalFormula σ D) : ClassicalFormula σ D
  | not (a : ClassicalFormula σ D) : ClassicalFormula σ D
  | implies (a b : ClassicalFormula σ D) : ClassicalFormula σ D
  | all {α : Type u} (body : α → ClassicalFormula σ D) : ClassicalFormula σ D

namespace ClassicalFormula
noncomputable def eval : ClassicalFormula σ D → σ → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .relation _ r a, s => r (a.eval s)
  | .defined A, s => A.Defined s
  | .and a b, s => a.eval s ∧ b.eval s
  | .or a b, s => a.eval s ∨ b.eval s
  | .not a, s => ¬ a.eval s
  | .implies a b, s => a.eval s → b.eval s
  | .all body, s => ∀ x, (body x).eval s

def subst (f : σ → σ) : ClassicalFormula σ D → ClassicalFormula σ D
  | .truth => .truth
  | .falsity => .falsity
  | .relation n r a => .relation n r (a.subst f)
  | .defined A => .defined (A.subst f)
  | .and a b => .and (a.subst f) (b.subst f)
  | .or a b => .or (a.subst f) (b.subst f)
  | .not a => .not (a.subst f)
  | .implies a b => .implies (a.subst f) (b.subst f)
  | .all body => .all (fun x => (body x).subst f)

@[simp] theorem eval_subst (a : ClassicalFormula σ D) (f : σ → σ) (s : σ) :
    (a.subst f).eval s ↔ a.eval (f s) := by
  induction a <;> simp_all [subst, eval]
end ClassicalFormula

structure AssertionFormula (σ : Type u) {L : Type*} [Fintype L] [DecidableEq L]
    (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Inhabited (D i)] where
  classical : ClassicalFormula σ D
  signature : Signature σ L
  quantum : QuantumPredicate σ D signature

namespace AssertionFormula
noncomputable def toSource (A : AssertionFormula σ D) : CQAssertion σ D :=
  A.quantum.toSource A.classical.eval

def subst (A : AssertionFormula σ D) (f : σ → σ) : AssertionFormula σ D :=
  ⟨A.classical.subst f, A.signature ∘ f, A.quantum.subst f⟩

def withClassical (A : AssertionFormula σ D) (φ : ClassicalFormula σ D) :
    AssertionFormula σ D := ⟨φ, A.signature, A.quantum⟩

def active (A : AssertionFormula σ D) : ClassicalFormula σ D :=
  .and A.classical (.defined A.quantum)

noncomputable def measurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) : AssertionFormula σ D :=
  ⟨.truth, fun _ => univ, A.quantum.measureExactPre A.classical.eval r M upd⟩
/-- Backward measurement with only the outcome-dependent postcondition masked. -/
noncomputable def maskedMeasurementPre (A : AssertionFormula σ D) {m k : Nat}
    (r : RegExpr σ L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (upd : Fin m → σ → σ) : AssertionFormula σ D :=
  ⟨.truth, fun _ => univ, A.quantum.measureMaskedPre A.classical.eval r M upd⟩
end AssertionFormula

/-- Obligations retain classical formulas and both quantum operands. Order is
between ambient extensions of local syntax, guarded explicitly by formulas. -/
inductive VCFormula (σ : Type u) {L : Type*} [Fintype L] [DecidableEq L]
    (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Inhabited (D i)] where
  | classical (a : ClassicalFormula σ D) : VCFormula σ D
  | order {S T : Signature σ L} (guard : ClassicalFormula σ D)
      (A : QuantumPredicate σ D S) (B : QuantumPredicate σ D T) : VCFormula σ D
  | and (a b : VCFormula σ D) : VCFormula σ D

namespace VCFormula
noncomputable def Valid : VCFormula σ D → Prop
  | .classical a => ∀ s, a.eval s
  | .order guard A B => ∀ s, guard.eval s →
      liftF D (subset_univ _) (A.eval s) ≤ liftF D (subset_univ _) (B.eval s)
  | .and a b => a.Valid ∧ b.Valid

def entails (A B : AssertionFormula σ D) : VCFormula σ D :=
  .and (.classical (.implies A.active B.active)) (.order A.active A.quantum B.quantum)

theorem entails_iff_domainEntails (A B : AssertionFormula σ D) :
    (entails A B).Valid ↔ A.toSource.DomainEntails B.toSource := by
  constructor
  · rintro ⟨hc, hq⟩
    refine ⟨hc, ?_⟩
    intro s hs
    have ht := hc s hs
    change (A.quantum.toSource A.classical.eval).quantum.op s ≤
      (B.quantum.toSource B.classical.eval).quantum.op s
    rw [QuantumPredicate.toSource_op_of_defined _ _ _ hs.2,
      QuantumPredicate.toSource_op_of_defined _ _ _ ht.2]
    exact hq s hs
  · rintro ⟨hc, hq⟩
    refine ⟨hc, ?_⟩
    intro s hs
    have ht := hc s hs
    have h := hq s hs
    change (A.quantum.toSource A.classical.eval).quantum.op s ≤
      (B.quantum.toSource B.classical.eval).quantum.op s at h
    rw [QuantumPredicate.toSource_op_of_defined _ _ _ hs.2,
      QuantumPredicate.toSource_op_of_defined _ _ _ ht.2] at h
    exact h
end VCFormula
end Qhl.Syntax
