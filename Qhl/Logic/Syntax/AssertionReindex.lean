import Qhl.Logic.Syntax.AssertionTransformers
import Qhl.Logic.Syntax.Reindex

namespace Qhl.Syntax
universe u v w z
namespace ClassicalTerm
def pull {σ : Type u} {τ : Type w} {α : Type v} (f : τ → σ) :
    ClassicalTerm σ α → ClassicalTerm τ α
  | .parameter n g => .parameter n (g ∘ f)
  | .literal a => .literal a
  | .app n g a => .app n g (a.pull f)
  | .pair a b => .pair (a.pull f) (b.pull f)
@[simp] theorem pull_comp {σ : Type u} {τ : Type w} {υ : Type z} {α : Type v}
    (a : ClassicalTerm σ α) (f : τ → σ) (g : υ → τ) :
    (a.pull f).pull g = a.pull (f ∘ g) := by
  induction a <;> simp_all [pull, Function.comp_def]

theorem subst_eq_pull {σ : Type u} {α : Type v}
    (a : ClassicalTerm σ α) (f : σ → σ) : a.subst f = a.pull f := by
  induction a <;> simp_all [subst, pull]

@[simp] theorem eval_pull {σ : Type u} {τ : Type w} {α : Type v}
    (a : ClassicalTerm σ α) (f : τ → σ) (s : τ) :
    (a.pull f).eval s = a.eval (f s) := by
  induction a <;> simp_all [pull, eval]
abbrev liftGhost {σ : Type u} {α : Type v} (a : ClassicalTerm σ α) :=
  a.pull (Prod.fst : σ × Int → σ)
@[simp] theorem eval_liftGhost {σ : Type u} {α : Type v}
    (a : ClassicalTerm σ α) (s : σ × Int) :
    (a.liftGhost).eval s = a.eval s.1 := eval_pull a Prod.fst s
end ClassicalTerm
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ τ : Type u}
namespace ClassicalFormula
def pull (f : τ → σ) : ClassicalFormula σ D → ClassicalFormula τ D
  | .truth => .truth
  | .falsity => .falsity
  | .relation n r a => .relation n r (a.pull f)
  | .defined A => .defined (A.pull f)
  | .and a b => .and (a.pull f) (b.pull f)
  | .or a b => .or (a.pull f) (b.pull f)
  | .not a => .not (a.pull f)
  | .implies a b => .implies (a.pull f) (b.pull f)
  | .all body => .all (fun x => (body x).pull f)
@[simp] theorem pull_comp {υ : Type u} (a : ClassicalFormula σ D)
    (f : τ → σ) (g : υ → τ) : (a.pull f).pull g = a.pull (f ∘ g) := by
  induction a <;> simp_all [pull]

theorem subst_eq_pull (a : ClassicalFormula σ D) (f : σ → σ) :
    a.subst f = a.pull f := by
  induction a <;> simp_all [subst, pull, ClassicalTerm.subst_eq_pull,
    QuantumPredicate.subst_eq_pull]

@[simp] theorem eval_pull (a : ClassicalFormula σ D) (f : τ → σ) (s : τ) :
    (a.pull f).eval s ↔ a.eval (f s) := by
  induction a <;> simp_all [pull, eval]
abbrev liftGhost (a : ClassicalFormula σ D) := a.pull (Prod.fst : σ × Int → σ)
@[simp] theorem eval_liftGhost (a : ClassicalFormula σ D) (s : σ × Int) :
    (a.liftGhost).eval s ↔ a.eval s.1 := eval_pull a Prod.fst s
end ClassicalFormula
namespace AssertionFormula
/-- Change only the classical store; retain the assertion's entire syntax. -/
def pull (A : AssertionFormula σ D) (f : τ → σ) : AssertionFormula τ D :=
  ⟨A.classical.pull f, A.signature ∘ f, A.quantum.pull f⟩
@[simp] theorem pull_comp {υ : Type u} (A : AssertionFormula σ D)
    (f : τ → σ) (g : υ → τ) : (A.pull f).pull g = A.pull (f ∘ g) := by
  cases A
  simp only [pull, ClassicalFormula.pull_comp, QuantumPredicate.pull_comp]
  rfl

theorem subst_eq_pull (A : AssertionFormula σ D) (f : σ → σ) :
    A.subst f = A.pull f := by
  cases A
  simp only [subst, pull, ClassicalFormula.subst_eq_pull, QuantumPredicate.subst_eq_pull]

@[simp] theorem subst_pull (A : AssertionFormula σ D) (f : τ → σ) (g : τ → τ) :
    (A.pull f).subst g = A.pull (f ∘ g) := by
  rw [subst_eq_pull, pull_comp]

@[simp] theorem pull_subst (A : AssertionFormula σ D) (f : σ → σ) (g : τ → σ) :
    (A.subst f).pull g = A.pull (f ∘ g) := by
  rw [subst_eq_pull, pull_comp]

/-- A commuting store update transports the full formula, including its domain. -/
theorem subst_pull_of_commute (A : AssertionFormula σ D)
    (f : τ → σ) (g : τ → τ) (h : σ → σ) (hf : ∀ s, f (g s) = h (f s)) :
    (A.pull f).subst g = (A.subst h).pull f := by
  rw [subst_pull, pull_subst, show f ∘ g = h ∘ f from funext hf]

/-- Reindexing evaluates the existing ambient operand at the selected store. -/
@[simp] theorem eval_ambient_pull (A : AssertionFormula σ D) (f : τ → σ) (s : τ) :
    (A.pull f).ambient.quantum.eval s = A.ambient.quantum.eval (f s) :=
  congrArg (liftF D (Finset.subset_univ _)) (QuantumPredicate.eval_pull _ _ _)

theorem defined_pull (A : AssertionFormula σ D) (f : τ → σ) (s : τ) :
    (A.pull f).quantum.Defined s ↔ A.quantum.Defined (f s) :=
  QuantumPredicate.defined_pull A.quantum f s

theorem toSource_pull (A : AssertionFormula σ D) (f : τ → σ) :
    (A.pull f).toSource = A.toSource.pull f := by
  have hc : (A.classical.pull f).eval = fun s => A.classical.eval (f s) := by
    funext s
    exact propext (ClassicalFormula.eval_pull _ _ _)
  change (A.quantum.pull f).toSource (A.classical.pull f).eval = _
  rw [hc, QuantumPredicate.toSource_pull]
  rfl
abbrev liftGhost (A : AssertionFormula σ D) := A.pull (Prod.fst : σ × Int → σ)
attribute [qedia_formula_eval] QuantumPredicate.eval_pull

theorem toSource_liftGhost (A : AssertionFormula σ D) :
    (A.liftGhost).toSource = A.toSource.pull Prod.fst := toSource_pull A Prod.fst
end AssertionFormula
end Qhl.Syntax
