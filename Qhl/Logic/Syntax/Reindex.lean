import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.Source.ReadOnly

/-! Structural pullback along a classical store map. Every syntax node and its
full domain are retained. Fresh-ghost lifting is the first-projection instance. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {σT τT : Type*}

namespace AtomOn
variable {S : Signature σT L} {k : ℕ}
def pull (A : AtomOn (D := D) S) (f : τT → σT) : AtomOn (D := D) (S ∘ f) where
  arity := A.arity
  register := A.register ∘ f
  support_eq σ := A.support_eq (f σ)
  op σ := A.op (f σ)
  effect σ := A.effect (f σ)

@[simp] theorem defined_pull (A : AtomOn (D := D) S) (f : τT → σT) (σ : τT) :
    (A.pull f).defined σ ↔ A.defined (f σ) := Iff.rfl
@[simp] theorem eval_pull (A : AtomOn (D := D) S) (f : τT → σT) (σ : τT) :
    (A.pull f).eval σ = A.eval (f σ) := rfl


/-- Fresh integer ghost; a structural store pullback. -/
abbrev liftGhost (A : AtomOn (D := D) S) := A.pull (Prod.fst : σT × Int → σT)
@[simp] theorem eval_liftGhost (A : AtomOn (D := D) S) (σ : σT × Int) :
    (A.liftGhost).eval σ = A.eval σ.1 :=
  eval_pull A Prod.fst σ
@[simp] theorem defined_liftGhost (A : AtomOn (D := D) S) (σ : σT × Int) :
    (A.liftGhost).defined σ ↔ A.defined σ.1 :=
  defined_pull A Prod.fst σ

end AtomOn

namespace GateOn
variable {S : Signature σT L} {k : ℕ}
def pull (G : GateOn (D := D) S) (f : τT → σT) : GateOn (D := D) (S ∘ f) where
  arity := G.arity
  register := G.register ∘ f
  support_le σ := G.support_le (f σ)
  op σ := G.op (f σ)
  unitary σ := G.unitary (f σ)

@[simp] theorem defined_pull (G : GateOn (D := D) S) (f : τT → σT) (σ : τT) :
    (G.pull f).defined σ ↔ G.defined (f σ) := Iff.rfl
@[simp] theorem eval_pull (G : GateOn (D := D) S) (f : τT → σT) (σ : τT) :
    (G.pull f).eval σ = G.eval (f σ) := rfl

/-- Fresh integer ghost; a structural store pullback. -/
abbrev liftGhost (G : GateOn (D := D) S) := G.pull (Prod.fst : σT × Int → σT)
@[simp] theorem eval_liftGhost (G : GateOn (D := D) S) (σ : σT × Int) :
    (G.liftGhost).eval σ = G.eval σ.1 :=
  eval_pull G Prod.fst σ
@[simp] theorem defined_liftGhost (G : GateOn (D := D) S) (σ : σT × Int) :
    (G.liftGhost).defined σ ↔ G.defined σ.1 :=
  defined_pull G Prod.fst σ

end GateOn

namespace KrausOn
variable {S : Signature σT L} {k : ℕ}
def pull (F : KrausOn (D := D) k S) (f : τT → σT) : KrausOn (D := D) k (S ∘ f) where
  arity := F.arity
  register := F.register ∘ f
  support_le σ := F.support_le (f σ)
  op σ := F.op (f σ)
  bound σ := F.bound (f σ)

@[simp] theorem defined_pull (F : KrausOn (D := D) k S) (f : τT → σT) (σ : τT) :
    (F.pull f).defined σ ↔ F.defined (f σ) := Iff.rfl
@[simp] theorem eval_pull (F : KrausOn (D := D) k S) (f : τT → σT) (σ : τT) (i : Fin k) :
    (F.pull f).eval σ i = F.eval (f σ) i := rfl

/-- Fresh integer ghost; a structural store pullback. -/
abbrev liftGhost (F : KrausOn (D := D) k S) := F.pull (Prod.fst : σT × Int → σT)
@[simp] theorem eval_liftGhost (F : KrausOn (D := D) k S) (σ : σT × Int) (i : Fin k) :
    (F.liftGhost).eval σ i = F.eval σ.1 i :=
  eval_pull F Prod.fst σ i
@[simp] theorem defined_liftGhost (F : KrausOn (D := D) k S) (σ : σT × Int) :
    (F.liftGhost).defined σ ↔ F.defined σ.1 :=
  defined_pull F Prod.fst σ

end KrausOn

namespace FormalState
def pull {S : σT → Finset L} (s : FormalState σT D S) (f : τT → σT) :
    FormalState τT D (S ∘ f) :=
  match s with
  | .ket q value => .ket (q ∘ f) (fun σ => value (f σ))
  | .tensor s t => .tensor (s.pull f) (t.pull f)
  | .superposition a b s t => .superposition (a ∘ f) (b ∘ f) (s.pull f) (t.pull f)
  | .finiteSum coeff children => .finiteSum (fun i => coeff i ∘ f) (fun i => (children i).pull f)
  | .unitary gate s => .unitary (gate.pull f) (s.pull f)

/-- Pulling a formula through two store maps preserves its constructor tree. -/
@[simp] theorem pull_comp {υT : Type*} {S : σT → Finset L}
    (s : FormalState σT D S) (f : τT → σT) (g : υT → τT) :
    (s.pull f).pull g = s.pull (f ∘ g) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [pull, ihs, iht]
  | superposition a b s t ihs iht => simp only [pull, ihs, iht]; rfl
  | finiteSum coeff children ih =>
      simp only [pull]
      congr 1
      funext i
      exact ih i
  | unitary gate s ih => simp only [pull, ih]; rfl

/-- Endomorphism substitution is the same structural operation as pullback. -/
theorem subst_eq_pull {S : σT → Finset L} (s : FormalState σT D S)
    (f : σT → σT) : s.subst f = s.pull f := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [subst, pull, ihs, iht]
  | superposition a b s t ihs iht => simp only [subst, pull, ihs, iht]
  | finiteSum coeff children ih =>
      simp only [subst, pull]
      congr 1
      funext i
      exact ih i
  | unitary gate s ih => simp only [subst, pull, ih]; rfl

/-- Recursive store pullback agrees with evaluation at the updated store. -/
@[simp↓] theorem eval_pull {S : σT → Finset L} (s : FormalState σT D S)
    (f : τT → σT) (σ : τT) : (s.pull f).eval σ = s.eval (f σ) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [pull, eval, ihs, iht]
  | superposition a b s t ihs iht => simp only [pull, eval, Function.comp_apply, ihs, iht]
  | finiteSum coeff children ih => simp only [pull, eval, Function.comp_apply, ih]
  | unitary gate s ih => simp only [pull, eval, GateOn.eval_pull, ih]

/-- Structural existence is preserved exactly by store pullback. -/
@[simp↓] theorem exists_pull {S : σT → Finset L} (s : FormalState σT D S)
    (f : τT → σT) (σ : τT) : (s.pull f).Exists σ ↔ s.Exists (f σ) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [pull, Exists, ihs, iht]
  | superposition a b s t ihs iht => simp only [pull, Exists, ihs, iht]
  | finiteSum coeff children ih => simp only [pull, Exists, ih]
  | unitary gate s ih => simp only [pull, Exists, GateOn.defined_pull, ih]

/-- Both register conditions and normalization commute with store pullback. -/
@[simp] theorem defined_pull {S : σT → Finset L} (s : FormalState σT D S)
    (f : τT → σT) (σ : τT) : (s.pull f).Defined σ ↔ s.Defined (f σ) := by
  simp only [Defined, exists_pull, eval_pull]


/-- Fresh integer ghost; a structural store pullback. -/
abbrev liftGhost {S : σT → Finset L} (s : FormalState σT D S) := s.pull (Prod.fst : σT × Int → σT)
@[simp] theorem eval_liftGhost {S : σT → Finset L} (s : FormalState σT D S) (σ : σT × Int) :
    (s.liftGhost).eval σ = s.eval σ.1 :=
  eval_pull s Prod.fst σ
@[simp] theorem defined_liftGhost {S : σT → Finset L} (s : FormalState σT D S) (σ : σT × Int) :
    (s.liftGhost).Defined σ ↔ s.Defined σ.1 :=
  defined_pull s Prod.fst σ
@[simp] theorem exists_liftGhost {S : σT → Finset L} (s : FormalState σT D S) (σ : σT × Int) :
    s.liftGhost.Exists σ ↔ s.Exists σ.1 := exists_pull s Prod.fst σ

end FormalState

variable [∀ i, Inhabited (D i)]
namespace QuantumPredicate
variable {S : Signature σT L}
def pull (f : τT → σT) : {S : Signature σT L} → (A : QuantumPredicate σT D S) →
    QuantumPredicate τT D (fun σ => S (f σ))
  | _, .zero S => .zero (S ∘ f)
  | _, .cond b A B => .cond (b ∘ f) (A.pull f) (B.pull f)
  | _, .extend A h => .extend (A.pull f) (fun σ => h (f σ))
  | _, .atom a => .atom (a.pull f)
  | _, .state s => .state (s.pull f)
  | _, .neg A => .neg (A.pull f)
  | _, .tensor A B => .tensor (A.pull f) (B.pull f)
  | _, .kraus F A => .kraus (F.pull f) (fun j => (A j).pull f)

@[simp] theorem pull_comp {υT : Type*} (A : QuantumPredicate σT D S)
    (f : τT → σT) (g : υT → τT) :
    (A.pull f).pull g = A.pull (f ∘ g) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [pull, ihA, ihB]; rfl
  | extend A h ih => simp only [pull, ih]
  | atom a => rfl
  | state s => simp only [pull, FormalState.pull_comp]
  | neg A ih => simp only [pull, ih]
  | tensor A B ihA ihB => simp only [pull, ihA, ihB]
  | kraus F A ih =>
      change kraus (F.pull (f ∘ g)) (fun j => ((A j).pull f).pull g) = _
      congr 1
      funext j
      exact ih j

theorem subst_eq_pull (A : QuantumPredicate σT D S) (f : σT → σT) :
    A.subst f = A.pull f := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [subst, pull, ihA, ihB]
  | extend A h ih => simp only [subst, pull, ih]
  | atom a => rfl
  | state s => simp only [subst, pull, FormalState.subst_eq_pull]
  | neg A ih => simp only [subst, pull, ih]
  | tensor A B ihA ihB => simp only [subst, pull, ihA, ihB]
  | kraus F A ih =>
      change kraus (F.pull f) (fun j => (A j).subst f) = _
      congr 1
      funext j
      exact ih j

/-- Substitution preserves interpretation, on the reindexed signature. -/
@[simp] theorem eval_pull (A : QuantumPredicate σT D S) (f : τT → σT) (σ : τT) :
    (A.pull f).eval σ = A.eval (f σ) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB =>
      by_cases hb : b (f σ) <;> simp [pull, eval, Function.comp_apply, hb, ihA, ihB]
  | extend A h ih => simp only [pull, eval, ih]
  | atom a => rfl
  | state s => simp only [pull, eval, FormalState.eval_pull]
  | neg A ih => simp only [pull, eval, ih]
  | tensor A B ihA ihB => simp only [pull, eval, ihA, ihB]
  | kraus F A ih => simp only [pull, eval, KrausOn.eval_pull, ih]

/-- The store pullback lemma also preserves the domain, not just the operator. -/
@[simp] theorem defined_pull (A : QuantumPredicate σT D S) (f : τT → σT) (σ : τT) :
    (A.pull f).Defined σ ↔ A.Defined (f σ) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [pull, Defined, Function.comp_apply, ihA, ihB]
  | extend A h ih => exact ih
  | atom a => rfl
  | state s => exact FormalState.defined_pull s f σ
  | neg A ih => exact ih
  | tensor A B ihA ihB => simp only [pull, Defined, ihA, ihB]
  | kraus F A ih => simp only [pull, Defined, KrausOn.defined_pull, ih]


theorem toSource_pull (A : QuantumPredicate σT D S) (φ : σT → Prop) (f : τT → σT)
     :
    (A.pull f).toSource (fun σ => φ (f σ)) = (A.toSource φ).pull f := by
  dsimp only [toSource, CQAssertion.pull]
  congr 1
  · funext σ
    exact propext (defined_pull A f σ)
  · apply Assn.ext
    funext σ
    simp only [Assn.comp, eval_pull]
    by_cases h : A.Defined (f σ)
    · rw [if_pos ((defined_pull A f σ).mpr h), if_pos h]
    · rw [if_neg (fun hs => h ((defined_pull A f σ).mp hs)), if_neg h]


/-- Fresh integer ghost; a structural store pullback. -/
abbrev liftGhost (A : QuantumPredicate σT D S) := A.pull (Prod.fst : σT × Int → σT)
@[simp] theorem eval_liftGhost (A : QuantumPredicate σT D S) (σ : σT × Int) :
    (A.liftGhost).eval σ = A.eval σ.1 :=
  eval_pull A Prod.fst σ
@[simp] theorem defined_liftGhost (A : QuantumPredicate σT D S) (σ : σT × Int) :
    (A.liftGhost).Defined σ ↔ A.Defined σ.1 :=
  defined_pull A Prod.fst σ
theorem toSource_liftGhost (A : QuantumPredicate σT D S) (φ : σT → Prop) :
    A.liftGhost.toSource (fun σ => φ σ.1) = (A.toSource φ).pull Prod.fst :=
  toSource_pull A φ Prod.fst

end QuantumPredicate
end Qhl.Syntax
