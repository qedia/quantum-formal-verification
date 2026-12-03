import Qhl.Logic.Syntax.FormalState
import Qhl.Logic.Source.Assertion
import Qhl.Logic.Subroutine

/-! # Quantum predicate formulas

The recursive quantum grammar in QHL_Lean, Figures `predicate-syntax` and
`predicate-interpretation`, over shallow classical expressions. Signatures are
store-indexed finite sets of quantum cells. Atomic symbols carry their quantum
structure interpretation; compound formulas are explicit syntax constructors.

`eval` is only the intended interpretation when `Defined` holds. `toSource`
retains this domain and uses zero outside it to obtain a total effect family.
This adapter adds no Hoare rule and does not discover annotations.
-/

namespace Qhl.Syntax

open Finset
attribute [local instance] Classical.propDecidable

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-- Quantum predicate formulas, indexed by their evaluated signature.
The common signature of Kraus operands and the signature of a superposed
formal state are enforced by their types. -/
inductive QuantumPredicate (σT : Type*) {L : Type*} [Fintype L] [DecidableEq L]
    (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Inhabited (D i)] : Signature σT L → Type _ where
  | zero (S : Signature σT L) : QuantumPredicate σT D S
  | cond {S T} (b : σT → Prop) (A : QuantumPredicate σT D S)
      (B : QuantumPredicate σT D T) :
      QuantumPredicate σT D (fun σ => if b σ then S σ else T σ)
  | extend {S T} (A : QuantumPredicate σT D S) (h : ∀ σ, S σ ⊆ T σ) :
      QuantumPredicate σT D T
  | atom {S} (a : AtomOn (D := D) S) : QuantumPredicate σT D S
  | state {S} (s : FormalState σT D S) : QuantumPredicate σT D S
  | neg {S} (A : QuantumPredicate σT D S) : QuantumPredicate σT D S
  | tensor {S T} (A : QuantumPredicate σT D S) (B : QuantumPredicate σT D T) :
      QuantumPredicate σT D (fun σ => S σ ∪ T σ)
  | kraus {k S} (F : KrausOn (D := D) k S) (A : Fin k → QuantumPredicate σT D S) :
      QuantumPredicate σT D S

namespace QuantumPredicate

variable {S T : Signature σT L}

/-- Local operator interpretation. Undefined formulas are not assigned source
meaning by this total auxiliary function. -/
noncomputable def eval : {S : Signature σT L} → QuantumPredicate σT D S →
    (σ : σT) → EndM D (S σ)
  | _, .zero _, _ => 0
  | _, .cond b A B, σ => by
      classical
      by_cases h : b σ
      · simpa only [if_pos h] using A.eval σ
      · simpa only [if_neg h] using B.eval σ
  | _, .extend A h, σ => liftF D (h σ) (A.eval σ)
  | _, .atom a, σ => a.op σ
  | _, .state s, σ => outerLM (s.eval σ) (s.eval σ)
  | _, .neg A, σ => 1 - A.eval σ
  | _, .tensor A B, σ => tenf D (A.eval σ) (B.eval σ)
  | _, .kraus F A, σ => ∑ j, F.eval σ j ∘ₗ (A j).eval σ ∘ₗ
      LinearMap.adjoint (F.eval σ j)

/-- The paper's well-definedness condition, including every Kraus child even
when its modifier is zero. -/
def Defined : {S : Signature σT L} → QuantumPredicate σT D S → σT → Prop
  | _, .zero _, _ => True
  | _, .cond b A B, σ => (b σ ∧ A.Defined σ) ∨ (¬ b σ ∧ B.Defined σ)
  | _, .extend A _, σ => A.Defined σ
  | _, .atom a, σ => a.defined σ
  | _, .state s, σ => s.Defined σ
  | _, .neg A, σ => A.Defined σ
  | _, .tensor (S := S) (T := T) A B, σ =>
      A.Defined σ ∧ B.Defined σ ∧ Disjoint (S σ) (T σ)
  | _, .kraus F A, σ => F.defined σ ∧ ∀ j, (A j).Defined σ

@[simp] theorem eval_extend (A : QuantumPredicate σT D S)
    (h : ∀ σ, S σ ⊆ T σ) (σ : σT) :
    (A.extend h).eval σ = liftF D (h σ) (A.eval σ) := rfl

@[simp] theorem defined_extend (A : QuantumPredicate σT D S)
    (h : ∀ σ, S σ ⊆ T σ) (σ : σT) :
    (A.extend h).Defined σ ↔ A.Defined σ := Iff.rfl

@[simp] theorem eval_state (s : FormalState σT D S) (σ : σT) :
    (QuantumPredicate.state s).eval σ = outerLM (s.eval σ) (s.eval σ) := rfl

@[simp] theorem defined_state (s : FormalState σT D S) (σ : σT) :
    (QuantumPredicate.state s).Defined σ ↔ s.Defined σ := Iff.rfl

private theorem isEffect_signature_cast {S T : Finset L} (h : S = T)
    (A : EndM D S) (hA : IsEffect A) :
    IsEffect (cast (congrArg (EndM D) h) A) := by
  subst T
  exact hA

/-- Every well-defined formula denotes an effect. -/
theorem isEffect_eval (A : QuantumPredicate σT D S) (σ : σT)
    (h : A.Defined σ) : IsEffect (A.eval σ) := by
  induction A with
  | zero S => exact isEffect_zero
  | cond b A B ihA ihB =>
      by_cases hb : b σ
      · simp only [eval, dif_pos hb]
        exact isEffect_signature_cast (by simp only [if_pos hb]) _
          (ihA ((h.resolve_right (fun h => h.1 hb)).2))
      · simp only [eval, dif_neg hb]
        exact isEffect_signature_cast (by simp only [if_neg hb]) _
          (ihB ((h.resolve_left (fun h => hb h.1)).2))
  | extend A hST ih => exact (liftF_isEffect_iff D (hST σ) _).mpr (ih h)
  | atom a => exact a.effect σ h
  | state s => exact isEffect_outerLM_self h.2
  | neg A ih =>
      obtain ⟨h0, h1⟩ := ih h
      exact ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩
  | tensor A B ihA ihB =>
      exact isEffect_tenf h.2.2 (ihA h.1) (ihB h.2.1)
  | kraus F A ih =>
      exact isEffect_sum_sandwich (fun j => ih j (h.2 j)) (F.eval_bound σ h.1)

/-- Recursive substitution maps classical parameters, registers, formal states,
and every operand. No node interprets an entire formula before substituting. -/
def subst : {S : Signature σT L} → (A : QuantumPredicate σT D S) →
    (f : σT → σT) → QuantumPredicate σT D (fun σ => S (f σ))
  | _, .zero S, f => .zero (S ∘ f)
  | _, .cond b A B, f => .cond (b ∘ f) (A.subst f) (B.subst f)
  | _, .extend A h, f => .extend (A.subst f) (fun σ => h (f σ))
  | _, .atom a, f => .atom (a.subst f)
  | _, .state s, f => .state (s.subst f)
  | _, .neg A, f => .neg (A.subst f)
  | _, .tensor A B, f => .tensor (A.subst f) (B.subst f)
  | _, .kraus F A, f => .kraus (F.subst f) (fun j => (A j).subst f)

/-- Substitution preserves interpretation, on the reindexed signature. -/
@[simp] theorem eval_subst (A : QuantumPredicate σT D S) (f : σT → σT) (σ : σT) :
    (A.subst f).eval σ = A.eval (f σ) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB =>
      by_cases hb : b (f σ) <;> simp [subst, eval, Function.comp_apply, hb, ihA, ihB]
  | extend A h ih => simp only [subst, eval, ih]
  | atom a => rfl
  | state s => simp only [subst, eval, FormalState.eval_subst]
  | neg A ih => simp only [subst, eval, ih]
  | tensor A B ihA ihB => simp only [subst, eval, ihA, ihB]
  | kraus F A ih => simp only [subst, eval, KrausOn.eval_subst, ih]

/-- The substitution lemma also preserves the domain, not just the operator. -/
@[simp] theorem defined_subst (A : QuantumPredicate σT D S) (f : σT → σT) (σ : σT) :
    (A.subst f).Defined σ ↔ A.Defined (f σ) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [subst, Defined, Function.comp_apply, ihA, ihB]
  | extend A h ih => exact ih
  | atom a => rfl
  | state s => exact FormalState.defined_subst s f σ
  | neg A ih => exact ih
  | tensor A B ihA ihB => simp only [subst, Defined, ihA, ihB]
  | kraus F A ih => simp only [subst, Defined, KrausOn.defined_subst, ih]

/-- Identity substitution preserves the formula, not only its interpretation. -/
@[simp] theorem subst_id (A : QuantumPredicate σT D S) : A.subst id = A := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [subst, ihA, ihB]; rfl
  | extend A h ih => simp only [subst, ih]
  | atom a => rfl
  | state s => simp only [subst, FormalState.subst_id]
  | neg A ih => simp only [subst, ih]
  | tensor A B ihA ihB => simp only [subst, ihA, ihB]
  | kraus F A ih =>
      change kraus F (fun j => (A j).subst id) = kraus F A
      congr 1
      funext j
      exact ih j

/-- Substitutions compose in store-update order, including all operands. -/
theorem subst_comp (A : QuantumPredicate σT D S) (f g : σT → σT) :
    (A.subst f).subst g = A.subst (f ∘ g) := by
  induction A with
  | zero S => rfl
  | cond b A B ihA ihB => simp only [subst, ihA, ihB]; rfl
  | extend A h ih => simp only [subst, ih]
  | atom a => rfl
  | state s => simp only [subst, FormalState.subst_comp]
  | neg A ih => simp only [subst, ih]
  | tensor A B ihA ihB => simp only [subst, ihA, ihB]
  | kraus F A ih =>
      change kraus (F.subst (f ∘ g)) (fun j => ((A j).subst f).subst g) =
        kraus (F.subst (f ∘ g)) (fun j => (A j).subst (f ∘ g))
      congr 1
      funext j
      exact ih j

/-- Interpret a cq-assertion `(φ,A)` in the existing source semantic layer.
Lifting extends the local effect by identity on the remaining quantum cells. -/
noncomputable def toSource (A : QuantumPredicate σT D S) (φ : σT → Prop) :
    CQAssertion σT D := by
  classical
  exact {
    classical := φ
    defined := A.Defined
    quantum := {
      op σ := if A.Defined σ then liftF D (subset_univ _) (A.eval σ) else 0
      isEffect σ := by
        split_ifs with h
        · exact (liftF_isEffect_iff D (subset_univ _) _).mpr (A.isEffect_eval σ h)
        · exact isEffect_zero
    }
  }

@[simp] theorem toSource_defined (A : QuantumPredicate σT D S) (φ : σT → Prop)
    (σ : σT) : (A.toSource φ).defined σ ↔ A.Defined σ := Iff.rfl

/-- On its domain the source interpretation is exactly the lifted local effect. -/
theorem toSource_op_of_defined (A : QuantumPredicate σT D S) (φ : σT → Prop)
    (σ : σT) (h : A.Defined σ) :
    (A.toSource φ).quantum.op σ = liftF D (subset_univ _) (A.eval σ) := by
  simp only [toSource, if_pos h]

/-- Recursive syntactic substitution agrees with the existing assignment
precondition, including classical condition and definedness. -/
theorem toSource_subst (A : QuantumPredicate σT D S) (φ : σT → Prop)
    (f : σT → σT) :
    (A.subst f).toSource (fun σ => φ (f σ)) = (A.toSource φ).subst f := by
  dsimp only [toSource, CQAssertion.subst]
  congr 1
  · funext σ
    exact propext (defined_subst A f σ)
  · apply Assn.ext
    funext σ
    simp only [Assn.comp, eval_subst]
    by_cases h : A.Defined (f σ)
    · rw [if_pos ((defined_subst A f σ).mpr h), if_pos h]
    · rw [if_neg (fun hs => h ((defined_subst A f σ).mp hs)), if_neg h]

end QuantumPredicate

end Qhl.Syntax
