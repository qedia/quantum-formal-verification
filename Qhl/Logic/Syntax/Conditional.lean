import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.Source.Lazy

/-! Conditional formulas select both their signature and their domain. Extending
both branches to a common signature is explicit syntax, never an implicit change
of the conditional's selected signature. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
attribute [local instance] Classical.propDecidable
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {S T U : Signature σT L}

@[simp] theorem defined_signature_cast (h : S = T) (A : QuantumPredicate σT D S) (σ : σT) :
    (cast (congrArg (QuantumPredicate σT D) h) A).Defined σ ↔ A.Defined σ := by
  subst T
  rfl

@[simp] theorem eval_signature_cast (h : S = T) (A : QuantumPredicate σT D S) (σ : σT) :
    (cast (congrArg (QuantumPredicate σT D) h) A).eval σ =
      cast (congrArg (EndM D) (congrFun h σ)) (A.eval σ) := by
  subst T
  rfl

private theorem neg_signature_cast {S T : Finset L} (h : S = T) (A : EndM D S) :
    1 - cast (congrArg (EndM D) h) A = cast (congrArg (EndM D) h) (1 - A) := by
  subst T
  rfl

@[simp] theorem defined_zero (σ : σT) : (zero S : QuantumPredicate σT D S).Defined σ :=
  True.intro
@[simp] theorem eval_zero (σ : σT) : (zero S : QuantumPredicate σT D S).eval σ = 0 := rfl

@[simp] theorem defined_cond (b : σT → Prop) (A : QuantumPredicate σT D S)
    (B : QuantumPredicate σT D T) (σ : σT) :
    (cond b A B).Defined σ ↔ (b σ ∧ A.Defined σ) ∨ (¬ b σ ∧ B.Defined σ) := Iff.rfl

/-- Equal-signature specialization of the genuine selected-signature constructor. -/
noncomputable def sameCond (b : σT → Prop) (A B : QuantumPredicate σT D S) :
    QuantumPredicate σT D S :=
  cast (congrArg (QuantumPredicate σT D) (by funext σ; simp only [ite_self]))
    (cond b A B)

/-- Explicit identity extension before combining branches of different signatures. -/
noncomputable def commonCond (b : σT → Prop) (A : QuantumPredicate σT D S)
    (B : QuantumPredicate σT D T) (hS : ∀ σ, S σ ⊆ U σ) (hT : ∀ σ, T σ ⊆ U σ) :
    QuantumPredicate σT D U := sameCond b (.extend A hS) (.extend B hT)

@[simp] theorem defined_sameCond (b : σT → Prop) (A B : QuantumPredicate σT D S) (σ : σT) :
    (sameCond b A B).Defined σ ↔ (b σ ∧ A.Defined σ) ∨ (¬ b σ ∧ B.Defined σ) := by
  simp [sameCond, Defined]

@[simp] theorem eval_sameCond (b : σT → Prop) (A B : QuantumPredicate σT D S) (σ : σT) :
    (sameCond b A B).eval σ = if b σ then A.eval σ else B.eval σ := by
  by_cases h : b σ <;> simp [sameCond, eval_signature_cast, eval, h, cast_cast]

/-- Non-strict mask: its zero branch carries the operand's signature. -/
noncomputable def lazyMask (A : QuantumPredicate σT D S) (b : σT → Prop) :
    QuantumPredicate σT D S := sameCond b A (.zero S)

@[simp] theorem defined_lazyMask (A : QuantumPredicate σT D S) (b : σT → Prop) (σ : σT) :
    (A.lazyMask b).Defined σ ↔ (b σ → A.Defined σ) := by
  simp only [lazyMask, defined_sameCond, Defined]
  tauto

@[simp] theorem eval_lazyMask (A : QuantumPredicate σT D S) (b : σT → Prop) (σ : σT) :
    (A.lazyMask b).eval σ = if b σ then A.eval σ else 0 := by
  simp only [lazyMask, eval_sameCond, eval_zero]

/-- Negation distributes without changing either selected domain. -/
theorem defined_neg_cond (b : σT → Prop) (A : QuantumPredicate σT D S)
    (B : QuantumPredicate σT D T) (σ : σT) :
    (neg (cond b A B)).Defined σ ↔ (cond b (neg A) (neg B)).Defined σ := Iff.rfl

theorem eval_neg_cond (b : σT → Prop) (A : QuantumPredicate σT D S)
    (B : QuantumPredicate σT D T) (σ : σT) :
    (neg (cond b A B)).eval σ = (cond b (neg A) (neg B)).eval σ := by
  by_cases h : b σ
  · simp only [eval, dif_pos h]
    exact neg_signature_cast (by simp only [if_pos h]) _
  · simp only [eval, dif_neg h]
    exact neg_signature_cast (by simp only [if_neg h]) _

/-- Guard each child by both its requested classical condition and its own
well-definedness. This is the total child required by exact measurement. -/
noncomputable def guardedChild (A : QuantumPredicate σT D S) (ψ : σT → Prop) :
    QuantumPredicate σT D S := A.lazyMask (fun σ => ψ σ ∧ A.Defined σ)

@[simp] theorem defined_guardedChild (A : QuantumPredicate σT D S) (ψ : σT → Prop) (σ : σT) :
    (A.guardedChild ψ).Defined σ := by
  simp only [guardedChild, defined_lazyMask]
  exact fun h => h.2

@[simp] theorem eval_guardedChild (A : QuantumPredicate σT D S) (ψ : σT → Prop) (σ : σT) :
    (A.guardedChild ψ).eval σ = if ψ σ ∧ A.Defined σ then A.eval σ else 0 := by
  by_cases h : ψ σ ∧ A.Defined σ <;> simp [guardedChild, eval_lazyMask, h]

/-- Bridge at the assertion interpretation, retaining inactive-branch definedness.
No equality of unguarded source records is claimed outside their domain. -/
theorem lazyMask_toAssn (A : QuantumPredicate σT D S) (φ b : σT → Prop) :
    ((A.lazyMask b).toSource φ).toAssn = ((A.toSource φ).lazyMask b).toAssn := by
  apply Assn.ext
  funext σ
  by_cases hφ : φ σ <;> by_cases hb : b σ <;> by_cases hd : A.Defined σ <;>
    simp [CQAssertion.toAssn, toSource, CQAssertion.lazyMask,
      Assn.mask, defined_lazyMask, eval_lazyMask, hφ, hb, hd, liftF_zero]

@[simp] theorem defined_lazyMask_subst (A : QuantumPredicate σT D S)
    (b : σT → Prop) (f : σT → σT) (σ : σT) :
    ((A.lazyMask b).subst f).Defined σ ↔ (b (f σ) → A.Defined (f σ)) := by
  simp only [defined_subst, defined_lazyMask]


end Qhl.Syntax.QuantumPredicate
