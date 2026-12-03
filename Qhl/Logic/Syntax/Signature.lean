import Qhl.Logic.Assertion

/-! # Signatures and local symbols for recursive quantum formulas

Classical expressions and register expressions retain their shallow interpretation.
A signature records the evaluated finite cell set in each classical store. The
recursive quantum syntax keeps its constructors separately; these payloads interpret
only individual atomic, unitary, and Kraus symbols on their declared operands.
Kraus symbols use the paper's orientation `F A F†` and bound `Σ F F† ≤ I`.
-/
namespace Qhl.Syntax
open Finset

/-- Evaluated signature of a quantum expression in each classical store. -/
abbrev Signature (σT L : Type*) := σT → Finset L

variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {σT : Type*}

/-- Interpretation of one atomic predicate symbol on its own signature.
The effect certificate is required precisely on its distinct-register domain. -/
structure AtomOn (S : Signature σT L) where
  arity : ℕ
  register : σT → Fin arity → L
  support_eq : ∀ σ, univ.image (register σ) = S σ
  op : ∀ σ, EndM D (S σ)
  effect : ∀ σ, Function.Injective (register σ) → IsEffect (op σ)

/-- A unitary symbol acting on operands contained in the enclosing signature. -/
structure GateOn (S : Signature σT L) where
  arity : ℕ
  register : σT → Fin arity → L
  support_le : ∀ σ, univ.image (register σ) ⊆ S σ
  op : ∀ σ, EndM D (univ.image (register σ))
  unitary : ∀ σ, Function.Injective (register σ) → IsUnitary (op σ)

/-- A finite subnormalized Kraus symbol; its children share the enclosing signature. -/
structure KrausOn (k : ℕ) (S : Signature σT L) where
  arity : ℕ
  register : σT → Fin arity → L
  support_le : ∀ σ, univ.image (register σ) ⊆ S σ
  op : ∀ σ, Fin k → EndM D (univ.image (register σ))
  bound : ∀ σ, Function.Injective (register σ) →
    ∑ i, op σ i ∘ₗ LinearMap.adjoint (op σ i) ≤ 1

namespace AtomOn
variable {S : Signature σT L}
def defined (A : AtomOn (D := D) S) (σ : σT) : Prop := Function.Injective (A.register σ)
abbrev eval (A : AtomOn (D := D) S) (σ : σT) : EndM D (S σ) := A.op σ

def subst (A : AtomOn (D := D) S) (f : σT → σT) : AtomOn (D := D) (S ∘ f) where
  arity := A.arity
  register := A.register ∘ f
  support_eq σ := A.support_eq (f σ)
  op σ := A.op (f σ)
  effect σ := A.effect (f σ)

@[simp] theorem defined_subst (A : AtomOn (D := D) S) (f : σT → σT) (σ : σT) :
    (A.subst f).defined σ ↔ A.defined (f σ) := Iff.rfl
@[simp] theorem eval_subst (A : AtomOn (D := D) S) (f : σT → σT) (σ : σT) :
    (A.subst f).eval σ = A.eval (f σ) := rfl

theorem eval_isEffect (A : AtomOn (D := D) S) (σ : σT) (h : A.defined σ) :
    IsEffect (A.eval σ) := A.effect σ h
end AtomOn

namespace GateOn
variable {S : Signature σT L}
def defined (G : GateOn (D := D) S) (σ : σT) : Prop := Function.Injective (G.register σ)
noncomputable def eval (G : GateOn (D := D) S) (σ : σT) : EndM D (S σ) :=
  liftF D (G.support_le σ) (G.op σ)

theorem eval_isUnitary (G : GateOn (D := D) S) (σ : σT) (h : G.defined σ) :
    IsUnitary (G.eval σ) := isUnitary_liftF _ (G.unitary σ h)

def subst (G : GateOn (D := D) S) (f : σT → σT) : GateOn (D := D) (S ∘ f) where
  arity := G.arity
  register := G.register ∘ f
  support_le σ := G.support_le (f σ)
  op σ := G.op (f σ)
  unitary σ := G.unitary (f σ)

@[simp] theorem defined_subst (G : GateOn (D := D) S) (f : σT → σT) (σ : σT) :
    (G.subst f).defined σ ↔ G.defined (f σ) := Iff.rfl
@[simp] theorem eval_subst (G : GateOn (D := D) S) (f : σT → σT) (σ : σT) :
    (G.subst f).eval σ = G.eval (f σ) := rfl
end GateOn

namespace KrausOn
variable {S : Signature σT L} {k : ℕ}
def defined (F : KrausOn (D := D) k S) (σ : σT) : Prop := Function.Injective (F.register σ)
noncomputable def eval (F : KrausOn (D := D) k S) (σ : σT) (i : Fin k) : EndM D (S σ) :=
  liftF D (F.support_le σ) (F.op σ i)

theorem eval_bound (F : KrausOn (D := D) k S) (σ : σT) (h : F.defined σ) :
    ∑ i, F.eval σ i ∘ₗ LinearMap.adjoint (F.eval σ i) ≤ 1 := by
  simp only [eval, adjoint_liftF, ← liftF_comp, ← liftF_sum]
  apply (LinearMap.le_def _ _).mpr
  simpa only [liftF_sub, liftF_one] using
    liftF_isPositive D (F.support_le σ) ((LinearMap.le_def _ _).mp (F.bound σ h))

def subst (F : KrausOn (D := D) k S) (f : σT → σT) : KrausOn (D := D) k (S ∘ f) where
  arity := F.arity
  register := F.register ∘ f
  support_le σ := F.support_le (f σ)
  op σ := F.op (f σ)
  bound σ := F.bound (f σ)

@[simp] theorem defined_subst (F : KrausOn (D := D) k S) (f : σT → σT) (σ : σT) :
    (F.subst f).defined σ ↔ F.defined (f σ) := Iff.rfl
@[simp] theorem eval_subst (F : KrausOn (D := D) k S) (f : σT → σT) (σ : σT) (i : Fin k) :
    (F.subst f).eval σ i = F.eval (f σ) i := rfl
end KrausOn

/-- The paper's finite subnormalized Kraus action preserves local effects.
No child may be omitted from the premises, including a child with zero weight. -/
theorem isEffect_sum_sandwich {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] {A F : ι → E →ₗ[ℂ] E}
    (hA : ∀ i, IsEffect (A i))
    (hF : ∑ i, F i ∘ₗ LinearMap.adjoint (F i) ≤ 1) :
    IsEffect (∑ i, F i ∘ₗ A i ∘ₗ LinearMap.adjoint (F i)) := by
  have hpos i : (F i ∘ₗ A i ∘ₗ LinearMap.adjoint (F i)).IsPositive := by
    simpa only [LinearMap.adjoint_adjoint] using
      (hA i).isPositive.adjoint_conj (LinearMap.adjoint (F i))
  refine ⟨(LinearMap.nonneg_iff_isPositive _).mpr
    (LinearMap.isPositive_sum _ fun i _ => hpos i), ?_⟩
  calc
    _ ≤ ∑ i, F i ∘ₗ (1 : E →ₗ[ℂ] E) ∘ₗ LinearMap.adjoint (F i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [LinearMap.adjoint_adjoint] using
        conj_le_conj (LinearMap.adjoint (F i)) (hA i).2
    _ = ∑ i, F i ∘ₗ LinearMap.adjoint (F i) := by simp [Module.End.one_eq_id]
    _ ≤ 1 := hF

end Qhl.Syntax
