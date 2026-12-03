import Qhl.Logic.Syntax.Signature
import Qhl.HSpace.TenV

/-!
# Formal quantum states

The four constructors follow the formal-state grammar in QHL+: basis ket,
tensor, superposition, and unitary application. Classical expressions remain
functions of the store, and signatures are evaluated sets of quantum cells.
Structural existence is separate from normalization: intermediate linear
combinations need not have norm one.
-/

namespace Qhl.Syntax
open Finset

variable {σT L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

/-- Recursive formal quantum states indexed by their evaluated signature. -/
inductive FormalState (σT : Type*) (D : L → Type*) [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] : (σT → Finset L) → Type _ where
  | ket (q : σT → L) (value : ∀ σ, D (q σ)) :
      FormalState σT D (fun σ => {q σ})
  | tensor {S T : σT → Finset L} (s : FormalState σT D S) (t : FormalState σT D T) :
      FormalState σT D (fun σ => S σ ∪ T σ)
  | superposition {S : σT → Finset L} (a b : σT → ℂ)
      (s t : FormalState σT D S) : FormalState σT D S
  | finiteSum {S : σT → Finset L} {n : ℕ} (coeff : Fin n → σT → ℂ)
      (children : Fin n → FormalState σT D S) : FormalState σT D S
  | unitary {S : σT → Finset L} (gate : GateOn (D := D) S)
      (s : FormalState σT D S) : FormalState σT D S

namespace FormalState

/-- Interpret a basis value on a singleton signature. -/
def singletonIndex (q : L) (value : D q) : QIdx D {q} :=
  fun i => cast (congrArg D (Finset.mem_singleton.mp i.property).symm) value

/-- Raw vector interpretation. Its physical domain is recorded separately. -/
noncomputable def eval {S : σT → Finset L} (s : FormalState σT D S)
    (σ : σT) : HS D (S σ) :=
  match s with
  | .ket q value => deltav D (singletonIndex (q σ) (value σ))
  | .tensor s t => tenv D (s.eval σ) (t.eval σ)
  | .superposition a b s t => a σ • s.eval σ + b σ • t.eval σ
  | .finiteSum coeff children => ∑ i, coeff i σ • (children i).eval σ
  | .unitary gate s => gate.eval σ (s.eval σ)

/-- Coherent addition is interpreted compositionally. -/
@[simp↓] theorem eval_superposition {S : σT → Finset L} (a b : σT → ℂ)
    (s t : FormalState σT D S) (σ : σT) :
    (FormalState.superposition a b s t).eval σ = a σ • s.eval σ + b σ • t.eval σ := rfl

/-- The recursive register conditions under which the vector exists. -/
def Exists {S : σT → Finset L} (s : FormalState σT D S) (σ : σT) : Prop :=
  match s with
  | .ket _ _ => True
  | .tensor (S := S) (T := T) s t =>
      s.Exists σ ∧ t.Exists σ ∧ Disjoint (S σ) (T σ)
  | .superposition _ _ s t => s.Exists σ ∧ t.Exists σ
  | .finiteSum _ children => ∀ i, (children i).Exists σ
  | .unitary gate s => s.Exists σ ∧ gate.defined σ

/-- A formal state is well-defined exactly when its vector exists and is a unit vector. -/
def Defined {S : σT → Finset L} (s : FormalState σT D S) (σ : σT) : Prop :=
  s.Exists σ ∧ ‖s.eval σ‖ = 1

def onSignature {L : Type*} [Fintype L] [DecidableEq L] {D : L → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {S T : σT → Finset L} (h : S = T) (v : FormalState σT D S) :
    FormalState σT D T := h ▸ v

theorem eval_cast {L : Type*} [Fintype L] [DecidableEq L] {D : L → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {S T : σT → Finset L} (h : S = T) (v : FormalState σT D S) (s : σT) :
    (onSignature h v).eval s =
      castH D (congrFun h s) (v.eval s) := by
  subst T
  rfl

@[simp] theorem exists_cast {L : Type*} [Fintype L] [DecidableEq L] {D : L → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {S T : σT → Finset L} (h : S = T) (v : FormalState σT D S) (s : σT) :
    (onSignature h v).Exists s ↔ v.Exists s := by
  subst T
  rfl

@[simp] theorem exists_tensor {S T : σT → Finset L}
    (s : FormalState σT D S) (t : FormalState σT D T) (σ : σT) :
    (s.tensor t).Exists σ ↔ s.Exists σ ∧ t.Exists σ ∧ Disjoint (S σ) (T σ) := Iff.rfl

@[simp↓] theorem exists_superposition {S : σT → Finset L} (a b : σT → ℂ)
    (s t : FormalState σT D S) (σ : σT) :
    (FormalState.superposition a b s t).Exists σ ↔ s.Exists σ ∧ t.Exists σ := Iff.rfl

@[simp] theorem exists_ket (q : σT → L) (value : ∀ σ, D (q σ)) (σ : σT) :
    (.ket q value : FormalState σT D _).Exists σ := trivial

@[simp] theorem exists_finiteSum {S : σT → Finset L} {n : ℕ}
    (coeff : Fin n → σT → ℂ) (children : Fin n → FormalState σT D S) (σ : σT) :
    (FormalState.finiteSum coeff children).Exists σ ↔ ∀ i, (children i).Exists σ := Iff.rfl

@[simp] theorem exists_unitary {S : σT → Finset L} (gate : GateOn (D := D) S)
    (s : FormalState σT D S) (σ : σT) :
    (FormalState.unitary gate s).Exists σ ↔ s.Exists σ ∧ gate.defined σ := Iff.rfl

/-- Substitute a store transformation into every classical expression and gate. -/
def subst {S : σT → Finset L} (s : FormalState σT D S) (f : σT → σT) :
    FormalState σT D (S ∘ f) :=
  match s with
  | .ket q value => .ket (q ∘ f) (fun σ => value (f σ))
  | .tensor s t => .tensor (s.subst f) (t.subst f)
  | .superposition a b s t => .superposition (a ∘ f) (b ∘ f) (s.subst f) (t.subst f)
  | .finiteSum coeff children => .finiteSum (fun i => coeff i ∘ f) (fun i => (children i).subst f)
  | .unitary gate s => .unitary (gate.subst f) (s.subst f)

/-- Recursive substitution agrees with evaluation at the updated store. -/
@[simp] theorem subst_onSignature {S T : σT → Finset L}
    (h : S = T) (v : FormalState σT D S) (f : σT → σT) :
    (onSignature h v).subst f = onSignature (congrArg (fun X => X ∘ f) h) (v.subst f) := by
  subst T
  rfl

@[simp↓] theorem eval_subst {S : σT → Finset L} (s : FormalState σT D S)
    (f : σT → σT) (σ : σT) : (s.subst f).eval σ = s.eval (f σ) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [subst, eval, ihs, iht]
  | superposition a b s t ihs iht => simp only [subst, eval, Function.comp_apply, ihs, iht]
  | finiteSum coeff children ih => simp only [subst, eval, Function.comp_apply, ih]
  | unitary gate s ih => simp only [subst, eval, GateOn.eval_subst, ih]

/-- Structural existence is preserved exactly by substitution. -/
@[simp↓] theorem exists_subst {S : σT → Finset L} (s : FormalState σT D S)
    (f : σT → σT) (σ : σT) : (s.subst f).Exists σ ↔ s.Exists (f σ) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [subst, Exists, ihs, iht]
  | superposition a b s t ihs iht => simp only [subst, Exists, ihs, iht]
  | finiteSum coeff children ih => simp only [subst, Exists, ih]
  | unitary gate s ih => simp only [subst, Exists, GateOn.defined_subst, ih]

/-- Both register conditions and normalization commute with substitution. -/
@[simp] theorem defined_subst {S : σT → Finset L} (s : FormalState σT D S)
    (f : σT → σT) (σ : σT) : (s.subst f).Defined σ ↔ s.Defined (f σ) := by
  simp only [Defined, exists_subst, eval_subst]

/-- Identity substitution preserves the recursive syntax. -/
@[simp] theorem subst_id {S : σT → Finset L} (s : FormalState σT D S) :
    s.subst id = s := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [subst, ihs, iht]
  | superposition a b s t ihs iht => simp only [subst, ihs, iht]; rfl
  | finiteSum coeff children ih =>
      simp only [subst, ih]
      rfl
  | unitary gate s ih => simp only [subst, ih]; rfl

/-- Successive substitutions compose in store-update order. -/
theorem subst_comp {S : σT → Finset L} (s : FormalState σT D S)
    (f g : σT → σT) : (s.subst f).subst g = s.subst (f ∘ g) := by
  induction s with
  | ket q value => rfl
  | tensor s t ihs iht => simp only [subst, ihs, iht]
  | superposition a b s t ihs iht => simp only [subst, ihs, iht]; rfl
  | finiteSum coeff children ih =>
      simp only [subst, ih]
      rfl
  | unitary gate s ih => simp only [subst, ih]; rfl

end FormalState
end Qhl.Syntax
