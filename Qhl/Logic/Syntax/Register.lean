import Qhl.Logic.Syntax.Signature

/-! # Local syntax symbols from existing program registers and gates

These adapters retain the actual ordered operands and unitary of a program
instruction. The identity fallback outside distinctness is never a defined
interpretation of the corresponding formula.
-/
namespace Qhl.Syntax.GateOn
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {σT : Type*} {S : Signature σT L} {k : ℕ}

/-- Embed an actual register expression and program unitary into a syntax symbol. -/
noncomputable def ofRegister (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ)))
    (hs : ∀ σ, univ.image (r σ) ⊆ S σ) : GateOn (D := D) S where
  arity := k
  register := r
  support_le := hs
  op σ := if hr : Function.Injective (r σ) then
    (⟨r σ, hr⟩ : Reg L k).op D (U σ) else 1
  unitary σ hr := by
    have he : (if h : Function.Injective (r σ) then
        (⟨r σ, h⟩ : Reg L k).op D (U σ) else 1) =
        (⟨r σ, hr⟩ : Reg L k).op D (U σ) := dif_pos hr
    exact he.symm ▸ (⟨r σ, hr⟩ : Reg L k).op_isUnitary (U σ).isUnitary

@[simp] theorem defined_ofRegister (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ)))
    (hs : ∀ σ, univ.image (r σ) ⊆ S σ) (σ : σT) :
    (ofRegister r U hs).defined σ ↔ Function.Injective (r σ) := Iff.rfl

/-- On its domain the adapter uses exactly the instruction's local gate. -/
theorem eval_ofRegister (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ)))
    (hs : ∀ σ, univ.image (r σ) ⊆ S σ) (σ : σT)
    (hr : Function.Injective (r σ)) :
    (ofRegister r U hs).eval σ =
      liftF D (hs σ) ((⟨r σ, hr⟩ : Reg L k).op D (U σ)) := by
  have he : (if h : Function.Injective (r σ) then
      (⟨r σ, h⟩ : Reg L k).op D (U σ) else 1) =
      (⟨r σ, hr⟩ : Reg L k).op D (U σ) := dif_pos hr
  exact congrArg (liftF D (hs σ)) he

/-- At the full signature the interpretation is the existing program `regLift`. -/
theorem eval_ofRegister_univ (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (σ : σT)
    (hr : Function.Injective (r σ)) :
    (ofRegister r U (fun _ => subset_univ _)).eval σ =
      regLift (D := D) ⟨r σ, hr⟩ (U σ) := by
  exact eval_ofRegister r U (fun _ => subset_univ _) σ hr

/-- The unitary predicate transformer uses the singleton Kraus symbol `{U†}`. -/
noncomputable def preModifier (G : GateOn (D := D) S) : KrausOn (D := D) 1 S where
  arity := G.arity
  register := G.register
  support_le := G.support_le
  op σ _ := LinearMap.adjoint (G.op σ)
  bound σ h := by
    simpa only [Fin.sum_univ_one, LinearMap.adjoint_adjoint] using
      le_of_eq (G.unitary σ h).1

@[simp] theorem defined_preModifier (G : GateOn (D := D) S) (σ : σT) :
    G.preModifier.defined σ ↔ G.defined σ := Iff.rfl

@[simp] theorem eval_preModifier (G : GateOn (D := D) S) (σ : σT) (i : Fin 1) :
    G.preModifier.eval σ i = LinearMap.adjoint (G.eval σ) := by
  change liftF D (G.support_le σ) (LinearMap.adjoint (G.op σ)) =
    LinearMap.adjoint (liftF D (G.support_le σ) (G.op σ))
  rw [adjoint_liftF]

@[simp] theorem preModifier_subst (G : GateOn (D := D) S) (f : σT → σT) :
    (G.subst f).preModifier = G.preModifier.subst f := rfl

end Qhl.Syntax.GateOn
