import Qhl.Logic.Syntax.Conditional
import Qhl.Logic.Source.Mask

/-! Strict source masking as the singleton Kraus symbol `{I}` or `{0}`. -/
namespace Qhl.Syntax
open Finset
attribute [local instance] Classical.propDecidable
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*} {S : Signature σT L}

noncomputable def maskModifier (b : σT → Prop) : KrausOn (D := D) 1 S := by
  classical
  exact {
    arity := 0
    register _ := Fin.elim0
    support_le _ := by simp
    op σ _ := if b σ then 1 else 0
    bound σ _ := by
      by_cases h : b σ
      · simp [h, Module.End.one_eq_id]
      · simp only [if_neg h, Fin.sum_univ_one, LinearMap.zero_comp]
        exact isEffect_zero.2
  }

namespace QuantumPredicate
noncomputable def mask (A : QuantumPredicate σT D S) (b : σT → Prop) :
    QuantumPredicate σT D S := .kraus (maskModifier b) (fun _ => A)

/-- Historical strict Kraus mask; `lazyMask` is the conditional mask. -/
noncomputable abbrev strictMask (A : QuantumPredicate σT D S) (b : σT → Prop) :
    QuantumPredicate σT D S := A.mask b

@[simp] theorem defined_mask (A : QuantumPredicate σT D S) (b : σT → Prop) (σ : σT) :
    (A.mask b).Defined σ ↔ A.Defined σ := by
  simp [mask, Defined, KrausOn.defined, maskModifier, Function.Injective]

@[simp] theorem eval_mask (A : QuantumPredicate σT D S) (b : σT → Prop) (σ : σT) :
    (A.mask b).eval σ = if b σ then A.eval σ else 0 := by
  classical
  by_cases h : b σ <;>
    simp [mask, eval, KrausOn.eval, maskModifier, h]
  simp [Module.End.one_eq_id]

theorem toSource_mask (A : QuantumPredicate σT D S) (φ b : σT → Prop) :
    (A.mask b).toSource φ = (A.toSource φ).quantumMask b := by
  classical
  unfold toSource CQAssertion.quantumMask
  congr 1
  · funext σ
    exact propext (defined_mask A b σ)
  · apply Assn.ext
    funext σ
    by_cases hd : A.Defined σ <;> by_cases hb : b σ <;>
      simp [defined_mask, eval_mask, Assn.mask, hd, hb]

end QuantumPredicate
end Qhl.Syntax
