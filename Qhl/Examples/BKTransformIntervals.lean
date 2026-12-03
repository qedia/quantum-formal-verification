import Qhl.Examples.BKTransformFormulaSource

/-! Semantic compatibility for the primary closed-parity formula proof. -/
namespace Qhl.BKTransformIntervals
open Finset BravyiKitaev BKTransform
variable {R S : Type*} [Fintype R] [DecidableEq R]
variable (x : ℕ) (A : Assn S (QubitCells (Fin (2 ^ x) ⊕ R)))

/-- The original nested BK program with arbitrary joint effects and a strict
QEDIA derivation. The closed parity maps supply only local gate premises. -/
theorem sourceDeriv (cl ck : CounterLens S)
    (hlk : ∀ σ v, cl.get (ck.set σ v) = cl.get σ)
    (φ : S → Prop) (hφl : ∀ σ v, φ (cl.set σ v) ↔ φ σ)
    (hφk : ∀ σ v, φ (ck.set σ v) ↔ φ σ)
    (hAl : ∀ σ v, A.op (cl.set σ v) = A.op σ)
    (hAk : ∀ σ v, A.op (ck.set σ v) = A.op σ) :
    TotDerivable (CQAssertion.ofAssn (pre x A) φ)
      (BKTransformWp.prog x Function.Embedding.inl cl ck)
      (CQAssertion.ofAssn A φ)  := by
  let input := Syntax.effectFamilyParameter univ A.op A.isEffect
  have hi : ∀ s, input.Defined s := Syntax.defined_effectFamilyParameter _ _ _
  have ei : ∀ s, input.Defined s → input.eval s = A.op s := fun _ _ => rfl
  have h := formulaDeriv x input cl ck hlk (.relation "condition" φ (.parameter "store" id)) hφl hφk
    (fun s v => ⟨fun _ => hi _, fun _ => hi _⟩)
    (fun s v => ⟨fun _ => hi _, fun _ => hi _⟩) (fun s v _ => hAl s v) (fun s v _ => hAk s v)
  rw [Syntax.QuantumPredicate.toSource_eq_of_eval (preFormula x input)
    (fun s => by simpa using hi s) (pre x A)
    (fun s => by rw [preFormula_eval, ei s (hi s)]; rfl),
    Syntax.QuantumPredicate.toSource_eq_of_eval input hi A (fun _ => rfl)] at h
  exact h

theorem sourceValid (cl ck : CounterLens S)
    (hlk : ∀ σ v, cl.get (ck.set σ v) = cl.get σ)
    (φ : S → Prop) (hφl : ∀ σ v, φ (cl.set σ v) ↔ φ σ)
    (hφk : ∀ σ v, φ (ck.set σ v) ↔ φ σ)
    (hAl : ∀ σ v, A.op (cl.set σ v) = A.op σ)
    (hAk : ∀ σ v, A.op (ck.set σ v) = A.op σ) :
    validTot ((pre x A).mask φ) (BKTransformWp.prog x Function.Embedding.inl cl ck)
      (A.mask φ) := by
  simpa only [CQAssertion.toAssn_ofAssn] using
    (sourceDeriv x A cl ck hlk φ hφl hφk hAl hAk).sound

end Qhl.BKTransformIntervals

#print axioms Qhl.BKTransform.parityMid_live
#print axioms Qhl.BKTransform.parityAt_top
#print axioms Qhl.BKTransformIntervals.sourceDeriv
#print axioms Qhl.BKTransformIntervals.sourceValid
