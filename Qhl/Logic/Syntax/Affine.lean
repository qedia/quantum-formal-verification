import Qhl.Logic.Syntax.StateRules
import Qhl.Logic.AlmostSure
import Qhl.Logic.Syntax.OperatorSymbols
import Qhl.HSpace.CoherentEffect

/-! Normalized slack and full complementation retain the original predicate
as an explicit operand. Used for coherent and approximate specifications. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
open scoped NNReal ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

/-- Total complement interpretation preserves the classical condition. The
total-domain premise is required to identify the result with an `ofAssn` view. -/
theorem toSource_neg_of_total (A : QuantumPredicate σ D (fun _ => univ))
    (hA : ∀ s, A.Defined s) (φ : σ → Prop) :
    A.neg.toSource φ = CQAssertion.ofAssn (A.toSource φ).quantum.compl φ := by
  refine toSource_eq_of_eval A.neg hA (A.toSource φ).quantum.compl ?_ φ
  intro s
  rw [Assn.compl_op, ← eval_eq_toSource_op A φ s (hA s)]
  rfl


noncomputable def slackWeights (δ : ℝ≥0) : Fin 2 → ℝ≥0 :=
  ![(1 + δ)⁻¹, δ / (1 + δ)]

theorem slackWeights_sum (δ : ℝ≥0) : ∑ i, slackWeights δ i ≤ 1 := by
  have h : (1 + δ : ℝ≥0) ≠ 0 := ne_of_gt (by positivity)
  simp only [slackWeights, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [← one_div, ← add_div, div_self h]

noncomputable def withSlack (A : QuantumPredicate σ D (fun _ => univ))
    (δ : σ → ℝ≥0) : QuantumPredicate σ D (fun _ => univ) :=
  weighted (fun s => slackWeights (δ s)) (fun s => slackWeights_sum (δ s))
    ![A, .neg (.zero (fun _ => univ))]

@[simp] theorem defined_withSlack (A : QuantumPredicate σ D (fun _ => univ))
    (δ : σ → ℝ≥0) (s : σ) : (A.withSlack δ).Defined s ↔ A.Defined s := by
  rw [withSlack, defined_weighted]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Defined, and_true]

theorem eval_withSlack (A : QuantumPredicate σ D (fun _ => univ))
    (δ : σ → ℝ≥0) (s : σ) :
    (A.withSlack δ).eval s = (((1 + (δ s : ℝ))⁻¹ : ℝ) : ℂ) • A.eval s +
      (((δ s : ℝ) / (1 + (δ s : ℝ)) : ℝ) : ℂ) • 1 := by
  rw [withSlack, eval_weighted]
  simp only [slackWeights, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval, sub_zero, NNReal.coe_add, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_div]

noncomputable def complemented (A : QuantumPredicate σ D (fun _ => univ))
    (c : Bool) : QuantumPredicate σ D (fun _ => univ) :=
  if c then .neg A else A

@[simp] theorem defined_complemented (A : QuantumPredicate σ D (fun _ => univ))
    (c : Bool) (s : σ) : (A.complemented c).Defined s ↔ A.Defined s := by
  cases c <;> rfl

@[simp] theorem eval_complemented (A : QuantumPredicate σ D (fun _ => univ))
    (c : Bool) (s : σ) : (A.complemented c).eval s = if c then 1 - A.eval s else A.eval s := by
  cases c <;> rfl

end Qhl.Syntax.QuantumPredicate
