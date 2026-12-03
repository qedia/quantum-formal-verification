import Qhl.Logic.Syntax.Affine

/-! Coherent-map predicates use an explicit input operand, then full ambient
complementation and normalized slack. The map is a mathematical symbol. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
open scoped NNReal ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

theorem adjoint_contraction_bound (T : EndM D univ)
    (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) : T ∘ₗ LinearMap.adjoint T ≤ 1 := by
  have h := (isEffect_rectangular_conj (E := HS D univ) isEffect_one T hT).2
  simpa only [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp] using h

noncomputable def coherent (A : QuantumPredicate σ D (fun _ => univ))
    (T : σ → EndM D univ) (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : σ → ℝ≥0) (c : Bool) : QuantumPredicate σ D (fun _ => univ) :=
  ((sandwich T (fun s => adjoint_contraction_bound (T s) (hT s)) A).complemented c).withSlack δ

@[simp] theorem defined_coherent (A : QuantumPredicate σ D (fun _ => univ))
    (T : σ → EndM D univ) (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : σ → ℝ≥0) (c : Bool) (s : σ) :
    (A.coherent T hT δ c).Defined s ↔ A.Defined s := by
  simp only [coherent, defined_withSlack, defined_complemented, defined_sandwich]

theorem eval_coherent (A : QuantumPredicate σ D (fun _ => univ))
    (T : σ → EndM D univ) (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : σ → ℝ≥0) (c : Bool) (s : σ) :
    (A.coherent T hT δ c).eval s = coherentEffect (A.eval s) (T s) (δ s) c := by
  simp only [coherent, eval_withSlack, eval_complemented, eval_sandwich, coherentEffect]

end Qhl.Syntax.QuantumPredicate
