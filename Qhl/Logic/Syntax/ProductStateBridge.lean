import Qhl.Logic.Syntax.ProductState
import Qhl.Logic.ForRule
import Qhl.Logic.Source.BasicDerived

namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type*}

theorem singleton_product_apply (q : L)
    (ψ : ∀ i, EuclideanSpace ℂ (D i)) (k : QIdx D {q}) :
    prodV D (W := {q}) ψ k = ψ q (k ⟨q, mem_singleton_self q⟩) := by
  rw [prodV_apply, Finset.prod_eq_single (⟨q, mem_singleton_self q⟩ : ↥({q} : Finset L))]
  · intro i _ hi
    exact False.elim (hi (Subtype.ext (mem_singleton.mp i.property)))
  · intro h
    exact False.elim (h (mem_univ _))

theorem productSignature_full :
    univ.biUnion (fun j : Fin (Fintype.card L) => {((Fintype.equivFin L).symm j)}) =
      (univ : Finset L) := by
  ext q
  simp only [mem_biUnion, mem_univ, mem_singleton, true_and, iff_true]
  exact ⟨(Fintype.equivFin L) q, by simp⟩

/-- Coherent tensor interpretation equals the literal existing product-state
family, not merely a new state with the same shape. -/
theorem localTensor_eq_product (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    castH D (productSignature_full (L := L))
      (tenvFamily D (fun j : Fin (Fintype.card L) => {((Fintype.equivFin L).symm j)})
        (fun j => (FormalState.localVector ((Fintype.equivFin L).symm j) ψ).eval s)) =
      prodV D (W := univ) (ψ s) := by
  apply PiLp.ext
  intro k
  simp only [castH_apply, tenvFamily_apply, FormalState.eval_localVector,
    singleton_product_apply, prodV_apply]
  let f : L → ℂ := fun i => ψ s i (k ⟨i, mem_univ i⟩)
  change (∏ j : Fin (Fintype.card L), f ((Fintype.equivFin L).symm j)) = ∏ i : ↥(univ : Finset L), f i
  rw [Finset.prod_coe_sort]
  exact (Fintype.equivFin L).symm.prod_comp f

noncomputable def ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) :
    QuantumPredicate σ D (fun _ => (univ : Finset L)) :=
  cast (congrArg (QuantumPredicate σ D)
    (funext fun _ => productSignature_full (L := L))) (productFormula ψ)

@[simp] theorem pull_ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i))
    {τ : Type*} (f : τ → σ) :
    (ambientProductFormula ψ).pull f = ambientProductFormula (ψ ∘ f) := by
  simp only [ambientProductFormula]
  rw [QuantumPredicate.pull_constant_cast (productSignature_full (L := L))]
  simp only [productFormula, QuantumPredicate.pull_finiteTensor, QuantumPredicate.pull,
    FormalState.pull_localVector]

@[simp] theorem subst_ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i))
    (f : σ → σ) :
    (ambientProductFormula ψ).subst f = ambientProductFormula (ψ ∘ f) := by
  rw [QuantumPredicate.subst_eq_pull, pull_ambientProductFormula]

private theorem cast_outer {S T : Finset L} (h : S = T) (v : HS D S) :
    cast (congrArg (EndM D) h) (outerLM v v) = outerLM (castH D h v) (castH D h v) := by
  subst T
  rfl

theorem eval_ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (ambientProductFormula ψ).eval s =
      outerLM (prodV D (W := univ) (ψ s)) (prodV D (W := univ) (ψ s)) := by
  have he := QuantumPredicate.eval_signature_cast
    (S := fun _ : σ => univ.biUnion (fun j : Fin (Fintype.card L) =>
      {((Fintype.equivFin L).symm j)})) (T := fun _ => univ)
    (funext fun _ => productSignature_full (L := L)) (productFormula ψ) s
  simp only [productFormula, finiteTensor_states] at he
  exact he.trans ((cast_outer (productSignature_full (L := L)) _).trans
    (congrArg (fun v => outerLM v v) (localTensor_eq_product ψ s)))

theorem defined_ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i))
    (hψ : ∀ s i, ‖ψ s i‖ = 1) (s : σ) : (ambientProductFormula ψ).Defined s := by
  apply (QuantumPredicate.defined_signature_cast
    (S := fun _ : σ => univ.biUnion (fun j : Fin (Fintype.card L) =>
      {((Fintype.equivFin L).symm j)})) (T := fun _ => univ)
    (funext fun _ => productSignature_full (L := L)) (productFormula ψ) s).mpr
  apply QuantumPredicate.defined_finiteTensor
  · intro i
    exact FormalState.defined_localVector _ ψ hψ s
  · intro i j hij
    simp only [Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact fun he => hij ((Fintype.equivFin L).symm.injective he)

/-- Full source endpoint bridge, including the complete definedness field. -/
theorem toSource_ambientProductFormula (ψ : σ → ∀ i, EuclideanSpace ℂ (D i))
    (hψ : ∀ s i, ‖ψ s i‖ = 1) (φ : σ → Prop) :
    (ambientProductFormula ψ).toSource φ =
      CQAssertion.ofAssn
        (Assn.ofStateFam (fun s => prodV D (W := univ) (ψ s))
          (fun s => norm_prodV_eq_one _ (hψ s))) φ := by
  unfold QuantumPredicate.toSource CQAssertion.ofAssn
  congr 1
  · funext s
    exact propext ⟨fun _ => trivial, fun _ => defined_ambientProductFormula ψ hψ s⟩
  · apply Assn.ext
    funext s
    simp only [defined_ambientProductFormula ψ hψ s, if_true,
      eval_ambientProductFormula, Assn.ofStateFam_op]
    apply liftF_injective D (subset_univ (univ : Finset L))
    exact liftF_liftF D _ _ _
end Qhl.Syntax
