import Qhl.Logic.Syntax.ProductStateBridge

/-! Product predicates on a specified subregister, retaining every local state
as a syntax operand. This is used for vacuum factors beside a supplied effect. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

noncomputable def subsetCell (S : Finset L) (i : Fin (Fintype.card ↥S)) : L :=
  ((Fintype.equivFin ↥S).symm i).val

theorem subsetCell_injective (S : Finset L) : Function.Injective (subsetCell S) :=
  Subtype.val_injective.comp (Fintype.equivFin ↥S).symm.injective

theorem subsetProduct_signature (S : Finset L) :
    univ.biUnion (fun i : Fin (Fintype.card ↥S) => {subsetCell S i}) = S := by
  ext q
  simp only [mem_biUnion, mem_univ, mem_singleton, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin ↥S).symm i).property
  · intro h
    exact ⟨(Fintype.equivFin ↥S) ⟨q, h⟩,
      congrArg Subtype.val ((Fintype.equivFin ↥S).symm_apply_apply ⟨q, h⟩).symm⟩

noncomputable def subsetProductFormula (S : Finset L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) : QuantumPredicate σ D (fun _ => S) :=
  cast (congrArg (QuantumPredicate σ D) (funext fun _ => subsetProduct_signature S))
    (QuantumPredicate.finiteTensor (fun i => {subsetCell S i})
      (fun i => .state (FormalState.localVector (subsetCell S i) ψ)))

theorem subsetTensor_eq_product (S : Finset L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    castH D (subsetProduct_signature S)
      (tenvFamily D (fun i : Fin (Fintype.card ↥S) => {subsetCell S i})
        (fun i => (FormalState.localVector (subsetCell S i) ψ).eval s)) =
      prodV D (W := S) (ψ s) := by
  apply PiLp.ext
  intro k
  simp only [castH_apply, tenvFamily_apply, FormalState.eval_localVector,
    singleton_product_apply, prodV_apply]
  exact (Fintype.equivFin ↥S).symm.prod_comp (fun i : ↥S => ψ s i (k i))

theorem eval_subsetProductFormula (S : Finset L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (subsetProductFormula S ψ).eval s =
      outerLM (prodV D (W := S) (ψ s)) (prodV D (W := S) (ψ s)) := by
  have cast_outer {S T : Finset L} (h : S = T) (v : HS D S) :
      cast (congrArg (EndM D) h) (outerLM v v) =
        outerLM (castH D h v) (castH D h v) := by subst T; rfl
  rw [subsetProductFormula, QuantumPredicate.eval_signature_cast
    (funext fun _ : σ => subsetProduct_signature S), finiteTensor_states,
    cast_outer (subsetProduct_signature S), subsetTensor_eq_product S ψ s]

theorem defined_subsetProductFormula (S : Finset L)
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (hψ : ∀ s i, ‖ψ s i‖ = 1) (s : σ) :
    (subsetProductFormula S ψ).Defined s := by
  rw [subsetProductFormula, QuantumPredicate.defined_signature_cast
    (funext fun _ : σ => subsetProduct_signature S)]
  apply QuantumPredicate.defined_finiteTensor
  · intro i
    exact FormalState.defined_localVector _ ψ hψ s
  · intro i j hij
    simp only [disjoint_singleton_left, mem_singleton]
    exact fun he => hij (subsetCell_injective S he)

/-- One independently supplied effect symbol on its declared fixed signature. -/
noncomputable def effectParameter (S : Finset L) (K : EndM D S) (hK : IsEffect K) :
    QuantumPredicate σ D (fun _ => S) :=
  .atom {
    arity := Fintype.card ↥S
    register _ := subsetCell S
    support_eq _ := by
      ext q
      simpa only [mem_image, mem_univ, true_and, mem_biUnion, mem_singleton, eq_comm] using
        Iff.of_eq (congrArg (q ∈ ·) (subsetProduct_signature S))
    op _ := K
    effect _ _ := hK }

@[simp] theorem defined_effectParameter (S : Finset L) (K : EndM D S) (hK : IsEffect K)
    (s : σ) : (effectParameter S K hK).Defined s := subsetCell_injective S

@[simp] theorem eval_effectParameter (S : Finset L) (K : EndM D S) (hK : IsEffect K)
    (s : σ) : (effectParameter S K hK).eval s = K := rfl

/-- An independently supplied store-indexed mathematical effect parameter. -/
noncomputable def effectFamilyParameter (S : Finset L) (K : σ → EndM D S)
    (hK : ∀ s, IsEffect (K s)) : QuantumPredicate σ D (fun _ => S) :=
  .atom {
    arity := Fintype.card ↥S
    register _ := subsetCell S
    support_eq _ := by
      ext q
      simpa only [mem_image, mem_univ, true_and, mem_biUnion, mem_singleton, eq_comm] using
        Iff.of_eq (congrArg (q ∈ ·) (subsetProduct_signature S))
    op := K
    effect s _ := hK s }

@[simp] theorem defined_effectFamilyParameter (S : Finset L) (K : σ → EndM D S)
    (hK : ∀ s, IsEffect (K s)) (s : σ) :
    (effectFamilyParameter S K hK).Defined s := subsetCell_injective S

@[simp] theorem eval_effectFamilyParameter (S : Finset L) (K : σ → EndM D S)
    (hK : ∀ s, IsEffect (K s)) (s : σ) :
    (effectFamilyParameter S K hK).eval s = K s := rfl

end Qhl.Syntax
