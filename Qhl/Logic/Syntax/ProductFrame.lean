import Qhl.Logic.Syntax.ProductRules
import Qhl.Logic.Syntax.SubsetProduct
import Qhl.Logic.Source.QuantumInstantiation
import Qhl.Logic.SubroutineState

/-! Placement of product-formula specifications with a fixed unused register. -/
namespace Qhl.Syntax
open Finset
variable {L' L : Type*} [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

/-- Product interpretation commutes with a change of classical store. -/
theorem product_pull {T : Type*} (e : T → σ)
    (f : σ → ∀ i, EuclideanSpace ℂ (D i))
    (φ : σ → Prop) :
    ((ambientProductFormula f).toSource φ).pull e =
      (ambientProductFormula (fun t => f (e t))).toSource (fun t => φ (e t)) := by
  rw [← QuantumPredicate.toSource_pull, pull_ambientProductFormula]
  rfl

/-- Placement of a structured product predicate agrees with source renaming.
The local factors remain syntax operands on their actual register image. -/
theorem subsetProduct_onReg (emb : L' ↪ L)
    (f : σ → ∀ i, EuclideanSpace ℂ (D i)) (hf : ∀ s i, ‖f s i‖ = 1)
    (φ : σ → Prop) :
    (subsetProductFormula (embRange emb) f).toSource φ =
      (((ambientProductFormula (fun s i => f s (emb i))).toSource φ).onReg emb) := by
  rw [toSource_ambientProductFormula _ (fun s i => hf s (emb i))]
  unfold QuantumPredicate.toSource CQAssertion.onReg CQAssertion.ofAssn
  congr 1
  · funext s
    exact propext ⟨fun _ => trivial, fun _ => defined_subsetProductFormula _ f hf s⟩
  · apply Assn.ext
    funext s
    simp only [defined_subsetProductFormula _ f hf s, if_true, eval_subsetProductFormula,
      Assn.embFrame_op, Assn.ofStateFam_op]
    change liftF D (subset_univ (embRange emb)) (outerLM (prodV D (W := embRange emb) (f s))
        (prodV D (W := embRange emb) (f s))) =
      liftF D (subset_univ (embRange emb)) (embOp D emb univ
        (outerLM (prodV (fun i => D (emb i)) (W := univ) (fun i => f s (emb i)))
          (prodV (fun i => D (emb i)) (W := univ) (fun i => f s (emb i)))))
    congr 1
    change _ = (embHSp D emb univ).toLinearEquiv.conj (outerLM _ _)
    rw [conj_isometryEquiv_outerLM, embHSp_prodV]

/-- A product on a placed register tensored with an independent complement
matches the existing framed state family, including both operand domains. -/
theorem subsetProduct_tensor_source (emb : L' ↪ L)
    (f : σ → ∀ i, EuclideanSpace ℂ (D i)) (hf : ∀ s i, ‖f s i‖ = 1)
    (R : EndM D (univ \ embRange emb)) (hR : IsEffect R) (φ : σ → Prop) :
    ((subsetProductFormula (embRange emb) f).tensor
      (effectFamilyParameter _ (fun _ => R) (fun _ => hR))).toSource φ =
      CQAssertion.ofAssn
        ((Assn.ofStateFam (fun s => prodV (fun i => D (emb i)) (W := univ)
          (fun i => f s (emb i)))
          (fun s => norm_prodV_eq_one _ (fun i => hf s (emb i)))).embFrame R hR) φ := by
  have hd (s : σ) :
      ((subsetProductFormula (embRange emb) f).tensor
        (effectFamilyParameter _ (fun _ => R) (fun _ => hR))).Defined s :=
    ⟨defined_subsetProductFormula _ f hf s, defined_effectFamilyParameter _ _ _ s,
      disjoint_embRange_sdiff _⟩
  unfold QuantumPredicate.toSource CQAssertion.ofAssn
  congr 1
  · funext s
    exact propext ⟨fun _ => trivial, fun _ => hd s⟩
  · apply Assn.ext
    funext s
    simp only [hd, if_true, Assn.embFrame_op, Assn.ofStateFam_op]
    change liftF _ (subset_univ _) (tenf _
      ((subsetProductFormula _ f).eval s) R) = _
    rw [eval_subsetProductFormula]
    have he : embOp D emb univ
        (outerLM (prodV (fun i => D (emb i)) (W := univ) (fun i => f s (emb i)))
          (prodV (fun i => D (emb i)) (W := univ) (fun i => f s (emb i)))) =
        outerLM (prodV D (W := embRange emb) (f s))
          (prodV D (W := embRange emb) (f s)) := by
      change (embHSp D emb univ).toLinearEquiv.conj (outerLM _ _) = _
      rw [conj_isometryEquiv_outerLM, embHSp_prodV]
    rw [he]
    rw [← liftF_castF_arg (D := D) (embRange_union_sdiff emb)
      (subset_univ _) (subset_univ _), QuantumPredicate.liftF_self]

/-- Place a verified product-state call, preserving a fixed product on the
complement. The embedding enforces distinct registers; classical conditions
and the literal placed program are retained. -/
theorem productFrame (emb : L' ↪ L)
    (f g : σ → ∀ i, EuclideanSpace ℂ (D i))
    (r : ∀ i, EuclideanSpace ℂ (D i))
    (hf : ∀ s i, ‖f s i‖ = 1) (hg : ∀ s i, ‖g s i‖ = 1)
    (hr : ∀ i, ‖r i‖ = 1)
    (houtF : ∀ s i, i ∈ univ \ embRange emb → f s i = r i)
    (houtG : ∀ s i, i ∈ univ \ embRange emb → g s i = r i)
    {φ ψ : σ → Prop} {P : Prog σ (fun i => D (emb i))}
    (h : TotDerivable ((ambientProductFormula (fun s i => f s (emb i))).toSource φ)
      P ((ambientProductFormula (fun s i => g s (emb i))).toSource ψ)) :
    TotDerivable ((ambientProductFormula f).toSource φ) (P.onReg emb)
      ((ambientProductFormula g).toSource ψ) := by
  let R := outerLM (prodV D (W := univ \ embRange emb) r)
    (prodV D (W := univ \ embRange emb) r)
  have hR : IsEffect R := isEffect_outerLM_self (norm_prodV_eq_one r hr)
  have endpoint (v : σ → ∀ i, EuclideanSpace ℂ (D i))
      (hv : ∀ s i, ‖v s i‖ = 1)
      (hout : ∀ s i, i ∈ univ \ embRange emb → v s i = r i) :
      (Assn.ofStateFam (fun s => prodV (fun i => D (emb i)) (W := univ)
        (fun i => v s (emb i)))
        (fun s => norm_prodV_eq_one _ (fun i => hv s (emb i)))).embFrame R hR =
      Assn.ofStateFam (fun s => prodV D (W := univ) (v s))
        (fun s => norm_prodV_eq_one _ (hv s)) := by
    apply Assn.ext
    funext s
    have he : prodV D (W := univ \ embRange emb) r =
        prodV D (W := univ \ embRange emb) (v s) :=
      by
        apply prodV_congr
        exact fun i hi => (hout s i hi).symm
    change ((prodA (σT := σ) (fun i => D (emb i)) (fun i => v s (emb i))
      (fun i => hv s (emb i))).embFrame R hR).op s = (prodA D (v s) (hv s)).op s
    dsimp only [R]
    simp only [he]
    exact congrArg (fun A : Assn σ D => A.op s) (Assn.embFrame_prodA emb (v s) (hv s))
  rw [toSource_ambientProductFormula _ (fun s i => hf s (emb i)),
    toSource_ambientProductFormula _ (fun s i => hg s (emb i))] at h
  have placed := TotDerivable.onRegFrame emb h R hR
  rw [endpoint f hf houtF, endpoint g hg houtG] at placed
  simpa only [toSource_ambientProductFormula f hf, toSource_ambientProductFormula g hg] using placed

end Qhl.Syntax
