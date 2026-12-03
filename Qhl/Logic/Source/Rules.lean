import Qhl.Logic.Source.Lazy
import Qhl.Logic.Source.MeasurementAll
import Qhl.Logic.Source.ScalarKraus
import Qhl.Logic.Source.LoopGhost
import Qhl.Logic.Source.Variable
import Qhl.Logic.Source.Accumulation
import Qhl.Logic.Source.AccumulationDomain

/-! # The common QEDIA source proof systems

The primitive rules are strict Mask, all-outcome measurement, active-domain
Consequence, normalized Accum1, subnormalized Accum2, and the joint total-loop
rule. Convenience rules below are derived from these primitives. Soundness is
proved directly from this judgment; there is no backend proof premise.
-/

namespace Qhl

open scoped NNReal

universe u

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type u}

namespace CQAssertion

/-- The source initialization precondition retains the classical condition and domain. -/
noncomputable def initPreSource (A : CQAssertion σT D) (S : σT → Finset L) :
    CQAssertion σT D where
  classical := A.classical
  defined := A.defined
  quantum := A.quantum.initPre S

/-- The source unitary precondition requires a distinct register and a defined postpredicate. -/
noncomputable def unitaryPreSource (A : CQAssertion σT D) {k : ℕ}
    (r : RegExpr σT L k) (U : ∀ σ, UnitaryOp (TSpace D (r σ))) :
    CQAssertion σT D where
  classical := A.classical
  defined σ := Function.Injective (r σ) ∧ A.defined σ
  quantum := A.quantum.unitaryPre r U

end CQAssertion

inductive ParDerivable : CQAssertion σT D → Prog σT D →
    CQAssertion σT D → Prop where
  /-- Skip preserves the source assertion. -/
  | skip (A : CQAssertion σT D) : ParDerivable A .skip A
  /-- Assignment substitutes throughout the source assertion. -/
  | assign (f : σT → σT) (A : CQAssertion σT D) :
      ParDerivable (A.subst f) (.assign f) A
  /-- Quantum initialization, retaining the finite-block convention. -/
  | initProg (S : σT → Finset L) (A : CQAssertion σT D) :
      ParDerivable (A.initPreSource S) (.init S) A
  /-- A unitary applied to a distinct register. -/
  | unitary {k : ℕ} (r : RegExpr σT L k)
      (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (A : CQAssertion σT D) :
      ParDerivable (A.unitaryPreSource r U) (.unitary k r U) A
  /-- All-outcome measurement with the original classical precondition. -/
  | measureAll {m k : ℕ} (r : RegExpr σT L k)
      (M : ∀ σ, QMeasure m (TSpace D (r σ)))
      (x : SourceVariable σT (Fin m)) (A : CQAssertion σT D) :
      ParDerivable (A.measureAllPreSource r M x.set)
        (.measure m k r M x.set) A
  /-- Move a strict quantum mask to the classical postcondition. -/
  | mask {A B : CQAssertion σT D} {P : Prog σT D} (b : σT → Prop) :
      ParDerivable A P (B.quantumMask b) →
      ParDerivable A P
        (B.withClassical fun σ => B.classical σ ∧ b σ)
  /-- Sequential composition. -/
  | seq {A B C : CQAssertion σT D} {P₁ P₂ : Prog σT D} :
      ParDerivable A P₁ B → ParDerivable B P₂ C →
      ParDerivable A (.seq P₁ P₂) C
  /-- A classical guard selects one of two proofs with the same source precondition. -/
  | cond {A B : CQAssertion σT D} {P₁ P₀ : Prog σT D} (b : σT → Bool) :
      ParDerivable (A.withClassical fun σ => A.classical σ ∧ b σ = true) P₁ B →
      ParDerivable (A.withClassical fun σ => A.classical σ ∧ b σ = false) P₀ B →
      ParDerivable A (.ite b P₁ P₀) B
  /-- Partial-correctness loop with source invariant. -/
  | whileLoop {A : CQAssertion σT D} {P : Prog σT D} (b : σT → Bool) :
      ParDerivable (A.withClassical fun σ => A.classical σ ∧ b σ = true) P A →
      ParDerivable A (.while b P)
        (A.withClassical fun σ => A.classical σ ∧ b σ = false)
  /-- Consequence compares active classical/domain states and their effects. -/
  | conseqDomain {A A' B' B : CQAssertion σT D} {P : Prog σT D} :
      CQAssertion.DomainEntails A A' → ParDerivable A' P B' →
      CQAssertion.DomainEntails B' B → ParDerivable A P B
  /-- Source Kraus accumulation with an operationally framed program and
  postpredicates defined under the common classical postcondition. -/
  | accum2 {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ) :
      (∀ i, ParDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) →
      ParDerivable (CQAssertion.krausSubnormalized φ A K hK) P
        (CQAssertion.krausSubnormalized ψ B K hK)
  /-- Source Accum1 merges exclusive classical outcomes under Kraus domination. -/
  | accum1 {ι : Type} [Fintype ι] (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (J : σT → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (hJ : ∀ σ, LinearMap.adjoint (J σ) ∘ₗ J σ ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
      (hdom : ∀ σ i (ρ : PDensity D), (ρ.conj (K σ i)).op ≤ (ρ.conj (J σ)).op) :
      (∀ i, ParDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) →
      ParDerivable (CQAssertion.kraus φ A K hK) P
        (CQAssertion.krausOne (fun σ => ∃ i, ψ i σ) B J hJ)

inductive TotDerivable : {σT : Type u} → CQAssertion σT D → Prog σT D →
    CQAssertion σT D → Prop where
  /-- Skip preserves the source assertion. -/
  | skip {σT : Type u} (A : CQAssertion σT D) : TotDerivable A .skip A
  /-- Assignment substitutes throughout the source assertion. -/
  | assign {σT : Type u} (f : σT → σT) (A : CQAssertion σT D) :
      TotDerivable (A.subst f) (.assign f) A
  /-- Quantum initialization, retaining the finite-block convention. -/
  | initProg {σT : Type u} (S : σT → Finset L) (A : CQAssertion σT D) :
      TotDerivable (A.initPreSource S) (.init S) A
  /-- A unitary applied to a distinct register. -/
  | unitary {σT : Type u} {k : ℕ} (r : RegExpr σT L k)
      (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (A : CQAssertion σT D) :
      TotDerivable (A.unitaryPreSource r U) (.unitary k r U) A
  /-- All-outcome measurement with the original classical precondition. -/
  | measureAll {σT : Type u} {m k : ℕ} (r : RegExpr σT L k)
      (M : ∀ σ, QMeasure m (TSpace D (r σ)))
      (x : SourceVariable σT (Fin m)) (A : CQAssertion σT D) :
      TotDerivable (A.measureAllPreSource r M x.set)
        (.measure m k r M x.set) A
  /-- Move a strict quantum mask to the classical postcondition. -/
  | mask {σT : Type u} {A B : CQAssertion σT D} {P : Prog σT D} (b : σT → Prop) :
      TotDerivable A P (B.quantumMask b) →
      TotDerivable A P
        (B.withClassical fun σ => B.classical σ ∧ b σ)
  /-- Sequential composition. -/
  | seq {σT : Type u} {A B C : CQAssertion σT D} {P₁ P₂ : Prog σT D} :
      TotDerivable A P₁ B → TotDerivable B P₂ C →
      TotDerivable A (.seq P₁ P₂) C
  /-- A classical guard selects one of two proofs with the same source precondition. -/
  | cond {σT : Type u} {A B : CQAssertion σT D} {P₁ P₀ : Prog σT D} (b : σT → Bool) :
      TotDerivable (A.withClassical fun σ => A.classical σ ∧ b σ = true) P₁ B →
      TotDerivable (A.withClassical fun σ => A.classical σ ∧ b σ = false) P₀ B →
      TotDerivable A (.ite b P₁ P₀) B
  /-- Total loop with joint invariant preservation and integer rank decrease.
  The product store supplies a fresh classical variable. The lifted executable
  body cannot read or write it; the entire invariant, including WD, ignores it. -/
  | whileLoop {σT : Type u} {A : CQAssertion σT D} {P : Prog σT D} (b : σT → Bool)
      (t : σT → Int) (hbound : ∀ σ, A.classical σ → 0 ≤ t σ) :
      TotDerivable (A.mergedGhostPre b t)
        (P.mapStore (StoreLens.fst (R := Int))) (A.mergedGhostPost t) →
      TotDerivable A (.while b P)
        (A.withClassical fun σ => A.classical σ ∧ b σ = false)
  /-- Consequence compares active classical/domain states and their effects. -/
  | conseqDomain {σT : Type u} {A A' B' B : CQAssertion σT D} {P : Prog σT D} :
      CQAssertion.DomainEntails A A' → TotDerivable A' P B' →
      CQAssertion.DomainEntails B' B → TotDerivable A P B
  /-- Source Kraus accumulation with an operationally framed program and
  postpredicates defined under the common classical postcondition. -/
  | accum2Sub {σT : Type u} {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ) :
      (∀ i, TotDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) →
      TotDerivable (CQAssertion.krausSubnormalized φ A K hK) P
        (CQAssertion.krausSubnormalized ψ B K hK)
  /-- Source Accum1 merges exclusive classical outcomes under Kraus domination. -/
  | accum1 {σT : Type u} {ι : Type} [Fintype ι] (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (J : σT → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (hJ : ∀ σ, LinearMap.adjoint (J σ) ∘ₗ J σ ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
      (hdom : ∀ σ i (ρ : PDensity D), (ρ.conj (K σ i)).op ≤ (ρ.conj (J σ)).op) :
      (∀ i, TotDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) →
      TotDerivable (CQAssertion.kraus φ A K hK) P
        (CQAssertion.krausOne (fun σ => ∃ i, ψ i σ) B J hJ)

/-- Strict entailment remains an available sufficient instance. -/
theorem ParDerivable.conseq {A A' B' B : CQAssertion σT D} {P : Prog σT D}
    (ha : A.Entails A') (h : ParDerivable A' P B') (hb : B'.Entails B) :
    ParDerivable A P B :=
  .conseqDomain (CQAssertion.domainEntails_of_entails ha) h
    (CQAssertion.domainEntails_of_entails hb)

theorem TotDerivable.conseq {A A' B' B : CQAssertion σT D} {P : Prog σT D}
    (ha : A.Entails A') (h : TotDerivable A' P B') (hb : B'.Entails B) :
    TotDerivable A P B :=
  .conseqDomain (CQAssertion.domainEntails_of_entails ha) h
    (CQAssertion.domainEntails_of_entails hb)


open Finset
open scoped ComplexInnerProductSpace ComplexOrder

omit [∀ i, Inhabited (D i)] in
private theorem lazyMask_entails_mask (B : CQAssertion σT D) (b : σT → Prop) :
    (B.lazyMask b).Entails ((B.lazyMask b).quantumMask b) := by
  classical
  refine ⟨fun _ h => h, fun s _ => ⟨Iff.rfl, fun _ => ?_⟩⟩
  by_cases hb : b s <;>
    simp [CQAssertion.lazyMask, CQAssertion.quantumMask, Assn.mask, hb]

omit [∀ i, Inhabited (D i)] in
private theorem lazyMask_guard_entails (B : CQAssertion σT D) (b : σT → Prop) :
    ((B.lazyMask b).withClassical fun s => B.classical s ∧ b s).Entails
      (B.withClassical fun s => B.classical s ∧ b s) := by
  classical
  refine ⟨fun _ h => h, fun s hs => ⟨?_, ?_⟩⟩
  · exact ⟨fun h => h hs.2, fun h _ => h⟩
  · intro _
    simp [CQAssertion.lazyMask, CQAssertion.withClassical, Assn.mask, hs.2]

theorem TotDerivable.maskLazy {A B : CQAssertion σT D} {P : Prog σT D}
    (b : σT → Prop) (h : TotDerivable A P (B.lazyMask b)) :
    TotDerivable A P (B.withClassical fun s => B.classical s ∧ b s) :=
  .conseq (CQAssertion.entails_refl _)
    (.mask b (.conseq (CQAssertion.entails_refl _) h (lazyMask_entails_mask B b)))
    (lazyMask_guard_entails B b)

theorem ParDerivable.maskLazy {A B : CQAssertion σT D} {P : Prog σT D}
    (b : σT → Prop) (h : ParDerivable A P (B.lazyMask b)) :
    ParDerivable A P (B.withClassical fun s => B.classical s ∧ b s) :=
  .conseq (CQAssertion.entails_refl _)
    (.mask b (.conseq (CQAssertion.entails_refl _) h (lazyMask_entails_mask B b)))
    (lazyMask_guard_entails B b)

theorem TotDerivable.measureAxiom {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ s, QMeasure m (TSpace D (r s)))
    (x : SourceVariable σT (Fin m)) (A : CQAssertion σT D) :
    TotDerivable ((A.measureAllPreSource r M x.set).withClassical (fun _ => True))
      (.measure m k r M x.set) (A.withClassical (fun _ => True)) := by
  refine .conseqDomain ?_ (.measureAll r M x (A.withClassical fun _ => True))
    (CQAssertion.domainEntails_refl _)
  exact ⟨fun _ hs => ⟨fun _ => trivial, hs.2⟩, fun _ _ => le_rfl⟩

theorem ParDerivable.measureAxiom {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ s, QMeasure m (TSpace D (r s)))
    (x : SourceVariable σT (Fin m)) (A : CQAssertion σT D) :
    ParDerivable ((A.measureAllPreSource r M x.set).withClassical (fun _ => True))
      (.measure m k r M x.set) (A.withClassical (fun _ => True)) := by
  refine .conseqDomain ?_ (.measureAll r M x (A.withClassical fun _ => True))
    (CQAssertion.domainEntails_refl _)
  exact ⟨fun _ hs => ⟨fun _ => trivial, hs.2⟩, fun _ _ => le_rfl⟩

theorem TotDerivable.measureExact {m k : Nat} (r : RegExpr σT L k)
    (M : ∀ s, QMeasure m (TSpace D (r s))) (x : SourceVariable σT (Fin m))
    (A : CQAssertion σT D) :
    TotDerivable (A.measureExactPreSource r M x.set) (.measure m k r M x.set) A := by
  let b := fun s => A.classical s ∧ A.defined s
  let B := A.withClassical (fun _ => True)
  have h := TotDerivable.measureAxiom r M x (B.lazyMask b)
  refine .conseqDomain ?_ (.maskLazy (B := B) b h) ?_
  · exact ⟨fun _ hs => ⟨trivial, hs.2, fun _ hi => hi.2⟩, fun _ _ => le_rfl⟩
  · exact ⟨fun _ hs => hs.1.2, fun _ _ => le_rfl⟩

theorem ParDerivable.measureExact {m k : Nat} (r : RegExpr σT L k)
    (M : ∀ s, QMeasure m (TSpace D (r s))) (x : SourceVariable σT (Fin m))
    (A : CQAssertion σT D) :
    ParDerivable (A.measureExactPreSource r M x.set) (.measure m k r M x.set) A := by
  let b := fun s => A.classical s ∧ A.defined s
  let B := A.withClassical (fun _ => True)
  have h := ParDerivable.measureAxiom r M x (B.lazyMask b)
  refine .conseqDomain ?_ (.maskLazy (B := B) b h) ?_
  · exact ⟨fun _ hs => ⟨trivial, hs.2, fun _ hi => hi.2⟩, fun _ _ => le_rfl⟩
  · exact ⟨fun _ hs => hs.1.2, fun _ _ => le_rfl⟩

omit [∀ i, Inhabited (D i)] in
private theorem dual_domination (B K J : EndM D (univ : Finset L))
    (hB : B.IsPositive)
    (hdom : ∀ ρ : PDensity D, (ρ.conj K).op ≤ (ρ.conj J).op) :
    LinearMap.adjoint K ∘ₗ B ∘ₗ K ≤ LinearMap.adjoint J ∘ₗ B ∘ₗ J := by
  rw [le_iff_inner_le]
  intro v
  have ht := trace_comp_mono hB (hdom ⟨outerLM v v, isPositive_outerLM_self v⟩)
  simp only [PDensity.conj_op, conj_outerLM, trace_comp_outerLM] at ht
  simpa only [LinearMap.comp_apply, LinearMap.adjoint_inner_right] using ht

private theorem accumOne_masked_post {ι : Type*} [Fintype ι]
    (ψ : ι → σT → Prop) (B : CQAssertion σT D)
    (K : σT → ι → EndM D (univ : Finset L))
    (J : σT → EndM D (univ : Finset L))
    (hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1)
    (hJ : ∀ s, LinearMap.adjoint (J s) ∘ₗ J s ≤ 1)
    (hexcl : ∀ s i j, i ≠ j → ψ i s → ¬ ψ j s)
    (hdom : ∀ s i (ρ : PDensity D), (ρ.conj (K s i)).op ≤ (ρ.conj (J s)).op) :
    (CQAssertion.krausSubnormalized
      (fun s => (∃ i, ψ i s) ∧ B.defined s)
      (fun i => B.quantumMask (ψ i)) K hK).DomainEntails
      (CQAssertion.krausOne (fun s => ∃ i, ψ i s) B J hJ) := by
  classical
  constructor
  · intro s hs
    exact ⟨hs.1.1, fun _ => hs.1.2⟩
  · intro s hs
    obtain ⟨j, hj⟩ := hs.1.1
    change (∑ i, LinearMap.adjoint (K s i) ∘ₗ
      (B.quantum.mask (ψ i)).op s ∘ₗ K s i) ≤
      ∑ _ : Unit, LinearMap.adjoint (J s) ∘ₗ B.quantum.op s ∘ₗ J s
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single j]
    · rw [Assn.mask_op_of_pos hj]
      exact dual_domination _ _ _ (B.quantum.isPositive s) (hdom s j)
    · intro i _ hij
      rw [Assn.mask_op_of_neg (fun hi => hexcl s i j hij hi hj)]
      simp
    · simp

theorem TotDerivable.accum1Sub {ι : Type} [Fintype ι]
    (φ : σT → Prop) (ψ : ι → σT → Prop)
    (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
    (K : σT → ι → EndM D (univ : Finset L))
    (J : σT → EndM D (univ : Finset L))
    (hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1)
    (hJ : ∀ s, LinearMap.adjoint (J s) ∘ₗ J s ≤ 1)
    (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun s => K s i))
    (hexcl : ∀ s i j, i ≠ j → ψ i s → ¬ ψ j s)
    (hdom : ∀ s i (ρ : PDensity D), (ρ.conj (K s i)).op ≤ (ρ.conj (J s)).op)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
    TotDerivable (CQAssertion.krausSubnormalized φ A K hK) P
      (CQAssertion.krausOne (fun s => ∃ i, ψ i s) B J hJ) := by
  let χ := fun s => (∃ i, ψ i s) ∧ B.defined s
  have hi (i : ι) : TotDerivable ((A i).withClassical φ) P
      ((B.quantumMask (ψ i)).withClassical χ) := by
    refine .conseqDomain (CQAssertion.domainEntails_refl _) (h i) ?_
    refine ⟨fun s hs => ⟨⟨⟨i, hs.1⟩, hs.2⟩, hs.2⟩, fun s hs => ?_⟩
    change B.quantum.op s ≤ (B.quantum.mask (ψ i)).op s
    rw [Assn.mask_op_of_pos (φ := ψ i) hs.1]
  exact .conseqDomain (CQAssertion.domainEntails_refl _)
    (.accum2Sub φ χ A (fun i => B.quantumMask (ψ i)) K hK P hframe
      (fun _ hs _ => hs.2) hi)
    (accumOne_masked_post ψ B K J hK hJ hexcl hdom)

theorem ParDerivable.accum1Sub {ι : Type} [Fintype ι]
    (φ : σT → Prop) (ψ : ι → σT → Prop)
    (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
    (K : σT → ι → EndM D (univ : Finset L))
    (J : σT → EndM D (univ : Finset L))
    (hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1)
    (hJ : ∀ s, LinearMap.adjoint (J s) ∘ₗ J s ≤ 1)
    (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun s => K s i))
    (hexcl : ∀ s i j, i ≠ j → ψ i s → ¬ ψ j s)
    (hdom : ∀ s i (ρ : PDensity D), (ρ.conj (K s i)).op ≤ (ρ.conj (J s)).op)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
    ParDerivable (CQAssertion.krausSubnormalized φ A K hK) P
      (CQAssertion.krausOne (fun s => ∃ i, ψ i s) B J hJ) := by
  let χ := fun s => (∃ i, ψ i s) ∧ B.defined s
  have hi (i : ι) : ParDerivable ((A i).withClassical φ) P
      ((B.quantumMask (ψ i)).withClassical χ) := by
    refine .conseqDomain (CQAssertion.domainEntails_refl _) (h i) ?_
    refine ⟨fun s hs => ⟨⟨⟨i, hs.1⟩, hs.2⟩, hs.2⟩, fun s hs => ?_⟩
    change B.quantum.op s ≤ (B.quantum.mask (ψ i)).op s
    rw [Assn.mask_op_of_pos (φ := ψ i) hs.1]
  exact .conseqDomain (CQAssertion.domainEntails_refl _)
    (.accum2 φ χ A (fun i => B.quantumMask (ψ i)) K hK P hframe
      (fun _ hs _ => hs.2) hi)
    (accumOne_masked_post ψ B K J hK hJ hexcl hdom)


theorem TotDerivable.accum2 {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
      TotDerivable (CQAssertion.kraus φ A K hK) P
        (CQAssertion.kraus ψ B K hK) :=
  .accum2Sub φ ψ A B K (fun s => (hK s).le) P hframe hdom h

theorem TotDerivable.convex2 {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) (P : Prog σT D)
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
      TotDerivable (CQAssertion.convex φ A p hp) P
        (CQAssertion.convex ψ B p hp) := by
  rw [CQAssertion.convex_eq_scalarK φ, CQAssertion.convex_eq_scalarK ψ]
  exact .accum2Sub _ _ _ _ _ _ P (fun i => CQAssertion.scalarK_frame P (p i)) hdom h

theorem TotDerivable.convex1 {ι : Type} [Fintype ι] [Nonempty ι]
      (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) (P : Prog σT D)
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
      TotDerivable (CQAssertion.convex φ A p hp) P
        (CQAssertion.scaled (fun σ => ∃ i, ψ i σ) B
          (CQAssertion.convexMax p) (CQAssertion.convexMax_le_one p hp)) := by
  rw [CQAssertion.convex_eq_scalarK]
  exact .conseqDomain (CQAssertion.domainEntails_refl _)
    (.accum1Sub φ ψ A B _ _ _ (fun _ => CQAssertion.scalarK_contractive _
      (CQAssertion.convexMax_le_one p hp)) P (fun i => CQAssertion.scalarK_frame P (p i))
      hexcl (fun _ i => CQAssertion.scalarK_dominated _ _ (CQAssertion.le_convexMax p i)) h)
    (CQAssertion.singleton_scalarK_entails_scaled _ B _ _)

theorem ParDerivable.convex2 {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) (P : Prog σT D)
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
      ParDerivable (CQAssertion.convex φ A p hp) P
        (CQAssertion.convex ψ B p hp) := by
  rw [CQAssertion.convex_eq_scalarK φ, CQAssertion.convex_eq_scalarK ψ]
  exact .accum2 _ _ _ _ _ _ P (fun i => CQAssertion.scalarK_frame P (p i)) hdom h

theorem ParDerivable.convex1 {ι : Type} [Fintype ι] [Nonempty ι]
      (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) (P : Prog σT D)
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
      ParDerivable (CQAssertion.convex φ A p hp) P
        (CQAssertion.scaled (fun σ => ∃ i, ψ i σ) B
          (CQAssertion.convexMax p) (CQAssertion.convexMax_le_one p hp)) := by
  rw [CQAssertion.convex_eq_scalarK]
  exact .conseqDomain (CQAssertion.domainEntails_refl _)
    (.accum1Sub φ ψ A B _ _ _ (fun _ => CQAssertion.scalarK_contractive _
      (CQAssertion.convexMax_le_one p hp)) P (fun i => CQAssertion.scalarK_frame P (p i))
      hexcl (fun _ i => CQAssertion.scalarK_dominated _ _ (CQAssertion.le_convexMax p i)) h)
    (CQAssertion.singleton_scalarK_entails_scaled _ B _ _)

/-- Selected outcomes are derived using all-outcome measurement and Rule-Mask.
The omitted operands must remain defined because quantum masking is strict. -/
theorem ParDerivable.measureSelected {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (x : SourceVariable σT (Fin m)) (S : σT → Fin m → Bool)
    (A : CQAssertion σT D) (hS : ∀ i σ, S (x.set i σ) = S σ)
    (hdom : ∀ σ, (A.measureSelectedPreSource r M x.set S).classical σ →
      (∀ i, S σ i = true → A.defined (x.set i σ)) → ∀ i, A.defined (x.set i σ)) :
    ParDerivable (A.measureSelectedPreSource r M x.set S)
      (.measure m k r M x.set) (A.measureSelectedPostSource x.get S) := by
  apply ParDerivable.conseq
    (CQAssertion.measureSelectedPreSource_all A r M x S hS hdom)
  · exact .mask _ (.measureAll r M x (A.measureSelectionOperand x.get S))
  · exact CQAssertion.measureSelectionOperand_post A x.get S

/-- Selected outcomes are derived using all-outcome measurement and Rule-Mask.
The omitted operands must remain defined because quantum masking is strict. -/
theorem TotDerivable.measureSelected {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (x : SourceVariable σT (Fin m)) (S : σT → Fin m → Bool)
    (A : CQAssertion σT D) (hS : ∀ i σ, S (x.set i σ) = S σ)
    (hdom : ∀ σ, (A.measureSelectedPreSource r M x.set S).classical σ →
      (∀ i, S σ i = true → A.defined (x.set i σ)) → ∀ i, A.defined (x.set i σ)) :
    TotDerivable (A.measureSelectedPreSource r M x.set S)
      (.measure m k r M x.set) (A.measureSelectedPostSource x.get S) := by
  apply TotDerivable.conseq
    (CQAssertion.measureSelectedPreSource_all A r M x S hS hdom)
  · exact .mask _ (.measureAll r M x (A.measureSelectionOperand x.get S))
  · exact CQAssertion.measureSelectionOperand_post A x.get S

/-- The original single-outcome rule is a derived singleton-selection rule.
The freshness argument is retained for compatibility with the printed source rule;
the additional premise supplies definedness of every substituted operand. -/
theorem ParDerivable.measure {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (x y : SourceVariable σT (Fin m)) (A : CQAssertion σT D)
    (hxy : SourceVariable.Independent x y) (_hAy : A.FreshFor y)
    (hdom : ∀ σ, A.classical (x.set (y.get σ) σ) →
      A.defined (x.set (y.get σ) σ) → ∀ i, A.defined (x.set i σ)) :
    ParDerivable (A.measureOutcomePreSource r M x.set y.get)
      (.measure m k r M x.set) (A.measureOutcomePostSource x.get y.get) := by
  apply ParDerivable.conseq
    (CQAssertion.measureSelectedPreSource_singleton A r M x.set y.get).1
  · apply ParDerivable.measureSelected r M x (fun σ i => decide (i = y.get σ)) A
    · intro i σ
      funext j
      rw [hxy.1]
    · intro σ hc hd
      exact hdom σ (hc (y.get σ) (by simp)) (hd (y.get σ) (by simp))
  · exact (CQAssertion.measureSelectedPostSource_singleton A x.get y.get).1

/-- The original single-outcome rule is a derived singleton-selection rule.
The freshness argument is retained for compatibility with the printed source rule;
the additional premise supplies definedness of every substituted operand. -/
theorem TotDerivable.measure {m k : ℕ} (r : RegExpr σT L k)
    (M : ∀ σ, QMeasure m (TSpace D (r σ)))
    (x y : SourceVariable σT (Fin m)) (A : CQAssertion σT D)
    (hxy : SourceVariable.Independent x y) (_hAy : A.FreshFor y)
    (hdom : ∀ σ, A.classical (x.set (y.get σ) σ) →
      A.defined (x.set (y.get σ) σ) → ∀ i, A.defined (x.set i σ)) :
    TotDerivable (A.measureOutcomePreSource r M x.set y.get)
      (.measure m k r M x.set) (A.measureOutcomePostSource x.get y.get) := by
  apply TotDerivable.conseq
    (CQAssertion.measureSelectedPreSource_singleton A r M x.set y.get).1
  · apply TotDerivable.measureSelected r M x (fun σ i => decide (i = y.get σ)) A
    · intro i σ
      funext j
      rw [hxy.1]
    · intro σ hc hd
      exact hdom σ (hc (y.get σ) (by simp)) (hd (y.get σ) (by simp))
  · exact (CQAssertion.measureSelectedPostSource_singleton A x.get y.get).1

end Qhl
