import Qhl.Examples.HubbardLCUEmbeddedAssertions
import Qhl.Logic.Syntax.Coherent
import Qhl.Logic.Syntax.AncillaPredicate
import Qhl.Logic.Syntax.Counted

/-! Coherent LCU cuts as formulas. A caller supplies the input predicate itself;
the shared proof retains its structure even when it includes a quantum reference.
The weighted-tail maps are the existing independent mathematical expressions. -/
namespace Qhl.HubbardLCUCoherent
open Qhl HubbardLCU HubbardLCUArray Finset Syntax
open scoped ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R L : Type*} [Fintype L] [DecidableEq L]
variable (emb : WL x ↪ L)

noncomputable abbrev embeddedFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (T : Store R → System x →ₗ[ℂ] World x)
    (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : R → ℝ≥0) (c : Bool) : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ) :=
  input.coherent
    (fun s => QuantumInstantiation.squareLift emb (vacuumMap x) (T s))
    (fun s => QuantumInstantiation.squareLift_contractive emb _ _ (vacuum_isometry x) (hT s))
    (fun s => δ s.2) c

@[simp] theorem embeddedFormula_defined
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (T : Store R → System x →ₗ[ℂ] World x)
    (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : R → ℝ≥0) (c : Bool) (s : Store R) :
    (embeddedFormula x emb input T hT δ c).Defined s ↔ input.Defined s :=
  QuantumPredicate.defined_coherent _ _ _ _ _ _

theorem embeddedFormula_eval
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (T : Store R → System x →ₗ[ℂ] World x)
    (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (δ : R → ℝ≥0) (c : Bool) (s : Store R) :
    (embeddedFormula x emb input T hT δ c).eval s =
      coherentEffect (input.eval s)
        (QuantumInstantiation.squareLift emb (vacuumMap x) (T s)) (δ s.2) c :=
  QuantumPredicate.eval_coherent _ _ _ _ _ _

/-- A local physical gate transports an embedded coherent cut. Interpretation
and domain transport are shared; the caller supplies only the local map identity. -/
theorem embeddedFormula_unitary
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (T T' : Store R → System x →ₗ[ℂ] World x)
    (hT : ∀ s, LinearMap.adjoint (T s) ∘ₗ T s ≤ 1)
    (hT' : ∀ s, LinearMap.adjoint (T' s) ∘ₗ T' s ≤ 1)
    (δ : R → ℝ≥0) (c : Bool) (φ : ClassicalFormula (Store R) (QubitCells L))
    {k : ℕ} (r : RegExpr (Store R) (WL x) k)
    (hr : ∀ s, Function.Injective (r s))
    (U : ∀ s, UnitaryOp (TSpace (QubitCells (WL x)) (r s)))
    (hstep : ∀ s, φ.eval s → regLift (D := QubitCells (WL x)) ⟨r s, hr s⟩ (U s) ∘ₗ T s = T' s) :
    TotDerivable
      (AssertionFormula.mk φ (fun _ => univ) (embeddedFormula x emb input T hT δ c)).toSource
      (.unitary k (fun s i => emb (r s i)) U)
      (AssertionFormula.mk φ (fun _ => univ) (embeddedFormula x emb input T' hT' δ c)).toSource := by
  apply AssertionFormula.unitary_formula (D := QubitCells L) (fun s i => emb (r s i)) U
    ⟨φ, fun _ => univ, embeddedFormula x emb input T hT δ c⟩
    ⟨φ, fun _ => univ, embeddedFormula x emb input T' hT' δ c⟩
    (fun s h => ⟨h.1, (embeddedFormula_defined x emb input T' hT' δ c s).mpr
      ((embeddedFormula_defined x emb input T hT δ c s).mp h.2)⟩)
    (fun s _ => emb.injective.comp (hr s))
  intro s h
  apply le_of_eq
  symm
  simp only [QuantumPredicate.liftF_self, embeddedFormula_eval]
  have pull := QuantumInstantiation.regLift_coherentEffect_pull (D := QubitCells L)
    (H := System x) emb (r s) (hr s) (U s)
  have hp := pull (vacuumMap x) (T s) (T' s)
  have hp' := hp (hstep s h.1)
  exact hp' (input.eval s) (δ s.2) c


noncomputable abbrev coherentFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) :=
  embeddedFormula x emb input
    (fun s => coherentMap x hx (coef s.1) (A (parameters s)) (B (parameters s)))
    (fun s => by rw [coherent_gram]; exact hAB (parameters s)) δ c

noncomputable abbrev preparationFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (j : Store R → ℕ) :=
  embeddedFormula x emb input
    (fun s => preparationMap x hx (coef s.1) (A (parameters s)) (B (parameters s)) (j s))
    (fun s => by rw [preparation_gram]; exact hAB (parameters s)) δ c

noncomputable abbrev selectionFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (l : Store R → ℕ) :=
  embeddedFormula x emb input
    (fun s => selectionMap x hx (coef s.1) (A (parameters s)) (B (parameters s)) (l s))
    (fun s => by rw [selection_gram]; exact hAB (parameters s)) δ c

noncomputable abbrev selectionMiddleFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (l j : Store R → ℕ) :=
  embeddedFormula x emb input
    (fun s => selectionMiddleMap x hx (coef s.1) (A (parameters s)) (B (parameters s))
      (lCell x hx (l s)) (j s))
    (fun s => by rw [selectionMiddle_gram]; exact hAB (parameters s)) δ c

/-- A complete assertion at the coherent LCU interface. Quantum-family helpers
remain available for local mathematical cuts. -/
noncomputable abbrev coherentAssertionFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool)
    (φ : ClassicalFormula (Store R) (QubitCells L)) : AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ, coherentFormula x hx emb input A B hAB δ c⟩

/-- Complete assertion at the preparation cut. -/
noncomputable abbrev preparationAssertionFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (j : Store R → ℕ)
    (φ : ClassicalFormula (Store R) (QubitCells L)) : AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ, preparationFormula x hx emb input A B hAB δ c j⟩

/-- Complete assertion at the selection cut. -/
noncomputable abbrev selectionAssertionFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (l : Store R → ℕ)
    (φ : ClassicalFormula (Store R) (QubitCells L)) : AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ, selectionFormula x hx emb input A B hAB δ c l⟩

/-- Complete assertion at the selectionMiddle cut. -/
noncomputable abbrev selectionMiddleAssertionFormula
    (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (c : Bool) (l j : Store R → ℕ)
    (φ : ClassicalFormula (Store R) (QubitCells L)) : AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ, selectionMiddleFormula x hx emb input A B hAB δ c l j⟩

section Interpretation
variable (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
variable (K : EndM (QubitCells L) univ) (hK : IsEffect K)
variable (hinput : ∀ s, input.Defined s) (einput : ∀ s, input.eval s = K)
include hinput einput
variable (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
variable (δ : R → ℝ≥0) (c : Bool)

theorem coherentFormula_source (φ : Store R → Prop) :
    (coherentFormula x hx emb input A B hAB δ c).toSource φ =
      CQAssertion.ofAssn (embeddedCoherentAssertion x hx emb K hK A B hAB δ c) φ := by
  apply QuantumPredicate.toSource_eq_of_eval
  · intro s
    exact (embeddedFormula_defined _ _ _ _ _ _ _ _).mpr (hinput s)
  · intro s
    rw [embeddedFormula_eval, einput]
    rfl

end Interpretation

end Qhl.HubbardLCUCoherent
