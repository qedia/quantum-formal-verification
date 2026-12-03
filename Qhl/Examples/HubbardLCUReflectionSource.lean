import Qhl.Examples.HubbardLCUCoherentSource
import Qhl.Examples.HubbardLCUReflection
import Qhl.Logic.Source.BasicDerived

/-! Source derivations for the physical reflection cut. -/
namespace Qhl.HubbardQSPPolynomialData

open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal

variable (x : ℕ) (hx : 0 < x) {R : Type*}

/-- Negating the residual coefficient preserves the same Gram operator. -/
theorem admissible_reflection (A B : Parameters R → System x →ₗ[ℂ] System x)
    (hAB : Admissible x hx A B) : Admissible x hx A (fun p => -B p) := by
  intro p
  simpa only [map_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using hAB p

noncomputable def reflectionCallProgram : Prog (Store R) (QubitCells (WL x)) :=
  .unitary 1 (RegExpr.const (Reg.single (aC x (a0 x hx))))
    (fun _ => singleGate (QubitCells (WL x)) (aC x (a0 x hx)) Z)

/-- The physical reflection call at injected arguments admits arbitrary joint effects. -/
theorem embeddedReflectionFormulaCall {L : Type*} [Fintype L] [DecidableEq L] (emb : WL x ↪ L)
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (input : Syntax.QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
    (δ : R → ℝ≥0) (complemented : Bool) (χ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable
      ((coherentAssertionFormula x hx emb input A B hAB δ complemented χ).toSource)
      ((reflectionCallProgram x hx).onReg emb)
      ((coherentAssertionFormula x hx emb input A (fun p => -B p)
        (admissible_reflection x hx A B hAB) δ complemented χ).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented χ
    (fun _ => (Reg.single (aC x (a0 x hx))).toFun) (fun _ => (Reg.single _).inj)
    (fun _ => singleGate (QubitCells (WL x)) (aC x (a0 x hx)) Z)
  intro σ _
  exact reflection_coherentMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))


theorem reflectionFormulaCall (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (complemented : Bool) (χ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x)))
        :
    TotDerivable
      ((formula x hx K hK A B hAB δ complemented χ).toSource)
      (reflectionCallProgram x hx)
      ((formula x hx K hK A (fun p => -B p)
        (admissible_reflection x hx A B hAB) δ complemented χ).toSource) := by
  simpa only [Prog.onReg_refl] using
    embeddedReflectionFormulaCall x hx (Function.Embedding.refl (WL x))
      A B hAB (Syntax.vacuumParameter K hK)
      δ complemented χ

#print axioms embeddedReflectionFormulaCall
#print axioms reflectionFormulaCall

end Qhl.HubbardQSPPolynomialData
