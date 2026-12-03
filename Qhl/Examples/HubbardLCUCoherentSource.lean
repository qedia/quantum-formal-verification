import Qhl.Examples.HubbardLCUFormulaSource
import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.Source.CountedFamily
import Qhl.Program.StoreLens

/-! The ordinary coherent LCU specification is the identity-embedding instance
of the one source assembly with arbitrary ambient effects. -/
namespace Qhl.HubbardLCUCoherent
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R : Type*}

abbrev outerCounter : CounterLens (Store R) := Embedded.outerCounter
abbrev innerCounter : CounterLens (Store R) := Embedded.innerCounter

variable (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
variable (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
variable (δ : R → ℝ≥0) (complemented : Bool)

local notation "JC" => coherentAssertion x hx K hK A B hAB δ complemented

/-- The ordinary interface retains the system predicate and vacuum factors
as distinct operands inside each coherent cut. -/
noncomputable abbrev quantumFormula :=
  coherentFormula x hx (Function.Embedding.refl (WL x))
    (Syntax.vacuumParameter K hK) A B hAB δ complemented

/-- Complete coherent LCU assertion; the classical field is supplied once. -/
noncomputable abbrev formula (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :
    Syntax.AssertionFormula (Store R) (QubitCells (WL x)) :=
  ⟨φ, fun _ => univ, quantumFormula x hx K hK A B hAB δ complemented⟩

theorem formula_source (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :
    (formula x hx K hK A B hAB δ complemented φ).toSource =
      CQAssertion.ofAssn JC φ.eval := by
  change (quantumFormula x hx K hK A B hAB δ complemented).toSource φ.eval = _
  rw [coherentFormula_source x hx _ _
    (vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x))
    (isEffect_rectangular_conj hK _ (vacuum_isometry x).le)
    (Syntax.vacuumParameter_defined K hK)
    (Syntax.vacuumParameter_eval K hK)]
  simp only [embeddedCoherentAssertion, embeddedEffectAssertion_refl x K hK,
    coherentAssertion]

/-- Primary ordinary LCU proof, using the same formula derivation as the
arbitrary ambient-effect interface. -/
theorem formulaDeriv (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x)))
    (hφouter : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ)
    (hφinner : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable ((formula x hx K hK A B hAB δ complemented φ).toSource)
      ((lcuProg x hx).mapStore StoreLens.fst)
      ((formula x hx K hK
        (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
        (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p))
        (admissible_updated x hx A B hAB) δ complemented φ).toSource) := by
  simpa only [Prog.onReg_refl] using
    Embedded.formulaDeriv x hx (Function.Embedding.refl (WL x))
      A B hAB δ complemented (Syntax.vacuumParameter K hK)
      (Syntax.vacuumParameter_defined K hK)
      (fun s t => (Syntax.vacuumParameter_eval K hK s).trans
        (Syntax.vacuumParameter_eval K hK t).symm) φ hφouter hφinner

end Qhl.HubbardLCUCoherent

#print axioms Qhl.HubbardLCUCoherent.formulaDeriv
