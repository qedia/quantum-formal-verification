import Qhl.Examples.BKTransformIntervals
import Qhl.Logic.Source.ClassicalFrame

/-! The closed BK derivation for a partially defined source predicate.
Its classical condition and quantum domain are retained separately. -/
namespace Qhl.BKTransformIntervals
open Finset

variable {R S : Type*} [Fintype R] [DecidableEq R]

/-- Closed BK precondition on a complete caller assertion. -/
noncomputable def partialPreFormula (x : ℕ)
    (input : Syntax.AssertionFormula S (QubitCells (Fin (2^x) ⊕ R))) :=
  { input.ambient with quantum := preFormula x input.ambient.quantum }

/-- One complete assertion supplies the classical condition, domain, and effect.
Only preservation on its defined domain is required of the quantum operand. -/
theorem partialFormulaDeriv (x : ℕ)
    (input : Syntax.AssertionFormula S (QubitCells (Fin (2^x) ⊕ R)))
    (cl ck : CounterLens S)
    (hlk : ∀ s v, cl.get (ck.set s v) = cl.get s)
    (hφl : ∀ s v, input.classical.eval (cl.set s v) ↔ input.classical.eval s)
    (hφk : ∀ s v, input.classical.eval (ck.set s v) ↔ input.classical.eval s)
    (hAl : ∀ s v, input.ambient.quantum.Defined s →
      input.ambient.quantum.eval (cl.set s v) = input.ambient.quantum.eval s)
    (hAk : ∀ s v, input.ambient.quantum.Defined s →
      input.ambient.quantum.eval (ck.set s v) = input.ambient.quantum.eval s)
    (hdl : ∀ s v, input.ambient.quantum.Defined (cl.set s v) ↔ input.ambient.quantum.Defined s :=
      by intros; constructor <;> intro <;> solve_by_elim)
    (hdk : ∀ s v, input.ambient.quantum.Defined (ck.set s v) ↔ input.ambient.quantum.Defined s :=
      by intros; constructor <;> intro <;> solve_by_elim) :
    TotDerivable (partialPreFormula x input).toSource
      (BKTransformWp.prog x Function.Embedding.inl cl ck) input.toSource := by
  have h := formulaDeriv x input.ambient.quantum cl ck hlk input.classical hφl hφk
    hdl hdk hAl hAk
  change TotDerivable (partialPreFormula x input).toSource _ input.ambient.toSource at h
  simpa only [Syntax.AssertionFormula.toSource_ambient] using h

end Qhl.BKTransformIntervals
#print axioms Qhl.BKTransformIntervals.partialFormulaDeriv
