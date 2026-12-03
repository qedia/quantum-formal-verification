import Qhl.Examples.HubbardWalkData
import Qhl.Examples.HubbardLCUCoherentSource
import Qhl.Examples.HubbardLCUReflectionSource

/-! The literal LCU/reflection loop, proved by total source rules. -/
namespace Qhl.HubbardWalk

open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Finset
open Qhl.HubbardQSPPolynomialData (reflectionCallProgram reflectionFormulaCall admissible_reflection)
open scoped ComplexOrder NNReal

variable (x : ℕ) (hx : 0 < x) (d : ℕ)

abbrev LoopStore := STc × ℕ

def counter : CounterLens LoopStore :=
  ⟨Prod.snd, fun σ k => (σ.1, k), fun _ _ => rfl⟩

noncomputable def firstAt (k : ℕ) (p : Parameters ℕ) : System x →ₗ[ℂ] System x :=
  firstCoefficient x hx p.1 (d-k)
noncomputable def secondAt (k : ℕ) (p : Parameters ℕ) : System x →ₗ[ℂ] System x :=
  secondCoefficient x hx p.1 (d-k)

theorem admissible_at (k : ℕ) : Admissible x hx (firstAt x hx d k) (secondAt x hx d k) :=
  fun p => le_of_eq (coefficient_gram x hx p.1 (d-k))

noncomputable def currentFirst (p : Parameters ℕ) : System x →ₗ[ℂ] System x :=
  firstAt x hx d p.2 p
noncomputable def currentSecond (p : Parameters ℕ) : System x →ₗ[ℂ] System x :=
  secondAt x hx d p.2 p

theorem admissible_current : Admissible x hx (currentFirst x hx d) (currentSecond x hx d) :=
  fun p => admissible_at x hx d p.2 p

noncomputable def body : Prog LoopStore (QubitCells (WL x)) :=
  ((lcuProg x hx).mapStore StoreLens.fst).seq (reflectionCallProgram x hx)

noncomputable def loop : Prog LoopStore (QubitCells (WL x)) :=
  countedProg counter (fun _ => d) (body x hx)

theorem body_preserves_rank :
    (body x hx).PreservesParameters (fun σ => (↑(d-counter.get σ) : Int)) := by
  exact ⟨(Prog.mapStore_fst_preserves_ghost (lcuProg x hx)).comp
    (fun k : ℕ => (↑(d-k) : Int)), True.intro⟩

variable (K : System x →ₗ[ℂ] System x) (hK : IsEffect K) (complemented : Bool)

/-- The closed Chebyshev invariant, with the system predicate and vacuum
kept as syntax operands. Its index is a classical expression, not an execution prefix. -/
noncomputable abbrev invariantFormula (k : LoopStore → ℕ)
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    Syntax.AssertionFormula LoopStore (QubitCells (WL x)) :=
  ⟨χ, fun _ => univ,
    embeddedFormula x (Function.Embedding.refl (WL x)) (Syntax.vacuumParameter K hK)
      (fun s => coherentMap x hx (coef s.1)
        (firstCoefficient x hx (coef s.1) (d-k s))
        (secondCoefficient x hx (coef s.1) (d-k s)))
      (fun s => by rw [coherent_gram, coefficient_gram]) (fun _ => 0) complemented⟩

def counterAtDegree : Syntax.ClassicalFormula LoopStore (QubitCells (WL x)) :=
  .relation "counter = degree" (fun k : ULift ℕ => k.down = d)
    (.parameter "counter" (fun s => ⟨counter.get s⟩))

theorem invariantFormula_defined (k : LoopStore → ℕ) (s : LoopStore) :
    (invariantFormula x hx d K hK complemented k .truth).quantum.Defined s := by
  simp only [invariantFormula, embeddedFormula_defined]
  exact Syntax.vacuumParameter_defined K hK s

/-- Semantic endpoints interpret the canonical invariant; no second cut is defined. -/
noncomputable def invariant (k : ℕ) : Assn LoopStore (QubitCells (WL x)) :=
  ⟨(invariantFormula x hx d K hK complemented (fun _ => k) .truth).quantum.eval,
    fun s => Syntax.QuantumPredicate.isEffect_eval _ s
      (invariantFormula_defined x hx d K hK complemented (fun _ => k) s)⟩

theorem invariant_op (k : ℕ) (s : LoopStore) :
    (invariant x hx d K hK complemented k).op s =
      coherentEffect K (coherentMap x hx (coef s.1)
        (firstCoefficient x hx (coef s.1) (d-k))
        (secondCoefficient x hx (coef s.1) (d-k))) 0 complemented := by
  dsimp only [invariant, invariantFormula]
  rw [embeddedFormula_eval, Syntax.vacuumParameter_eval,
    QuantumInstantiation.squareLift_refl]
  exact coherentEffect_square (vacuumMap x) _ (vacuum_isometry x) K _ complemented

theorem invariantFormula_eval (k : LoopStore → ℕ) (s : LoopStore) :
    (invariantFormula x hx d K hK complemented k .truth).quantum.eval s =
      (invariant x hx d K hK complemented (k s)).op s := by
  simp only [invariant, invariantFormula, embeddedFormula_eval]

theorem invariantFormula_source (k : LoopStore → ℕ)
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    (invariantFormula x hx d K hK complemented k χ).toSource =
      CQAssertion.ofAssn (Assn.ofFam k (invariant x hx d K hK complemented)) χ.eval :=
  Syntax.QuantumPredicate.toSource_eq_of_eval _
    (invariantFormula_defined x hx d K hK complemented k)
    (Assn.ofFam k (invariant x hx d K hK complemented))
    (invariantFormula_eval x hx d K hK complemented k) χ.eval

variable (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x)))
variable (hχouter : ∀ σ j, χ.eval (outerCounter.set σ j) ↔ χ.eval σ)
variable (hχinner : ∀ σ j, χ.eval (innerCounter.set σ j) ↔ χ.eval σ)
include hχouter hχinner

set_option maxHeartbeats 800000 in
-- Elaborating the existing rectangular coherent-call interfaces unfolds their embeddings.
/-- Only the local Chebyshev identities discharge the two-call body's cut. -/
theorem bodyFormulaDeriv : TotDerivable
    ((invariantFormula x hx d K hK complemented counter.get (.and χ (Syntax.ClassicalFormula.counterBelow counter (fun _ => d)))).toSource)
    (body x hx)
    ((invariantFormula x hx d K hK complemented (fun σ => counter.get σ+1)
      (.and χ (Syntax.ClassicalFormula.counterBelow counter (fun _ => d)))).toSource) := by
  let A := currentFirst x hx d
  let B := currentSecond x hx d
  let hAB := admissible_current x hx d
  let A' := fun p : Parameters ℕ =>
    LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p)
  let B' := fun p : Parameters ℕ =>
    LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p)
  let hAB' := admissible_updated x hx A B hAB
  let γ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x)) := .and χ (Syntax.ClassicalFormula.counterBelow counter (fun _ => d))
  have hγo : ∀ σ j, γ.eval (outerCounter.set σ j) ↔ γ.eval σ :=
    fun σ j => and_congr (hχouter σ j) Iff.rfl
  have hγi : ∀ σ j, γ.eval (innerCounter.set σ j) ↔ γ.eval σ :=
    fun σ j => and_congr (hχinner σ j) Iff.rfl
  refine .conseqDomain ?_
    (.seq (HubbardLCUCoherent.formulaDeriv x hx K hK A B hAB
      (fun _ => 0) complemented γ hγo hγi)
      (reflectionFormulaCall x hx K hK A' B' hAB' (fun _ => 0) complemented γ)) ?_
  · exact Syntax.QuantumPredicate.domainEntails_of_eval _ _ _ _
      (fun s h => ⟨h.1, h.2⟩) (fun _ _ => le_rfl)
  · apply Syntax.QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1, invariantFormula_defined x hx d K hK complemented _ s⟩
    · intro σ hσ
      apply le_of_eq
      simp only [quantumFormula, coherentFormula, embeddedFormula_eval]
      change coherentEffect ((Syntax.vacuumParameter K hK).eval σ)
        (QuantumInstantiation.squareLift (Function.Embedding.refl (WL x)) (vacuumMap x)
        (coherentMap x hx (coef σ.1)
        (LCUCoherent.first (normalizedHamiltonian x hx (coef σ.1))
          (firstCoefficient x hx (coef σ.1) (d-σ.2))
          (secondCoefficient x hx (coef σ.1) (d-σ.2)))
        (-LCUCoherent.second (normalizedHamiltonian x hx (coef σ.1))
          (firstCoefficient x hx (coef σ.1) (d-σ.2))
          (secondCoefficient x hx (coef σ.1) (d-σ.2))))) 0 complemented = _
      have hk : σ.2 < d := hσ.1.2
      have hr : d-σ.2 = (d-(σ.2+1))+1 := by omega
      rw [hr]
      have hs := coefficient_step x hx (coef σ.1) (d-(σ.2+1))
      rw [← hs.1, ← hs.2]
      rfl

/-- The total-loop rule supplies iteration, the fresh bound and termination. -/
theorem loopFormulaDeriv (hχcounter : ∀ σ j, χ.eval (counter.set σ j) ↔ χ.eval σ) :
    TotDerivable
      ((invariantFormula x hx d K hK complemented (fun _ => 0) χ).toSource)
      (loop x hx d)
      ((invariantFormula x hx d K hK complemented (fun _ => d)
        (.and χ (counterAtDegree x d))).toSource) := by
  exact Syntax.QuantumPredicate.countedClosed
    (hF := invariantFormula_defined x hx d K hK complemented)
    counter d χ (fun k => (invariantFormula x hx d K hK complemented k .truth).quantum)
    (fun k s v => by simp only [Syntax.QuantumPredicate.eval_coherent,
      Syntax.vacuumParameter_eval] <;> rfl)
    (body x hx) hχcounter
    (bodyFormulaDeriv x hx d K hK complemented χ hχouter hχinner)
    (body_preserves_rank x hx d)

#print axioms bodyFormulaDeriv
#print axioms loopFormulaDeriv

end Qhl.HubbardWalk
