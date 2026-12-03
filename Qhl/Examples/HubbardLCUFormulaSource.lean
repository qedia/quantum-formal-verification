import Qhl.Examples.HubbardLCUCoherentFormulas
import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.Source.CountedFamily
import Qhl.Program.StoreLens

/-! The four literal LCU loops derived in the QEDIA calculus from
independent weighted-tail predicates and local physical-gate identities. -/
namespace Qhl.HubbardLCUCoherent.Embedded
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Qhl.HubbardLCUCoherent Finset Syntax
open scoped ComplexInnerProductSpace ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R L : Type*} [Fintype L] [DecidableEq L]
variable (emb : WL x ↪ L)

def outerCounter : CounterLens (Store R) := CounterLens.pullbackFst (CounterLens.fst3 ST)
def innerCounter : CounterLens (Store R) := CounterLens.pullbackFst (CounterLens.snd3 ST)

variable (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
variable (δ : R → ℝ≥0) (complemented : Bool)

private theorem preparation_store_step (σ : Store R)
    (hj : σ.1.1 < HubbardLCU.NT x-1) :
    regLift (D := QubitCells (WL x)) (prepReg x (jCell x hx σ.1.1)) (prepGateE x hx σ.1) ∘ₗ
      preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)) (σ.1.1) =
      preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)) (σ.1.1+1) := by
  have hs := preparation_step x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))
    (jCell x hx σ.1.1)
  have hpre := congrArg (preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)))
    (jCell_val x hx hj)
  have hpost := congrArg (fun j => preparationMap x hx (coef σ.1)
    (A (parameters σ)) (B (parameters σ)) (j+1)) (jCell_val x hx hj)
  rw [hpre, hpost] at hs
  exact hs


variable (input : QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
variable (hinput : ∀ s, input.Defined s) (hconstant : ∀ s t, input.eval s = input.eval t)
include input hinput hconstant

local notation "FC" => coherentFormula x hx emb input A B hAB δ complemented
local notation "FP" => preparationFormula x hx emb input A B hAB δ complemented
local notation "FS" => selectionFormula x hx emb input A B hAB δ complemented
local notation "FM" => selectionMiddleFormula x hx emb input A B hAB δ complemented

local notation "AC" => coherentAssertionFormula x hx emb input A B hAB δ complemented
local notation "AP" => preparationAssertionFormula x hx emb input A B hAB δ complemented
local notation "AS" => selectionAssertionFormula x hx emb input A B hAB δ complemented
local notation "AM" => selectionMiddleAssertionFormula x hx emb input A B hAB δ complemented

omit hconstant in
theorem preparationBodyDeriv (φ : ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable ((AP outerCounter.get (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => (HubbardLCU.NT
        x-1))))).toSource)
      (((prepBody x hx).mapStore StoreLens.fst).onReg emb)
      ((AP (fun σ => outerCounter.get σ + 1) (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => (HubbardLCU.NT
          x-1))))).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented
    (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x-1)))
    (fun σ => prepRegE x hx σ.1) (fun _ => (prepReg x _).inj)
    (fun σ => prepGateE x hx σ.1)
  intro σ hσ
  convert preparation_store_step x hx A B σ hσ.2 using 1 <;> rfl

theorem preparationLoopDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφ : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ) :
    TotDerivable ((AP (fun _ => 0) φ).toSource)
      (((countedProg (CounterLens.fst3 ST) (fun _ => HubbardLCU.NT x-1)
        (prepBody x hx)).mapStore StoreLens.fst).onReg emb)
      ((AP (fun _ => HubbardLCU.NT x-1) φ).toSource) := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (QuantumPredicate.countedClosed outerCounter (HubbardLCU.NT x-1) φ FP
      (fun j s v => by simp only [QuantumPredicate.eval_coherent, hconstant _ s] <;> rfl)
      (((prepBody x hx).mapStore StoreLens.fst).onReg emb) hφ
      (preparationBodyDeriv x hx emb A B hAB δ complemented input hinput φ)
      (by trivial)) ?_
  exact ⟨fun _ h => ⟨h.1.1, h.2⟩, fun _ _ => le_rfl⟩

omit hconstant in
theorem firstXDeriv (φ : ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable ((AC φ).toSource)
      (((xProg0 x hx).mapStore StoreLens.fst).onReg emb) ((AP (fun _ => 0) φ).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented φ
    (fun _ => (Reg.single (aC x (a0 x hx))).toFun) (fun _ => (Reg.single _).inj)
    (fun _ => singleGate (QubitCells (WL x)) (aC x (a0 x hx)) X)
  intro σ _
  exact xLift_coherent x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))

theorem prepareDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφ : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ) :
    TotDerivable ((AC φ).toSource)
      (((prepProg x hx).mapStore StoreLens.fst).onReg emb)
      ((AS (fun _ => 0) φ).toSource) := by
  refine .seq (firstXDeriv x hx emb A B hAB δ complemented input hinput φ) ?_
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (preparationLoopDeriv x hx emb A B hAB δ complemented input hinput hconstant φ hφ) ?_
  change ((FP (fun _ => HubbardLCU.NT x-1)).toSource φ.eval).DomainEntails
    ((FS (fun _ => 0)).toSource φ.eval)
  simp only [preparationFormula, selectionFormula, selection_zero]
  exact CQAssertion.domainEntails_refl _

omit hconstant in
theorem selectionLetterDeriv (φ : ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable ((AM outerCounter.get innerCounter.get (.and φ (ClassicalFormula.counterBelow innerCounter (fun _ => 2^x)))).toSource)
      (((ctrlBody x hx).mapStore StoreLens.fst).onReg emb)
      ((AM outerCounter.get (fun σ => innerCounter.get σ + 1) (.and φ (ClassicalFormula.counterBelow innerCounter (fun _ => 2^x)))).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented
    (.and φ (ClassicalFormula.counterBelow innerCounter (fun _ => 2^x)))
    (fun σ => ctrlRegE x hx σ.1) (fun _ => (ctrlReg x _ _).inj)
    (fun σ => ctrlGateE x hx σ.1)
  intro σ hσ
  have hs : σ.1.2.1 < 2^x := hσ.2
  have hstep := selection_letter_step x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))
    (lCell x hx σ.1.1) (sCell x σ.1.2.1).val (sCell x σ.1.2.1).isLt
  have hpre := congrArg (selectionMiddleMap x hx (coef σ.1)
    (A (parameters σ)) (B (parameters σ)) (lCell x hx σ.1.1)) (sCell_val x hs)
  have hpost := congrArg (fun s => selectionMiddleMap x hx (coef σ.1)
    (A (parameters σ)) (B (parameters σ)) (lCell x hx σ.1.1) (s+1)) (sCell_val x hs)
  rw [hpre, hpost] at hstep
  exact hstep

theorem selectionBodyDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφ : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable ((AS outerCounter.get (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => (HubbardLCU.NT
        x))))).toSource)
      (((rungBody x hx).mapStore StoreLens.fst).onReg emb)
      ((AS (fun σ => outerCounter.get σ + 1) (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => (HubbardLCU.NT
          x))))).toSource) := by
  change TotDerivable ((FS outerCounter.get).toSource
        (fun σ => φ.eval σ ∧ outerCounter.get σ < HubbardLCU.NT x))
      (((rungBody x hx).mapStore StoreLens.fst).onReg emb)
      ((FS (fun σ => outerCounter.get σ + 1)).toSource
        (fun σ => φ.eval σ ∧ outerCounter.get σ < HubbardLCU.NT x))
  refine .seq (B := (AM outerCounter.get (fun _ => 0)
    (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x)))).toSource) ?_ ?_
  · apply embeddedFormula_unitary x emb input _ _
      (fun s => by rw [selection_gram]; exact hAB (parameters s)) _ δ complemented
      (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x)))
      (fun σ => sgnRegE x hx σ.1) (fun _ => (Reg.single _).inj)
      (fun σ => sgnGateE x hx σ.1)
    intro σ hσ
    have hs := selection_sign_step x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))
      (lCell x hx σ.1.1)
    have hl : σ.1.1 < HubbardLCU.NT x := hσ.2
    rw [lCell_val x hx hl] at hs
    exact hs
  · refine .conseqDomain (CQAssertion.domainEntails_refl _)
      (QuantumPredicate.countedClosed innerCounter (2^x)
        (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x))) (fun j => FM outerCounter.get j)
        (fun j s v => by simp only [QuantumPredicate.eval_coherent, hconstant _ s] <;> rfl)
        (((ctrlBody x hx).mapStore StoreLens.fst).onReg emb)
        (fun σ s => and_congr (hφ σ s) Iff.rfl)
        (selectionLetterDeriv x hx emb A B hAB δ complemented input hinput
          (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x)))) (by trivial)) ?_
    apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1.1, (embeddedFormula_defined _ _ _ _ _ _ _ s).mpr (hinput s)⟩
    · intro σ hσ
      simp only [embeddedFormula_eval, QuantumPredicate.eval_coherent]
      apply le_of_eq
      rw [selectionMiddle_full, lCell_val x hx (k := outerCounter.get σ) hσ.1.1.2]

theorem selectionLoopDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφouter : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ)
    (hφinner : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable ((AS (fun _ => 0) φ).toSource)
      (((selProg x hx).mapStore StoreLens.fst).onReg emb)
      ((AS (fun _ => HubbardLCU.NT x) φ).toSource) := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (QuantumPredicate.countedClosed outerCounter (HubbardLCU.NT x) φ FS
      (fun j s v => by simp only [QuantumPredicate.eval_coherent, hconstant _ s] <;> rfl)
      (((rungBody x hx).mapStore StoreLens.fst).onReg emb) hφouter
      (selectionBodyDeriv x hx emb A B hAB δ complemented input hinput hconstant φ hφinner)
      ?_) ?_
  · simp [rungBody, ctrlBody, sgnBody, countedProg, Prog.PreservesParameters,
      Prog.mapStore, Prog.onReg, outerCounter, CounterLens.pullbackFst, CounterLens.pullback,
      StoreLens.fst, CounterLens.fst3, CounterLens.snd3]
  · exact ⟨fun _ h => ⟨h.1.1, h.2⟩, fun _ _ => le_rfl⟩

omit input hinput hconstant in
private theorem unpreparation_store_step (σ : Store R)
    (hj : σ.1.1 < HubbardLCU.NT x-1) :
    regLift (D := QubitCells (WL x)) (prepReg x (jCell x hx (HubbardLCU.NT x-2-σ.1.1))) (unprepGateE x hx σ.1) ∘ₗ
      preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)) (HubbardLCU.NT x-1-σ.1.1) =
      preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)) (HubbardLCU.NT x-1-(σ.1.1+1)) := by
  have ht : HubbardLCU.NT x-2-σ.1.1 < HubbardLCU.NT x-1 := by omega
  have hs := preparation_inverse_step x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))
    (jCell x hx (HubbardLCU.NT x-2-σ.1.1))
  have hi : HubbardLCU.NT x-2-σ.1.1+1 = HubbardLCU.NT x-1-σ.1.1 := by omega
  have ho : HubbardLCU.NT x-2-σ.1.1 = HubbardLCU.NT x-1-(σ.1.1+1) := by omega
  have hpre := congrArg (preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)))
    ((congrArg (fun j : ℕ => j+1) (jCell_val x hx ht)).trans hi)
  have hpost := congrArg (preparationMap x hx (coef σ.1) (A (parameters σ)) (B (parameters σ)))
    ((jCell_val x hx ht).trans ho)
  rw [hpre, hpost] at hs
  exact hs

omit hconstant in
theorem unpreparationBodyDeriv (φ : ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable ((AP (fun σ => HubbardLCU.NT x-1-outerCounter.get σ) (.and φ (ClassicalFormula.counterBelow
        outerCounter (fun _ => HubbardLCU.NT x-1)))).toSource)
      (((unprepBody x hx).mapStore StoreLens.fst).onReg emb)
      ((AP (fun σ => HubbardLCU.NT x-1-(outerCounter.get σ+1)) (.and φ (ClassicalFormula.counterBelow
        outerCounter (fun _ => HubbardLCU.NT x-1)))).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented
    (.and φ (ClassicalFormula.counterBelow outerCounter (fun _ => HubbardLCU.NT x-1)))
    (fun σ => unprepRegE x hx σ.1) (fun _ => (prepReg x _).inj)
    (fun σ => unprepGateE x hx σ.1)
  intro σ hσ
  convert unpreparation_store_step x hx A B σ hσ.2 using 1 <;> rfl

theorem unpreparationLoopDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφ : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ) :
    TotDerivable ((AP (fun _ => HubbardLCU.NT x-1) φ).toSource)
      (((countedProg (CounterLens.fst3 ST) (fun _ => HubbardLCU.NT x-1)
        (unprepBody x hx)).mapStore StoreLens.fst).onReg emb)
      ((AP (fun _ => 0) φ).toSource) := by
  have h := QuantumPredicate.countedClosed outerCounter (HubbardLCU.NT x-1) φ
    (fun j => FP (fun s => HubbardLCU.NT x-1-j s))
    (fun j s v => by simp only [QuantumPredicate.eval_coherent, hconstant _ s] <;> rfl)
    (((unprepBody x hx).mapStore StoreLens.fst).onReg emb) hφ
    (unpreparationBodyDeriv x hx emb A B hAB δ complemented input hinput φ)
    (by trivial)
  simp only [Nat.sub_zero, Nat.sub_self] at h
  exact .conseqDomain (CQAssertion.domainEntails_refl _) h
    ⟨fun _ h => ⟨h.1.1, h.2⟩, fun _ _ => le_rfl⟩

omit hconstant in
theorem lastXDeriv (φ : ClassicalFormula (Store R) (QubitCells L)) :
    TotDerivable ((AP (fun _ => 0) φ).toSource)
      (((xProg0 x hx).mapStore StoreLens.fst).onReg emb) ((AC φ).toSource) := by
  apply embeddedFormula_unitary x emb input _ _ _ _ δ complemented φ
    (fun _ => (Reg.single (aC x (a0 x hx))).toFun) (fun _ => (Reg.single _).inj)
    (fun _ => singleGate (QubitCells (WL x)) (aC x (a0 x hx)) X)
  intro σ _
  exact xLift_preparation_zero x hx (coef σ.1) (A (parameters σ)) (B (parameters σ))

theorem unprepareDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφ : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ) :
    TotDerivable ((AP (fun _ => HubbardLCU.NT x-1) φ).toSource)
      (((unprepProg x hx).mapStore StoreLens.fst).onReg emb) ((AC φ).toSource) :=
  .seq (unpreparationLoopDeriv x hx emb A B hAB δ complemented input hinput hconstant φ hφ)
    (lastXDeriv x hx emb A B hAB δ complemented input hinput φ)

/-- The literal coherent LCU program, assembled with formula operands at all
cuts, and with the supplied predicate retained through both counted loops. -/
theorem formulaDeriv (φ : ClassicalFormula (Store R) (QubitCells L))
    (hφouter : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ)
    (hφinner : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable ((coherentAssertionFormula x hx emb input A B hAB δ complemented φ).toSource)
      (((lcuProg x hx).mapStore StoreLens.fst).onReg emb)
      ((coherentAssertionFormula x hx emb input
        (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
        (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p))
        (admissible_updated x hx A B hAB) δ complemented φ).toSource) := by
  change TotDerivable ((FC).toSource φ.eval) _
    ((coherentFormula x hx emb input
      (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
      (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p))
      (admissible_updated x hx A B hAB) δ complemented).toSource φ.eval)
  refine .seq
    (prepareDeriv x hx emb A B hAB δ complemented input hinput hconstant φ hφouter) ?_
  refine .seq ?_ (unprepareDeriv x hx emb
    (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
    (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p))
    (admissible_updated x hx A B hAB) δ complemented input hinput hconstant φ hφouter)
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (selectionLoopDeriv x hx emb A B hAB δ complemented input hinput hconstant
      φ hφouter hφinner) ?_
  change ((FS (fun _ => HubbardLCU.NT x)).toSource φ.eval).DomainEntails
    ((preparationFormula x hx emb input
      (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
      (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p))
      (admissible_updated x hx A B hAB) δ complemented
      (fun _ => HubbardLCU.NT x-1)).toSource φ.eval)
  simp only [selectionFormula, preparationFormula, selection_full]
  exact CQAssertion.domainEntails_refl _

end Qhl.HubbardLCUCoherent.Embedded

#print axioms Qhl.HubbardLCUCoherent.Embedded.formulaDeriv
