import Qhl.Examples.BellStateTriple
import Qhl.Examples.ParallelHadamardTriple
import Qhl.Examples.BoundedRUSTriple
import Qhl.Examples.HubbardWalkTriple
import Qhl.Examples.HubbardLCUCoherentInitialized
import Qhl.Examples.HubbardLCUEmbeddedInitialized
import Qhl.Examples.BKTransformPartialTriple
import Qhl.Examples.BKTransformClosedTriple
import Qhl.Examples.QFTUniform
import Qhl.Examples.QFTComplete
import Qhl.Examples.InverseQFTClassicalTriple
import Qhl.Examples.QPEClassicalTriple
import Qhl.Examples.ClusterStateTriple
import Qhl.Examples.TrotterTFIMClassicalTriple
import Lean

/-! Assertion-syntax audit for all eleven selected paper examples and their calls. -/

open Lean Elab Command in
private partial def declarationDependencies (env : Environment) (todo : List Name)
    (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then declarationDependencies env ns seen else
      let next := match env.find? n with
        | none => []
        | some info =>
          let value := match info with
            | .thmInfo v => v.value.getUsedConstants.toList
            | .defnInfo v => v.value.getUsedConstants.toList
            | .opaqueInfo v => v.value.getUsedConstants.toList
            | _ => []
          info.type.getUsedConstants.toList ++ value
      declarationDependencies env (next ++ ns) (seen.insert n)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in [`Qhl.QPEClassicalSource.phDeriv, `Qhl.QPEClassicalSource.kickDeriv,
      `Qhl.QFTTriple.stageAssn, `Qhl.QFTTriple.midAssn, `Qhl.QFTTriple.revAssn,
      `Qhl.InverseQFTTriple.backAssn, `Qhl.TrotterTFIMClassical.invariant,
      `Qhl.TrotterTFIMClassical.middle, `Qhl.TrotterTFIMClassical.next,
      `Qhl.TotDerivable.countedStateChain_scaled,
      `Qhl.Syntax.AssertionFormula.unitary_affineFormula,
      `Qhl.Syntax.QuantumPredicate.coherentLoop,
      `Qhl.HubbardLCUCoherent.Embedded.coherentDeriv,
      `Qhl.HubbardLCUCoherent.Embedded.coherentValid,
      `Qhl.HubbardQSPPolynomialLoop.Embedded.bodyDerivWith,
      `Qhl.HubbardQSPPolynomialLoop.Embedded.derivWith,
      `Qhl.HubbardQSPPolynomialLoop.derivWith,
      `Qhl.HubbardQSPPolynomialData.embeddedPhaseCall,
      `Qhl.HubbardQSPPolynomialData.phaseCall,
      `Qhl.HubbardQSPPolynomialData.embeddedReflectionCall,
      `Qhl.HubbardQSPPolynomialData.reflectionCall,
      `Qhl.HubbardLCUCoherent.coherentDeriv, `Qhl.HubbardLCUCoherent.coherentValid] do
    if env.contains name then throwError "Obsolete boundary remains: {name}"
  let cases := [
    (``Qhl.HeraldedRUS.heraldedRusSuccessSourceDeriv,
      [``Qhl.Syntax.AssertionFormula.whileLoop,
       ``Qhl.HeraldedRUS.bodyJointFormula, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.BKTransformClosedSource.bkFormulaDeriv,
      [``Qhl.Syntax.stateLoop, ``Qhl.Syntax.stateUnitary, ``Qhl.TotDerivable.cond]),
    (``Qhl.TrotterTFIMSource.exactFormulaDeriv,
      [``Qhl.Syntax.stateLoop, ``Qhl.Syntax.stateUnitary, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.TrotterTFIMClassical.exactFormulaDeriv,
      [``Qhl.Syntax.stateLoop, ``Qhl.Syntax.stateUnitary, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.Syntax.AssertionFormula.whileLoop, [``Qhl.TotDerivable.whileLoop]),
    (``Qhl.BellProgram.bellFormulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.unitary_stateFormula,
       ``Qhl.Syntax.QuantumPredicate.state_unitaryPre,
       ``Qhl.TotDerivable.unitary, ``Qhl.TotDerivable.seq]),
    (``Qhl.ParallelHadamardSource.phFormulaDerivOnWith,
      [``Qhl.Syntax.QuantumPredicate.countedClosed, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.HeraldedRUS.ClassicalInput.formulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.retryBody, ``Qhl.Syntax.AssertionFormula.whileLoop,
       ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.HeraldedRUS.ClassicalInput.formulaDerivQ,
      [``Qhl.Syntax.QuantumPredicate.selectedDeriv, ``Qhl.Syntax.AssertionFormula.whileLoop,
       ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.HubbardLCUCoherent.Embedded.formulaDeriv,
      [``Qhl.Syntax.AssertionFormula.unitary_formula,
       ``Qhl.Syntax.QuantumPredicate.countedClosed,
       ``Qhl.Syntax.QuantumPredicate.countedClosedDomainVar, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.HubbardLCUCoherent.initializedFormulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.initializationSetDeriv,
       ``Qhl.HubbardLCUCoherent.Embedded.formulaDeriv]),
    (``Qhl.HubbardLCUCoherent.Embedded.initializedFormulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.initializationSetDeriv,
       ``Qhl.HubbardLCUCoherent.Embedded.formulaDeriv]),
    (``Qhl.BKTransformIntervals.partialFormulaDeriv,
      [``Qhl.Syntax.AssertionFormula.unitary_formula,
       ``Qhl.Syntax.QuantumPredicate.countedClosedDomainVar, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.HubbardWalk.formulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.initializationSetDeriv,
       ``Qhl.BKTransformIntervals.partialFormulaDeriv,
       ``Qhl.HubbardWalk.loopFormulaDeriv,
       ``Qhl.HubbardLCUCoherent.Embedded.formulaDeriv,
       ``Qhl.HubbardQSPPolynomialData.reflectionFormulaCall]),
    (``Qhl.QFTCoherentSource.qftFormulaDeriv,
      [``Qhl.Syntax.FormalState.productSum, ``Qhl.Syntax.QuantumPredicate.unitary_stateFormula,
       ``Qhl.Syntax.QuantumPredicate.state_unitaryPre, ``Qhl.TotDerivable.unitary,
       ``Qhl.Syntax.QuantumPredicate.countedClosed,
       ``Qhl.Syntax.QuantumPredicate.countedClosedVar,
       ``Qhl.Syntax.QuantumPredicate.state_domainEntails, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.InverseQFTClassicalSource.iqftRevFormulaDeriv,
      [``Qhl.Syntax.ambientProductFormula, ``Qhl.Syntax.productUnitaryPre,
       ``Qhl.TotDerivable.unitary,
       ``Qhl.Syntax.productLoop, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.QPEClassicalSource.iqftCtrlFormulaDeriv,
      [``Qhl.InverseQFTClassicalSource.iqftRevFormulaDeriv,
       ``Qhl.TotDerivable.onRegFrame, ``Qhl.Syntax.productFrame]),
    (``Qhl.QPEClassicalSource.qpeFormulaDeriv,
      [``Qhl.ParallelHadamardSource.phFormulaDerivOnWith,
       ``Qhl.QPEClassicalSource.iqftCtrlFormulaDeriv,
       ``Qhl.InverseQFTClassicalSource.iqftRevFormulaDeriv,
       ``Qhl.TotDerivable.onRegFrame, ``Qhl.Syntax.productFrame, ``Qhl.Syntax.productLoop]),
    (``Qhl.ClusterStateTriple.clusterFormulaDeriv,
      [``Qhl.Syntax.FormalState.productSum, ``Qhl.Syntax.QuantumPredicate.unitary_stateFormula,
       ``Qhl.Syntax.QuantumPredicate.state_unitaryPre, ``Qhl.TotDerivable.unitary,
       ``Qhl.Syntax.QuantumPredicate.countedClosed, ``Qhl.TotDerivable.whileLoop]),
    (``Qhl.TrotterTFIMClassical.approxFormulaDeriv,
      [``Qhl.Syntax.QuantumPredicate.affine, ``Qhl.Syntax.QuantumPredicate.sandwich,
       ``Qhl.Syntax.QuantumPredicate.affine_unitaryPre,
       ``Qhl.Syntax.QuantumPredicate.sandwich_unitaryPre,
       ``Qhl.Syntax.AssertionFormula.counted, ``Qhl.TotDerivable.whileLoop])]
  let forbidden := [``Qhl.ParallelHadamardSource.phDerivOnWith,
    ``Qhl.HeraldedRUS.bodyJointSource_ofAssn,
    `Qhl.HubbardLCUCoherent.Embedded.coherentDeriv,
    ``Qhl.HubbardLCUCoherent.initializedDeriv,
    ``Qhl.HubbardLCUCoherent.Embedded.initializedDeriv,
    ``Qhl.BKTransformIntervals.sourceDeriv,
    ``Qhl.HubbardWalk.deriv,
    ``Qhl.QFTCoherentSource.qftDeriv, ``Qhl.InverseQFTClassicalSource.iqftRevDeriv,
    ``Qhl.QPEClassicalSource.qpeDeriv, ``Qhl.ClusterStateTriple.clusterSourceDeriv,
    ``Qhl.TrotterTFIMClassical.approxSourceDeriv,
    ``Qhl.TrotterTFIMClassical.exactSourceDeriv]
  for (root, required) in cases do
    let deps := declarationDependencies env [root] {}
    for n in required do
      unless deps.contains n do
        throwError "Missing formula/source rule dependency: {root}, {n}"
    for n in forbidden do
      if deps.contains n then
        throwError "Old program derivation on formula path: {root}, {n}"
    let axioms ← collectAxioms root
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms: {root}, {axioms}"
    logInfo m!"PASS formula proof dependencies and axioms: {root}"

  -- The original paper endpoints must actually use the migrated proofs.
  let endpoints := [
    (``Qhl.BoundedRUS.boundedRusSuccessSourceDeriv,
      ``Qhl.HeraldedRUS.heraldedRusSuccessSourceDeriv),
    (``Qhl.BoundedRUS.boundedRusSuccessSourceValid,
      ``Qhl.HeraldedRUS.heraldedRusSuccessSourceDeriv),
    (``Qhl.QFTSource.qftDeriv, ``Qhl.QFTCoherentSource.qftFormulaDeriv),
    (``Qhl.QFTSource.qftUniformDeriv, ``Qhl.QFTCoherentSource.qftFormulaDeriv),
    (``Qhl.BellProgram.bellValid, ``Qhl.BellProgram.bellFormulaDeriv),
    (``Qhl.ParallelHadamardSource.phDeriv, ``Qhl.ParallelHadamardSource.phFormulaDerivOnWith),
    (``Qhl.QFTCompleteSource.qftAllInputDeriv, ``Qhl.QFTCoherentSource.qftFormulaDeriv),
    (``Qhl.InverseQFTClassicalSource.iqftRevDeriv,
      ``Qhl.InverseQFTClassicalSource.iqftRevFormulaDeriv),
    (``Qhl.QPEClassicalSource.qpeDeriv, ``Qhl.QPEClassicalSource.qpeFormulaDeriv),
    (``Qhl.ClusterStateTriple.clusterSourceDeriv, ``Qhl.ClusterStateTriple.clusterFormulaDeriv),
    (``Qhl.BoundedRUS.rusClassicalSourceDeriv,
      ``Qhl.HeraldedRUS.ClassicalInput.formulaDeriv),
    (``Qhl.BoundedRUS.rusClassicalSuccessSourceDeriv,
      ``Qhl.HeraldedRUS.ClassicalInput.formulaDerivQ),
    (``Qhl.TrotterTFIMClassical.approxSourceDeriv, ``Qhl.TrotterTFIMClassical.approxFormulaDeriv),
    (``Qhl.BKTransformIntervals.partialFormulaDeriv, ``Qhl.BKTransformIntervals.formulaDeriv),
    (``Qhl.HubbardLCUCoherent.originalDeriv, ``Qhl.HubbardLCUCoherent.initializedFormulaDeriv),
    (``Qhl.HubbardWalk.specification, ``Qhl.HubbardWalk.formulaDeriv)]
  for (root, formula) in endpoints do
    let deps := declarationDependencies env [root] {}
    unless deps.contains formula do
      throwError "Paper endpoint bypasses formula proof: {root}, {formula}"
    let axioms ← collectAxioms root
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected endpoint axioms: {root}, {axioms}"
    logInfo m!"PASS original endpoint reaches formula proof: {root}"

namespace MigrationDomainControls
open Qhl Qhl.Syntax Finset
open scoped NNReal ComplexOrder

-- A nonzero BK input whose tensor domain depends on an untouched parameter.
-- When the flag is false its two singleton registers coincide.
abbrev BKStore := ℕ × ℕ × Bool
abbrev BKCells := Fin (2 ^ 1) ⊕ Unit

def bkInput : AssertionFormula BKStore (QubitCells BKCells) where
  classical := .truth
  signature := fun s => {(Sum.inl 0 : BKCells)} ∪
    {(Sum.inl (if s.2.2 then (1 : Fin (2 ^ 1)) else 0) : BKCells)}
  quantum := QuantumPredicate.tensor
    (.neg (.zero (D := QubitCells BKCells) (fun _ : BKStore => {(Sum.inl 0 : BKCells)})))
    (.neg (.zero (D := QubitCells BKCells) (fun s : BKStore =>
      {(Sum.inl (if s.2.2 then (1 : Fin (2 ^ 1)) else 0) : BKCells)})))

theorem bkInput_domain (s : BKStore) :
    bkInput.ambient.quantum.Defined s ↔ s.2.2 = true := by
  change (True ∧ True ∧ Disjoint ({Sum.inl 0} : Finset BKCells)
    {Sum.inl (if s.2.2 then (1 : Fin (2 ^ 1)) else 0)}) ↔ s.2.2 = true
  cases h : s.2.2 <;> simp [h]

example : bkInput.ambient.quantum.Defined (0, 0, true) ∧
    ¬ bkInput.ambient.quantum.Defined (0, 0, false) := by
  exact ⟨(bkInput_domain _).mpr rfl, fun h => Bool.false_ne_true ((bkInput_domain _).mp h)⟩

-- Both counter writes preserve the actual partial operand, so the full closed
-- BK theorem is available without requiring total definedness.
theorem partialBKDeriv :
    TotDerivable (BKTransformIntervals.partialPreFormula 1 bkInput).toSource
      (BKTransformWp.prog 1 Function.Embedding.inl
        (CounterLens.fst3 Bool) (CounterLens.snd3 Bool)) bkInput.toSource :=
  BKTransformIntervals.partialFormulaDeriv 1 bkInput
    (CounterLens.fst3 Bool) (CounterLens.snd3 Bool)
    (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (hdl := fun _ _ => Iff.rfl) (hdk := fun _ _ => Iff.rfl)

-- The closed precondition has exactly the same domain, including its false cases.
example (s : BKStore) :
    (BKTransformIntervals.partialPreFormula 1 bkInput).toSource.defined s ↔
      s.2.2 = true := by
  change (BKTransformIntervals.preFormula 1 bkInput.ambient.quantum).Defined s ↔ _
  simpa only [BKTransformIntervals.preFormula, QuantumPredicate.defined_sandwich] using bkInput_domain s

-- Read-after-write alone does not justify preservation of quantum definedness.
def domainChangingCounter : CounterLens BKStore :=
  ⟨fun s => s.1, fun s v => (v, s.2.1, false), fun _ _ => rfl⟩

example : ¬ (∀ s v,
    bkInput.ambient.quantum.Defined (domainChangingCounter.set s v) ↔
      bkInput.ambient.quantum.Defined s) := by
  intro h
  have failed := (h (0, 0, true) 1).mpr ((bkInput_domain _).mpr rfl)
  exact Bool.false_ne_true ((bkInput_domain _).mp failed)

-- A tensor repeats the same cell, so its structural domain is empty.
noncomputable def badChild : QuantumPredicate Unit (QubitCells Bool) (fun _ => univ) :=
  .extend (.state (.tensor (.ket (fun _ => false) (fun _ => false))
    (.ket (fun _ => false) (fun _ => false)))) (fun _ => subset_univ _)

example : ¬ badChild.Defined () := by
  simp [badChild, QuantumPredicate.Defined, FormalState.Defined, FormalState.Exists]

-- Neither a zero coefficient nor a false strict mask erases that domain.
example : ¬ (QuantumPredicate.weighted (fun _ : Unit => fun _ : Fin 1 => 0)
    (by intro s; simp) (fun _ => badChild)).Defined () := by
  intro h
  have hb : badChild.Defined () :=
    (QuantumPredicate.defined_weighted _ _ _ ()).mp h 0
  simpa [badChild, QuantumPredicate.Defined, FormalState.Defined, FormalState.Exists] using hb

example : ¬ (badChild.mask (fun _ => False)).Defined () := by
  simp [QuantumPredicate.defined_mask, badChild, QuantumPredicate.Defined,
    FormalState.Defined, FormalState.Exists]

-- Full ambient complementation stays outside the coherent map. A zero map
-- therefore has complement I, whereas sandwiching a complemented operand gives 0.
example (A : QuantumPredicate Unit (QubitCells Bool) (fun _ => univ)) :
    (A.coherent (fun _ => 0) (by intro s; simp only [LinearMap.comp_zero]; exact isEffect_zero.2) (fun _ => 0) true).eval () = 1 := by
  rw [QuantumPredicate.eval_coherent]
  simp only [coherentEffect, ↓reduceIte, NNReal.coe_zero, add_zero,
    inv_one, Complex.ofReal_one, one_smul, zero_div, Complex.ofReal_zero,
    zero_smul, LinearMap.zero_comp, sub_zero]

example : ¬ (badChild.coherent (fun _ => 0) (by intro s; simp only [LinearMap.comp_zero]; exact isEffect_zero.2)
    (fun _ => 0) true).Defined () := by
  rw [QuantumPredicate.defined_coherent]
  simp [badChild, QuantumPredicate.Defined, FormalState.Defined, FormalState.Exists]

-- Affine slack does not let a zero coefficient erase its input domain.
example : ¬ (badChild.withSlack (fun _ => 0)).Defined () := by
  rw [QuantumPredicate.defined_withSlack]
  simp [badChild, QuantumPredicate.Defined, FormalState.Defined, FormalState.Exists]

-- Even an affine assertion with both coefficients zero retains its child domain.
example : ¬ (badChild.affine (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (by intro s; norm_num)).Defined () := by
  rw [QuantumPredicate.defined_affine]
  simp [badChild, QuantumPredicate.Defined, FormalState.Defined, FormalState.Exists]

end MigrationDomainControls

#print axioms MigrationDomainControls.partialBKDeriv

#check Qhl.BellProgram.bellFormulaDeriv
#check Qhl.ParallelHadamardSource.phFormulaDerivOnWith
#check Qhl.HeraldedRUS.ClassicalInput.formulaDeriv
#check Qhl.HeraldedRUS.ClassicalInput.formulaDerivQ

namespace BoundaryControls
open Qhl Qhl.Syntax Finset

-- A genuinely partial invariant whose classical condition changes under counter writes.
-- A one-step loop must accept its last body at counter zero, then exit at one.
def invariant : AssertionFormula (ℕ × Bool) (QubitCells Bool) :=
  ⟨.relation "at most one" (fun k : ℕ => k ≤ 1) (.parameter "counter" Prod.fst), _,
    .tensor (.neg (.zero (fun _ => {false})))
      (.neg (.zero (fun s => {s.2})))⟩

example : invariant.toSource.defined (0, true) ∧
    ¬ invariant.toSource.defined (0, false) := by
  simp [invariant, AssertionFormula.toSource, QuantumPredicate.toSource,
    QuantumPredicate.Defined]

theorem countedPartial :
    TotDerivable (invariant.subst (fun s => (0, s.2))).toSource
      (countedProg (CounterLens.fst Bool) (fun _ => 1) .skip)
      (invariant.andClassical (.relation "counter = bound"
        (fun p : ULift ℕ × ULift ℕ => p.1.down = p.2.down)
        (.pair (.parameter "counter" (fun s => ⟨s.1⟩))
          (.parameter "bound" (fun _ => ⟨1⟩))))).toSource := by
  apply AssertionFormula.counted (CounterLens.fst Bool) (fun _ => 1) invariant .skip
    (fun _ _ => rfl) ?_ (by trivial)
  refine .conseqDomain (CQAssertion.domainEntails_refl _) (.skip _) ?_
  refine ⟨?_, fun _ _ => le_rfl⟩
  intro s hs
  change (s.1 ≤ 1 ∧ s.1 < 1) ∧ _ at hs
  change (s.1 + 1 ≤ 1 ∧ s.1 < 1) ∧ _
  exact ⟨⟨by omega, hs.1.2⟩, hs.2⟩

example : ¬ (∀ s k, invariant.classical.eval ((CounterLens.fst Bool).set s k) ↔
    invariant.classical.eval s) := by
  intro h
  have bad := (h (0, true) 2).mpr (by change 0 ≤ 1; omega)
  change 2 ≤ 1 at bad
  omega

-- A tensor of predicates requires normalized children. A state predicate for
-- their tensor requires only the aggregate vector to be normalized.
noncomputable def scaledKet (q : Bool) (a : ℂ) :
    FormalState Unit (QubitCells Bool) (fun _ => {q}) :=
  .superposition (fun _ => a) (fun _ => 0)
    (.ket (fun _ => q) (fun _ => false)) (.ket (fun _ => q) (fun _ => false))

theorem norm_scaledKet (q : Bool) (a : ℂ) : ‖(scaledKet q a).eval ()‖ = ‖a‖ := by
  simp [scaledKet, FormalState.eval, norm_smul, deltav]

example : ¬ (QuantumPredicate.tensor (.state (scaledKet false 2))
    (.state (scaledKet true (1/2)))).Defined () := by
  intro h
  have hn := h.1.2
  rw [norm_scaledKet] at hn
  norm_num at hn

example : (QuantumPredicate.state
    (.tensor (scaledKet false 2) (scaledKet true (1/2)))).Defined () := by
  constructor
  · simp [scaledKet, FormalState.Exists]
  · change ‖tenv (QubitCells Bool) ((scaledKet false 2).eval ())
      ((scaledKet true (1/2)).eval ())‖ = 1
    rw [tenv_norm (QubitCells Bool) (S := {false}) (T := {true}) (by simp), norm_scaledKet, norm_scaledKet]
    norm_num

end BoundaryControls
#print axioms BoundaryControls.countedPartial
