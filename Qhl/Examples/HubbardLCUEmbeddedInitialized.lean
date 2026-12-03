import Qhl.Examples.HubbardLCUFormulaSource
import Qhl.Examples.HubbardLCUCoherentBlock
import Qhl.Logic.CoherentResetDisplay
import Qhl.Logic.ExactExpectation
import Qhl.Logic.Syntax.Initialization

/-! Initialized LCU at arbitrary quantum arguments, with joint reference effects.
The precondition is the independent Hamiltonian's closed ancilla-pattern sum. -/
namespace Qhl.HubbardLCUCoherent.Embedded
open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Finset
open scoped ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R L : Type*} [Fintype L] [DecidableEq L]
variable (emb : WL x ↪ L) (K : EndM (QubitCells L) univ) (hK : IsEffect K)
variable (δ : R → ℝ≥0) (complemented : Bool)

noncomputable def blockEntry : Assn (Store R) (QubitCells L) :=
  embeddedCoherentAssertion x hx emb K hK (fun p => normalizedHamiltonian x hx p.1)
    (fun _ => 1) (block_admissible x hx) δ complemented

theorem blockEntry_init_op (σ : Store R) :
    ((blockEntry x hx emb K hK δ complemented).initPre
      (fun _ => (ancCells (SysL x) (AncL x)).map emb)).op σ =
      let W := fun e : AncL x → Bool => QuantumInstantiation.operator (D := QubitCells L) emb
        (ancEmbed (L₁ := SysL x) e ∘ₗ normalizedHamiltonian x hx (coef σ.1) ∘ₗ
          LinearMap.adjoint (vacuumMap x))
      (((1 + (δ σ.2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (if complemented then 1 - ∑ e, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)
         else ∑ e, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)) +
      ((((δ σ.2 : ℝ) / (1 + (δ σ.2 : ℝ))) : ℝ) : ℂ) • 1 := by
  exact Assn.initPre_embeddedCoherent_op emb
    (blockEntry x hx emb K hK δ complemented) σ
    (coherentMap x hx (coef σ.1) (normalizedHamiltonian x hx (coef σ.1)) 1)
    (normalizedHamiltonian x hx (coef σ.1))
    (coherent_compression x hx _ _ _) K (δ σ.2) complemented
    (by dsimp only [blockEntry, embeddedCoherentAssertion, embeddedEffectAssertion,
      vacuumMap, HubbardLCU.anc0, parameters]; rfl)

/-- Closed identity amplification of the normalized Hamiltonian predicate.
The ambient K may couple the system with every untouched reference cell. -/
noncomputable def initializedPre : Assn (Store R) (QubitCells L) where
  op σ :=
    let W := fun e : AncL x → Bool => QuantumInstantiation.operator (D := QubitCells L) emb
      (ancEmbed (L₁ := SysL x) e ∘ₗ normalizedHamiltonian x hx (coef σ.1) ∘ₗ
        LinearMap.adjoint (vacuumMap x))
    (((1 + (δ σ.2 : ℝ))⁻¹ : ℝ) : ℂ) •
      (if complemented then 1 - ∑ e, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)
       else ∑ e, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)) +
    ((((δ σ.2 : ℝ) / (1 + (δ σ.2 : ℝ))) : ℝ) : ℂ) • 1
  isEffect σ := by
    rw [← blockEntry_init_op x hx emb K hK δ complemented σ]
    exact ((blockEntry x hx emb K hK δ complemented).initPre
      (fun _ => (ancCells (SysL x) (AncL x)).map emb)).isEffect σ

noncomputable def initializedPost : Assn (Store R) (QubitCells L) :=
  embeddedEffectAssertion x emb K hK (fun _ => vacuumMap x)
    (fun _ => (vacuum_isometry x).le) δ complemented

noncomputable def initializedProgram : Prog (Store R) (QubitCells L) :=
  (Prog.init fun _ => (ancCells (SysL x) (AncL x)).map emb).seq
    (((lcuProg x hx).mapStore StoreLens.fst).onReg emb)

section Formulas
variable (input : Syntax.QuantumPredicate (Store R) (QubitCells L) (fun _ => univ))
variable (hi : ∀ s, input.Defined s) (ei : ∀ s, input.eval s = K)

noncomputable abbrev blockEntryFormula (φ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :=
  coherentAssertionFormula x hx emb input (fun p => normalizedHamiltonian x hx p.1)
    (fun _ => 1) (block_admissible x hx) δ complemented φ

noncomputable abbrev initializedPreFormula (φ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :
    Syntax.AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ,
    Syntax.QuantumPredicate.initializationSetPre ((ancCells (SysL x) (AncL x)).map emb)
      (blockEntryFormula x hx emb δ complemented input φ).quantum⟩

noncomputable abbrev initializedPostFormula (φ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :
    Syntax.AssertionFormula (Store R) (QubitCells L) :=
  ⟨φ, fun _ => univ, embeddedFormula x emb input (fun _ => vacuumMap x)
    (fun _ => (vacuum_isometry x).le) δ complemented⟩

include hK hi ei

theorem initializedPreFormula_source (φ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :
    (initializedPreFormula x hx emb δ complemented input φ).toSource =
      CQAssertion.ofAssn (initializedPre x hx emb K hK δ complemented) φ.eval := by
  change (Syntax.QuantumPredicate.initializationSetPre _
    (coherentFormula x hx emb input (fun p => normalizedHamiltonian x hx p.1)
      (fun _ => 1) (block_admissible x hx) δ complemented)).toSource φ.eval = _
  rw [Syntax.QuantumPredicate.toSource_initializationSetPre,
    coherentFormula_source x hx emb input K hK hi ei]
  change CQAssertion.ofAssn ((blockEntry x hx emb K hK δ complemented).initPre
    (fun _ => (ancCells (SysL x) (AncL x)).map emb)) φ.eval = _
  congr 1
  apply Assn.ext
  funext s
  exact blockEntry_init_op x hx emb K hK δ complemented s

theorem initializedPostFormula_source (φ : Syntax.ClassicalFormula (Store R) (QubitCells L)) :
    (initializedPostFormula x emb δ complemented input φ).toSource =
      CQAssertion.ofAssn (initializedPost x emb K hK δ complemented) φ.eval := by
  change (embeddedFormula x emb input (fun _ => vacuumMap x)
    (fun _ => (vacuum_isometry x).le) δ complemented).toSource φ.eval = _
  apply Syntax.QuantumPredicate.toSource_eq_of_eval
  · intro s
    exact (embeddedFormula_defined _ _ _ _ _ _ _ _).mpr (hi s)
  · intro s
    rw [embeddedFormula_eval, ei]
    rfl

omit hK ei in
theorem initializedFormulaDeriv (hconstant : ∀ s t, input.eval s = input.eval t)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells L))
    (hφouter : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ)
    (hφinner : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable
      ((initializedPreFormula x hx emb δ complemented input φ).toSource)
      (initializedProgram x hx emb)
      ((initializedPostFormula x emb δ complemented input φ).toSource) := by
  refine .seq (Syntax.QuantumPredicate.initializationSetDeriv _ _ φ.eval) ?_
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (formulaDeriv x hx emb (fun p => normalizedHamiltonian x hx p.1)
      (fun _ => 1) (block_admissible x hx) δ complemented input hi hconstant φ hφouter hφinner) ?_
  change CQAssertion.DomainEntails
    ((coherentFormula x hx emb input
      (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1)
        (normalizedHamiltonian x hx p.1) 1)
      (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1)
        (normalizedHamiltonian x hx p.1) 1)
      (admissible_updated x hx (fun p => normalizedHamiltonian x hx p.1)
        (fun _ => 1) (block_admissible x hx)) δ complemented).toSource φ.eval)
    (initializedPostFormula x emb δ complemented input φ).toSource
  apply Syntax.QuantumPredicate.domainEntails_of_eval
  · intro s h
    refine ⟨h.1, ?_⟩
    rw [Syntax.QuantumPredicate.defined_coherent]
    exact hi s
  · intro s _
    simp only [embeddedFormula_eval]
    simp only [LCUCoherent.first_target, LCUCoherent.second_target]
    simp only [coherentMap, Module.End.one_eq_id, LinearMap.comp_id,
      LinearMap.comp_zero, add_zero]
    exact le_rfl
end Formulas

theorem initializedDeriv (φ : Store R → Prop)
    (hφouter : ∀ σ j, φ (outerCounter.set σ j) ↔ φ σ)
    (hφinner : ∀ σ s, φ (innerCounter.set σ s) ↔ φ σ) :
    TotDerivable
      (CQAssertion.ofAssn (initializedPre x hx emb K hK δ complemented) φ)
      (initializedProgram x hx emb)
      (CQAssertion.ofAssn (initializedPost x emb K hK δ complemented) φ)  := by
  let input := Syntax.effectParameter (σ := Store R) univ K hK
  have hi : ∀ s, input.Defined s := Syntax.defined_effectParameter _ _ _
  have ei : ∀ s, input.eval s = K := fun _ => rfl
  let condition : Syntax.ClassicalFormula (Store R) (QubitCells L) :=
    .relation "preserved condition" φ (.parameter "state" id)
  have h := initializedFormulaDeriv x hx emb δ complemented input hi (fun _ _ => rfl)
    condition hφouter hφinner
  rw [initializedPreFormula_source x hx emb K hK δ complemented input hi ei,
    initializedPostFormula_source x emb K hK δ complemented input hi ei] at h
  exact h

theorem initializedPre_complement :
    initializedPre x hx emb K hK (fun _ : R => 0) true =
      (initializedPre x hx emb K hK (fun _ : R => 0) false).compl := by
  apply Assn.ext
  funext σ
  simp only [initializedPre, Assn.compl_op, Bool.false_eq_true, ↓reduceIte,
    NNReal.coe_zero, add_zero, inv_one, Complex.ofReal_one, one_smul,
    zero_div, Complex.ofReal_zero, zero_smul]

theorem initializedPost_complement :
    initializedPost x emb K hK (fun _ : R => 0) true =
      (initializedPost x emb K hK (fun _ : R => 0) false).compl := by
  apply Assn.ext
  funext σ
  simp only [initializedPost, embeddedEffectAssertion, Assn.compl_op,
    coherentEffect, Bool.false_eq_true, ↓reduceIte,
    NNReal.coe_zero, add_zero, inv_one, Complex.ofReal_one, one_smul,
    zero_div, Complex.ofReal_zero, zero_smul]

/-- Every joint successful-block expectation follows from the two source triples. -/
theorem initialized_exact_expectation (s : CQState (Store R) (QubitCells L)) :
    PostH (Config.init (initializedProgram x hx emb) s)
      (initializedPost x emb K hK (fun _ : R => 0) false).op =
      expectE (initializedPre x hx emb K hK (fun _ : R => 0) false).op s := by
  apply PostH_eq_of_complement
  · simpa only [CQAssertion.toAssn_ofAssn_true] using
      (initializedDeriv x hx emb K hK (fun _ : R => 0) false (fun _ => True)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).sound
  · have h := (initializedDeriv x hx emb K hK (fun _ : R => 0) true (fun _ => True)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).sound
    simpa only [CQAssertion.toAssn_ofAssn_true, initializedPre_complement,
      initializedPost_complement] using h

end Qhl.HubbardLCUCoherent.Embedded

#print axioms Qhl.HubbardLCUCoherent.Embedded.initializedDeriv
#print axioms Qhl.HubbardLCUCoherent.Embedded.initialized_exact_expectation
