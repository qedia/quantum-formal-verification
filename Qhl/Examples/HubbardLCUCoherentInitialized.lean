import Qhl.Examples.HubbardLCUCoherentSource
import Qhl.Examples.HubbardLCUEmbeddedInitialized
import Qhl.Examples.HubbardLCUCoherentBlock
import Qhl.Logic.InitBlock
import Qhl.Logic.Syntax.Initialization
import Qhl.Logic.Syntax.AssertionReindex
import Qhl.Logic.Source.ReadOnly
import Qhl.Logic.ExactExpectation

/-! The original initialized block-encoding specification, obtained from the
coherent source triple by its mathematical target specialization. -/
namespace Qhl.HubbardLCUCoherent
open Qhl HubbardLCU HubbardLCUArray Finset
open scoped ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R : Type*}

noncomputable abbrev blockEntryFormula (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :=
  formula x hx K hK (fun p => normalizedHamiltonian x hx p.1)
    (fun _ => 1) (block_admissible x hx) δ complemented φ

/-- The reset Kraus family on the independent Hamiltonian cut. Its interpretation
is the closed system Hamiltonian predicate, as proved below. -/
noncomputable abbrev initializedPreFormula (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :=
  (⟨φ, fun _ => univ,
    Syntax.QuantumPredicate.initializationSetPre (ancCells (SysL x) (AncL x))
      (blockEntryFormula x hx K hK δ complemented φ).quantum⟩ :
      Syntax.AssertionFormula (Store R) (QubitCells (WL x)))

noncomputable abbrev initializedPostFormula (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :=
  (⟨φ, fun _ => univ,
    embeddedFormula x (Function.Embedding.refl (WL x)) (Syntax.vacuumParameter K hK)
      (fun _ => vacuumMap x) (fun _ => (vacuum_isometry x).le) δ complemented⟩ :
      Syntax.AssertionFormula (Store R) (QubitCells (WL x)))

noncomputable def blockEntry (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells (WL x)) :=
  (blockEntryFormula x hx K hK δ complemented .truth).toSource.quantum

theorem blockEntry_eq (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) :
    blockEntry x hx K hK δ complemented =
      coherentAssertion x hx K hK (fun p => normalizedHamiltonian x hx p.1)
        (fun _ => 1) (block_admissible x hx) δ complemented :=
  congrArg CQAssertion.quantum (formula_source x hx K hK _ _ _ δ complemented .truth)

theorem blockEntry_init_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) (σ : Store R) :
    ((blockEntry x hx K hK δ complemented).initPre
      (fun _ => ancCells (SysL x) (AncL x))).op σ =
      sysLift (L₂ := AncL x)
        (coherentEffect K (normalizedHamiltonian x hx (coef σ.1))
          (δ σ.2) complemented) := by
  rw [blockEntry_eq, initPre_ancCells_op]
  congr 1
  change LinearMap.adjoint (vacuumMap x) ∘ₗ
    coherentEffect K (coherentMap x hx (coef σ.1)
      (normalizedHamiltonian x hx (coef σ.1)) 1) (δ σ.2) complemented ∘ₗ
    vacuumMap x = _
  rw [compression_coherentEffect _ _ (vacuum_isometry x), coherent_compression]

/-- Semantic views of the canonical reset and output formulas. -/
noncomputable def initializedPre (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells (WL x)) :=
  (initializedPreFormula x hx K hK δ complemented .truth).toSource.quantum

noncomputable def initializedPost (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells (WL x)) :=
  (initializedPostFormula x K hK δ complemented .truth).toSource.quantum

theorem initializedPre_eq (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) :
    initializedPre x hx K hK δ complemented =
      (blockEntry x hx K hK δ complemented).initPre
        (fun _ => ancCells (SysL x) (AncL x)) :=
  congrArg CQAssertion.quantum
    (Syntax.QuantumPredicate.toSource_initializationSetPre _ _ (fun _ => True))

theorem initializedPre_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) (s : Store R) :
    (initializedPre x hx K hK δ complemented).op s =
      sysLift (L₂ := AncL x)
        (coherentEffect K (normalizedHamiltonian x hx (coef s.1)) (δ s.2) complemented) := by
  rw [initializedPre_eq]
  exact blockEntry_init_op x hx K hK δ complemented s

theorem initializedPost_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) (s : Store R) :
    (initializedPost x K hK δ complemented).op s =
      coherentEffect K (vacuumMap x) (δ s.2) complemented := by
  rw [initializedPost, Syntax.AssertionFormula.toSource,
    ← Syntax.QuantumPredicate.eval_eq_toSource_op _ _ _
      ((Syntax.QuantumPredicate.defined_coherent _ _ _ _ _ _).mpr
        (Syntax.vacuumParameter_defined K hK s))]
  rw [Syntax.QuantumPredicate.eval_coherent, Syntax.vacuumParameter_eval,
    QuantumInstantiation.squareLift_refl]
  exact coherentEffect_square (vacuumMap x) _ (vacuum_isometry x) K _ complemented

/-- Ancilla reset followed by the original literal LCU program. -/
noncomputable def initializedProgram : Prog (Store R) (QubitCells (WL x)) :=
  (Prog.init fun _ => ancCells (SysL x) (AncL x)).seq
    ((lcuProg x hx).mapStore StoreLens.fst)

theorem initializedPreFormula_source (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :
    (initializedPreFormula x hx K hK δ complemented φ).toSource =
      CQAssertion.ofAssn (initializedPre x hx K hK δ complemented) φ.eval := by
  apply Syntax.QuantumPredicate.toSource_of_total
  intro s
  simp only [initializedPreFormula, Syntax.QuantumPredicate.initializationSetPre,
    Syntax.QuantumPredicate.defined_initializationPre, blockEntryFormula, formula,
    quantumFormula, coherentFormula, embeddedFormula_defined,
    Syntax.vacuumParameter_defined]

theorem initializedPostFormula_source (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool)
    (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x))) :
    (initializedPostFormula x K hK δ complemented φ).toSource =
      CQAssertion.ofAssn (initializedPost x K hK δ complemented) φ.eval := by
  apply Syntax.QuantumPredicate.toSource_of_total
  intro s
  exact (embeddedFormula_defined x (Function.Embedding.refl (WL x))
    (Syntax.vacuumParameter K hK) (fun _ => vacuumMap x)
    (fun _ => (vacuum_isometry x).le) δ complemented s).mpr
      (Syntax.vacuumParameter_defined K hK s)

theorem initializedFormulaDeriv (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) (φ : Syntax.ClassicalFormula (Store R) (QubitCells (WL x)))
    (hφouter : ∀ σ j, φ.eval (outerCounter.set σ j) ↔ φ.eval σ)
    (hφinner : ∀ σ s, φ.eval (innerCounter.set σ s) ↔ φ.eval σ) :
    TotDerivable
      ((initializedPreFormula x hx K hK δ complemented φ).toSource)
      (initializedProgram x hx)
      ((initializedPostFormula x K hK δ complemented φ).toSource) := by
  simpa only [Embedded.initializedPreFormula, Embedded.blockEntryFormula,
    Embedded.initializedPostFormula, Embedded.initializedProgram,
    initializedPreFormula, blockEntryFormula, initializedPostFormula, initializedProgram,
    formula, quantumFormula, coherentAssertionFormula, Finset.map_refl, Prog.onReg_refl] using
    Embedded.initializedFormulaDeriv x hx (Function.Embedding.refl (WL x)) δ complemented
      (Syntax.vacuumParameter K hK) (Syntax.vacuumParameter_defined K hK)
      (fun s t => (Syntax.vacuumParameter_eval K hK s).trans
        (Syntax.vacuumParameter_eval K hK t).symm) φ hφouter hφinner

theorem initializedDeriv (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : R → ℝ≥0) (complemented : Bool) (φ : Store R → Prop)
    (hφouter : ∀ σ j, φ (outerCounter.set σ j) ↔ φ σ)
    (hφinner : ∀ σ s, φ (innerCounter.set σ s) ↔ φ σ) :
    TotDerivable
      (CQAssertion.ofAssn (initializedPre x hx K hK δ complemented) φ)
      (initializedProgram x hx)
      (CQAssertion.ofAssn (initializedPost x K hK δ complemented) φ)  := by
  let condition : Syntax.ClassicalFormula (Store R) (QubitCells (WL x)) :=
    .relation "preserved condition" φ (.parameter "state" id)
  have h := initializedFormulaDeriv x hx K hK δ complemented condition hφouter hφinner
  rw [initializedPreFormula_source, initializedPostFormula_source] at h
  exact h

/-- The unit extension lets the reusable caller-store proof specialize to the
original store without changing any program command. -/
def unitStoreLens : StoreLens STc (Store Unit) where
  get σ := (σ, ())
  put _ σ := σ.1

noncomputable def originalPre (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : ℝ≥0) (complemented : Bool) : Assn STc (QubitCells (WL x)) where
  op σ := (initializedPre x hx K hK (fun _ : Unit => δ) complemented).op (unitStoreLens.get σ)
  isEffect σ := (initializedPre x hx K hK (fun _ : Unit => δ) complemented).isEffect (unitStoreLens.get σ)

noncomputable def originalPost (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : ℝ≥0) (complemented : Bool) : Assn STc (QubitCells (WL x)) where
  op σ := (initializedPost x K hK (fun _ : Unit => δ) complemented).op (unitStoreLens.get σ)
  isEffect σ := (initializedPost x K hK (fun _ : Unit => δ) complemented).isEffect (unitStoreLens.get σ)

theorem originalDeriv (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : ℝ≥0) (complemented : Bool) (φ : STc → Prop)
    (hφouter : ∀ σ j, φ ((CounterLens.fst3 ST).set σ j) ↔ φ σ)
    (hφinner : ∀ σ s, φ ((CounterLens.snd3 ST).set σ s) ↔ φ σ) :
    TotDerivable (CQAssertion.ofAssn (originalPre x hx K hK δ complemented) φ)
      ((Prog.init fun _ => ancCells (SysL x) (AncL x)).seq (lcuProg x hx))
      (CQAssertion.ofAssn (originalPost x K hK δ complemented) φ) := by
  have h := initializedDeriv x hx K hK (fun _ : Unit => δ) complemented
    (fun σ => φ σ.1) (fun σ j => hφouter σ.1 j) (fun σ s => hφinner σ.1 s)
  have ht := h.mapStore_pull unitStoreLens
    (fun s t => by cases t.2; rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  change TotDerivable
    (CQAssertion.ofAssn (originalPre x hx K hK δ complemented) φ)
    ((initializedProgram x hx (R := Unit)).mapStore unitStoreLens)
    (CQAssertion.ofAssn (originalPost x K hK δ complemented) φ) at ht
  have hcancel := (lcuProg x hx).mapStore_cancel (StoreLens.fst (R := Unit))
    unitStoreLens (fun _ => rfl) (fun _ _ => rfl)
  simpa only [initializedProgram, Prog.mapStore, hcancel] using ht

theorem originalPre_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : ℝ≥0) (complemented : Bool) (σ : STc) :
    (originalPre x hx K hK δ complemented).op σ =
      sysLift (L₂ := AncL x)
        (coherentEffect K (normalizedHamiltonian x hx (coef σ)) δ complemented) :=
  initializedPre_op x hx K hK (fun _ : Unit => δ) complemented (unitStoreLens.get σ)

theorem originalPost_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (δ : ℝ≥0) (complemented : Bool) (σ : STc) :
    (originalPost x K hK δ complemented).op σ =
      coherentEffect K (vacuumMap x) δ complemented :=
  initializedPost_op x K hK (fun _ : Unit => δ) complemented (unitStoreLens.get σ)

theorem originalPre_complement (K : System x →ₗ[ℂ] System x) (hK : IsEffect K) :
    originalPre x hx K hK 0 true = (originalPre x hx K hK 0 false).compl := by
  apply Assn.ext
  funext σ
  simp only [originalPre_op, Assn.compl_op, coherentEffect, Bool.false_eq_true,
    ↓reduceIte, NNReal.coe_zero, add_zero, inv_one, Complex.ofReal_one, one_smul,
    zero_div, Complex.ofReal_zero, zero_smul]
  simp only [sysLift, LinearMap.comp_sub, LinearMap.sub_comp, Finset.sum_sub_distrib]
  congr 1
  exact sysLift_one (L₁ := SysL x) (L₂ := AncL x)

theorem originalPost_complement (K : System x →ₗ[ℂ] System x) (hK : IsEffect K) :
    originalPost x K hK 0 true = (originalPost x K hK 0 false).compl := by
  apply Assn.ext
  funext σ
  simp only [originalPost_op, Assn.compl_op, coherentEffect, Bool.false_eq_true,
    ↓reduceIte, NNReal.coe_zero, add_zero, inv_one, Complex.ofReal_one, one_smul,
    zero_div, Complex.ofReal_zero, zero_smul]

/-- The plain and directly proved complemented triples determine every
successful-block expectation; this is stronger than a one-sided Hoare bound. -/
theorem original_exact_expectation (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (s : CQState STc (QubitCells (WL x))) :
    PostH (Config.init
      ((Prog.init fun _ => ancCells (SysL x) (AncL x)).seq (lcuProg x hx)) s)
      (originalPost x K hK 0 false).op =
      expectE (originalPre x hx K hK 0 false).op s := by
  apply PostH_eq_of_complement
  · simpa only [CQAssertion.toAssn_ofAssn_true] using
      (originalDeriv x hx K hK 0 false (fun _ => True)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).sound
  · have h := (originalDeriv x hx K hK 0 true (fun _ => True)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).sound
    simpa only [CQAssertion.toAssn_ofAssn_true, originalPre_complement,
      originalPost_complement] using h

end Qhl.HubbardLCUCoherent

#print axioms Qhl.HubbardLCUCoherent.initializedDeriv
#print axioms Qhl.HubbardLCUCoherent.originalDeriv
#print axioms Qhl.HubbardLCUCoherent.original_exact_expectation
