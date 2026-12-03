import Qhl.Examples.HubbardWalkLoop
import Qhl.Examples.BKTransformPartialTriple
import Qhl.HSpace.CoherentCompression
import Qhl.Logic.ExactExpectation
import Qhl.Logic.Syntax.Initialization

/-! Reset/BK composition and the exact Chebyshev specification. -/
namespace Qhl.HubbardWalk

open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Finset
open scoped ComplexOrder NNReal

variable (x : ℕ) (hx : 0 < x) (d : ℕ)

noncomputable def bkPrefix : Prog LoopStore (QubitCells (WL x)) :=
  BKTransformWp.prog x Function.Embedding.inl outerCounter innerCounter

noncomputable def program : Prog LoopStore (QubitCells (WL x)) :=
  (Prog.init fun _ => ancCells (SysL x) (AncL x)).seq
    ((bkPrefix x).seq (loop x hx d))

variable (K : System x →ₗ[ℂ] System x) (hK : IsEffect K) (complemented : Bool)

/-- Initialization and the closed BK transform of the complete walk invariant. -/
noncomputable abbrev entryFormula
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    Syntax.AssertionFormula LoopStore (QubitCells (WL x)) :=
  ⟨χ, fun _ => univ,
    Syntax.QuantumPredicate.initializationSetPre (ancCells (SysL x) (AncL x))
      (BKTransformIntervals.partialPreFormula x
        (invariantFormula x hx d K hK complemented (fun _ => 0) χ)).quantum⟩

noncomputable abbrev postFormula
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :=
  invariantFormula x hx d K hK complemented (fun _ => d) χ

/-- Semantic views of the canonical input and output formulas. -/
noncomputable def entry : Assn LoopStore (QubitCells (WL x)) :=
  (entryFormula x hx d K hK complemented .truth).toSource.quantum

noncomputable def post : Assn LoopStore (QubitCells (WL x)) :=
  invariant x hx d K hK complemented d

private theorem invariantAmbient_eval (k : LoopStore → ℕ)
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) (s : LoopStore) :
    (invariantFormula x hx d K hK complemented k χ).ambient.quantum.eval s =
      (invariant x hx d K hK complemented (k s)).op s := by
  simpa only [Syntax.QuantumPredicate.eval_extend, Syntax.QuantumPredicate.liftF_self] using
    invariantFormula_eval x hx d K hK complemented k s

private theorem entryFormula_interpretation
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    (entryFormula x hx d K hK complemented χ).toSource =
      CQAssertion.ofAssn
        ((BKTransformIntervals.pre x (invariant x hx d K hK complemented 0)).initPre
          (fun _ => ancCells (SysL x) (AncL x))) χ.eval := by
  change (Syntax.QuantumPredicate.initializationSetPre _
    (BKTransformIntervals.preFormula x
      (invariantFormula x hx d K hK complemented (fun _ => 0) χ).ambient.quantum)).toSource χ.eval =
          _
  rw [Syntax.QuantumPredicate.toSource_initializationSetPre,
    BKTransformIntervals.preFormula_source x _
      (invariant x hx d K hK complemented 0)
      (fun s _ => invariantAmbient_eval x hx d K hK complemented (fun _ => 0) χ s)
      (invariantFormula_defined x hx d K hK complemented (fun _ => 0))]
  rfl

/-- Operator characterization, not a second assertion-authoring interface. -/
theorem entry_eq : entry x hx d K hK complemented =
    (BKTransformIntervals.pre x (invariant x hx d K hK complemented 0)).initPre
      (fun _ => ancCells (SysL x) (AncL x)) :=
  congrArg CQAssertion.quantum
    (entryFormula_interpretation x hx d K hK complemented .truth)

theorem entryFormula_source
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    (entryFormula x hx d K hK complemented χ).toSource =
      CQAssertion.ofAssn (entry x hx d K hK complemented) χ.eval := by
  rw [entry_eq]
  exact entryFormula_interpretation x hx d K hK complemented χ

theorem postFormula_source
    (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x))) :
    (postFormula x hx d K hK complemented χ).toSource =
      CQAssertion.ofAssn (post x hx d K hK complemented) χ.eval :=
  invariantFormula_source x hx d K hK complemented (fun _ => d) χ

/-- Reset, one complete assertion at the BK call, and the closed Chebyshev loop. -/
theorem formulaDeriv (χ : Syntax.ClassicalFormula LoopStore (QubitCells (WL x)))
    (hχouter : ∀ σ j, χ.eval (outerCounter.set σ j) ↔ χ.eval σ)
    (hχinner : ∀ σ j, χ.eval (innerCounter.set σ j) ↔ χ.eval σ)
    (hχcounter : ∀ σ j, χ.eval (counter.set σ j) ↔ χ.eval σ) :
    TotDerivable (entryFormula x hx d K hK complemented χ).toSource
      (program x hx d) (postFormula x hx d K hK complemented χ).toSource := by
  refine .seq (Syntax.QuantumPredicate.initializationSetDeriv _ _ χ.eval) ?_
  let input := invariantFormula x hx d K hK complemented (fun _ => 0) χ
  have hi : ∀ s, input.ambient.quantum.Defined s :=
    invariantFormula_defined x hx d K hK complemented _
  refine .seq (BKTransformIntervals.partialFormulaDeriv x input
    outerCounter innerCounter (fun _ _ => rfl) hχouter hχinner
    (fun s v _ => by
      dsimp only [input, Syntax.AssertionFormula.ambient]
      simp only [Syntax.QuantumPredicate.eval_extend, Syntax.QuantumPredicate.liftF_self,
        embeddedFormula_eval, Syntax.vacuumParameter_eval]
      rfl)
    (fun s v _ => by
      dsimp only [input, Syntax.AssertionFormula.ambient]
      simp only [Syntax.QuantumPredicate.eval_extend, Syntax.QuantumPredicate.liftF_self,
        embeddedFormula_eval, Syntax.vacuumParameter_eval]
      rfl)) ?_
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (loopFormulaDeriv x hx d K hK complemented χ hχouter hχinner hχcounter) ?_
  exact Syntax.QuantumPredicate.domainEntails_of_eval _ _ _ _
    (fun s h => ⟨h.1.1, h.2⟩) (fun _ _ => le_rfl)

/-- Semantic compatibility follows from the complete-assertion derivation. -/
theorem deriv (χ : LoopStore → Prop)
    (hχouter : ∀ σ j, χ (outerCounter.set σ j) ↔ χ σ)
    (hχinner : ∀ σ j, χ (innerCounter.set σ j) ↔ χ σ)
    (hχcounter : ∀ σ j, χ (counter.set σ j) ↔ χ σ) :
    TotDerivable (CQAssertion.ofAssn (entry x hx d K hK complemented) χ)
      (program x hx d) (CQAssertion.ofAssn (post x hx d K hK complemented) χ) := by
  let condition : Syntax.ClassicalFormula LoopStore (QubitCells (WL x)) :=
    .relation "preserved condition" χ (.parameter "state" id)
  have h := formulaDeriv x hx d K hK complemented condition hχouter hχinner hχcounter
  rw [entryFormula_source, postFormula_source] at h
  exact h

theorem post_op (σ : LoopStore) :
    (post x hx d K hK complemented).op σ =
      if complemented then 1 - vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x)
      else vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x) := by
  change (invariant x hx d K hK complemented d).op σ = _
  rw [invariant_op]
  change coherentEffect K (coherentMap x hx (coef σ.1)
    (firstCoefficient x hx (coef σ.1) (d-d))
    (secondCoefficient x hx (coef σ.1) (d-d))) 0 complemented = _
  simp only [Nat.sub_self, final_map, coherentEffect, add_zero, inv_one,
    Complex.ofReal_one, one_smul, zero_div, Complex.ofReal_zero, zero_smul]

/-- The mathematical target is T_d(h) after the independent BK basis change. -/
noncomputable def task (σ : LoopStore) : System x →ₗ[ℂ] System x :=
  firstCoefficient x hx (coef σ.1) d ∘ₗ
    (BKTransform.bkUnitary x : System x →ₗ[ℂ] System x)

theorem entry_op (σ : LoopStore) :
    (entry x hx d K hK complemented).op σ =
      sysLift (L₂ := AncL x)
        (if complemented then 1 - LinearMap.adjoint (task x hx d σ) ∘ₗ K ∘ₗ task x hx d σ
         else LinearMap.adjoint (task x hx d σ) ∘ₗ K ∘ₗ task x hx d σ) := by
  rw [entry_eq, initPre_ancCells_op]
  congr 1
  simp only [BKTransformIntervals.pre, invariant_op]
  let E := vacuumMap x
  let U : World x →ₗ[ℂ] World x := (BKTransformIntervals.beta (R := AncL x) x).val
  let T := coherentMap x hx (coef σ.1)
    (firstCoefficient x hx (coef σ.1) d) (secondCoefficient x hx (coef σ.1) d)
  have hUE : U ∘ₗ E = E ∘ₗ (BKTransform.bkUnitary x : System x →ₗ[ℂ] System x) := by
    apply LinearMap.ext
    intro v
    exact sysLift_apply_emb (L₁ := SysL x) (L₂ := AncL x)
      (BKTransform.bkUnitary x).val (anc0 x) v
  have hUT : LinearMap.adjoint (U ∘ₗ E) ∘ₗ T =
      LinearMap.adjoint (task x hx d σ) := by
    rw [hUE, LinearMap.adjoint_comp, LinearMap.comp_assoc, map_compression]
    simp only [task, LinearMap.adjoint_comp, first_adjoint]
  change LinearMap.adjoint E ∘ₗ
    (LinearMap.adjoint U ∘ₗ coherentEffect K T 0 complemented ∘ₗ U) ∘ₗ E = _
  calc
    _ = LinearMap.adjoint (U ∘ₗ E) ∘ₗ coherentEffect K T 0 complemented ∘ₗ (U ∘ₗ E) := by
      simp only [LinearMap.adjoint_comp, LinearMap.comp_assoc]
    _ = _ := by
      rw [compression_coherentEffect (U ∘ₗ E) T
        (isometry_unitary_comp U (BKTransformIntervals.beta (R := AncL x) x).isUnitary E
          (vacuum_isometry x)), hUT]
      simp only [coherentEffect, add_zero, inv_one, Complex.ofReal_one, one_smul,
        zero_div, Complex.ofReal_zero, zero_smul, LinearMap.adjoint_adjoint]

theorem entry_compl : entry x hx d K hK true = (entry x hx d K hK false).compl := by
  apply Assn.ext
  funext σ
  rw [Assn.compl_op, entry_op, entry_op]
  simp only [Bool.false_eq_true, ↓reduceIte, sysLift, LinearMap.comp_sub,
    LinearMap.sub_comp, Finset.sum_sub_distrib]
  congr 1
  exact sysLift_one (L₁ := SysL x) (L₂ := AncL x)

theorem post_compl : post x hx d K hK true = (post x hx d K hK false).compl := by
  apply Assn.ext
  funext σ
  rw [Assn.compl_op, post_op, post_op]
  rfl

theorem valid : validTot (entry x hx d K hK complemented) (program x hx d)
    (post x hx d K hK complemented) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using
    (deriv x hx d K hK complemented (fun _ => True)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).sound

/-- Exact successful expectations for arbitrary effects and mixed inputs. -/
theorem expectation (s : CQState LoopStore (QubitCells (WL x))) :
    PostH (Config.init (program x hx d) s) (post x hx d K hK false).op =
      expectE (entry x hx d K hK false).op s := by
  have hc := valid x hx d K hK true
  rw [entry_compl, post_compl] at hc
  exact PostH_eq_of_complement (valid x hx d K hK false) hc s

/-- The user-facing input assertion, stated directly in the target's vocabulary. -/
noncomputable def target : Assn LoopStore (QubitCells (WL x)) where
  op σ := sysLift (L₂ := AncL x)
    (if complemented then 1 - LinearMap.adjoint (task x hx d σ) ∘ₗ K ∘ₗ task x hx d σ
     else LinearMap.adjoint (task x hx d σ) ∘ₗ K ∘ₗ task x hx d σ)
  isEffect σ := by
    rw [← entry_op x hx d K hK complemented σ]
    exact (entry x hx d K hK complemented).isEffect σ

noncomputable def successful : Assn LoopStore (QubitCells (WL x)) where
  op _ := if complemented then 1 - vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x)
    else vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x)
  isEffect σ := by
    rw [← post_op x hx d K hK complemented σ]
    exact (post x hx d K hK complemented).isEffect σ

theorem target_eq : target x hx d K hK complemented = entry x hx d K hK complemented := by
  apply Assn.ext
  funext σ
  exact (entry_op x hx d K hK complemented σ).symm

theorem successful_eq : successful x hx d K hK complemented = post x hx d K hK complemented := by
  apply Assn.ext
  funext σ
  exact (post_op x hx d K hK complemented σ).symm

/-- The closed exact Chebyshev Hoare triple, including its full-complement form. -/
theorem specification (χ : LoopStore → Prop)
    (hχouter : ∀ σ j, χ (outerCounter.set σ j) ↔ χ σ)
    (hχinner : ∀ σ j, χ (innerCounter.set σ j) ↔ χ σ)
    (hχcounter : ∀ σ j, χ (counter.set σ j) ↔ χ σ) :
    TotDerivable (CQAssertion.ofAssn (target x hx d K hK complemented) χ)
      (program x hx d) (CQAssertion.ofAssn (successful x hx d K hK complemented) χ) := by
  rw [target_eq, successful_eq]
  exact deriv x hx d K hK complemented χ hχouter hχinner hχcounter

theorem exact_expectation (s : CQState LoopStore (QubitCells (WL x))) :
    PostH (Config.init (program x hx d) s) (successful x hx d K hK false).op =
      expectE (target x hx d K hK false).op s := by
  rw [target_eq, successful_eq]
  exact expectation x hx d K hK s

#print axioms deriv
#print axioms entry_op
#print axioms post_op
#print axioms expectation
#print axioms specification
#print axioms exact_expectation

end Qhl.HubbardWalk
