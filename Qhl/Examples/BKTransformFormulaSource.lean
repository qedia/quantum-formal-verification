import Qhl.Examples.BKTransformIntervalData
import Qhl.Logic.Syntax.Counted
import Qhl.Logic.Syntax.OperatorSymbols
import Qhl.Logic.Syntax.SubsetProduct

/-! The original nested BK program with its closed parity invariants. The
caller predicate remains an operand, including its partial definedness domain. -/
namespace Qhl.BKTransformIntervals
open Finset BravyiKitaev BKTransform Syntax
open scoped ComplexOrder
variable {R S : Type*} [Fintype R] [DecidableEq R] (x : ℕ)
variable (input : QuantumPredicate S (QubitCells (Fin (2^x) ⊕ R)) (fun _ => univ))

noncomputable abbrev preFormula :=
  input.sandwich (fun _ => LinearMap.adjoint (beta (R := R) x).val)
    (fun _ => by rw [LinearMap.adjoint_adjoint]; exact (beta (R := R) x).isUnitary.1.le)

noncomputable abbrev outerFormula (ell : S → ℕ) :=
  (preFormula x input).sandwich (fun s => (outerUnitary (R := R) x (ell s)).val)
    (fun s => (outerUnitary (R := R) x (ell s)).isUnitary.2.le)

noncomputable abbrev middleFormula (ell k : S → ℕ) :=
  (preFormula x input).sandwich (fun s => (mid (R := R) x (ell s) (k s)).val)
    (fun s => (mid (R := R) x (ell s) (k s)).isUnitary.2.le)

theorem preFormula_eval (s : S) :
    (preFormula x input).eval s =
      LinearMap.adjoint (beta (R := R) x).val ∘ₗ input.eval s ∘ₗ (beta (R := R) x).val := by
  rw [QuantumPredicate.eval_sandwich, LinearMap.adjoint_adjoint]

theorem outerFormula_eval (ell : S → ℕ) (s : S) :
    (outerFormula x input ell).eval s =
      (outerUnitary (R := R) x (ell s)).val ∘ₗ (preFormula x input).eval s ∘ₗ
        LinearMap.adjoint (outerUnitary (R := R) x (ell s)).val :=
  QuantumPredicate.eval_sandwich _ _ _ _

theorem middleFormula_eval (ell k : S → ℕ) (s : S) :
    (middleFormula x input ell k).eval s =
      (mid (R := R) x (ell s) (k s)).val ∘ₗ (preFormula x input).eval s ∘ₗ
        LinearMap.adjoint (mid (R := R) x (ell s) (k s)).val :=
  QuantumPredicate.eval_sandwich _ _ _ _

theorem preFormula_source (A : Assn S (QubitCells (Fin (2^x) ⊕ R)))
    (einput : ∀ s, input.Defined s → input.eval s = A.op s)
    (hinput : ∀ s, input.Defined s) (φ : S → Prop) :
    (preFormula x input).toSource φ = CQAssertion.ofAssn (pre x A) φ :=
  QuantumPredicate.toSource_eq_of_eval _
    (fun s => by simpa using hinput s) _
    (fun s => by rw [preFormula_eval, einput s (hinput s)]; rfl) φ

/-- The mathematical obligation for one live local gate, for any operator. -/
private theorem middle_gate (ell k : ℕ) (hlive : liveG x ell k)
    (Q : EndM (QubitCells (Fin (2^x) ⊕ R)) univ) :
    (mid (R := R) x ell k).val ∘ₗ Q ∘ₗ LinearMap.adjoint (mid (R := R) x ell k).val =
      LinearMap.adjoint (regLift
        ⟨fun j => Sum.inl (regE x (ell, k) j),
          Sum.inl_injective.comp (distE_of_live x hlive)⟩ (gateE x (ell, k))) ∘ₗ
      ((mid (R := R) x ell (k+1)).val ∘ₗ Q ∘ₗ
        LinearMap.adjoint (mid (R := R) x ell (k+1)).val) ∘ₗ
      regLift ⟨fun j => Sum.inl (regE x (ell, k) j),
        Sum.inl_injective.comp (distE_of_live x hlive)⟩ (gateE x (ell, k)) := by
  apply conjugation_step _ (isUnitary_regLift _ _) _ _ Q
  change regLift (D := QubitCells (Fin (2 ^ x) ⊕ R))
    ⟨fun j => Sum.inl (regE x (ell, k) j), _⟩ (gateE x (ell, k)) ∘ₗ
      sysLift (L₂ := R) (parityMid x ell k).val =
    sysLift (L₂ := R) (parityMid x ell (k + 1)).val
  rw [regLift_inl_eq_sysLift (L₂ := R)
    ⟨regE x (ell, k), distE_of_live x hlive⟩ (gateE x (ell, k))]
  rw [← sysLift_comp, parityMid_live hlive]

theorem levelFormulaDeriv (lev : S → ℕ) (c : CounterLens S)
    (hl : ∀ s v, lev (c.set s v) = lev s)
    (φ : ClassicalFormula S (QubitCells (Fin (2^x) ⊕ R))) (hφ : ∀ s v, φ.eval (c.set s v) ↔ φ.eval s)
    (hd : ∀ s v, input.Defined (c.set s v) ↔ input.Defined s)
    (hA : ∀ s v, input.Defined s → input.eval (c.set s v) = input.eval s) :
    TotDerivable ((outerFormula x input lev).toSource φ.eval)
      (BKTransformWp.level x Function.Embedding.inl lev c)
      ((outerFormula x input (fun s => lev s+1)).toSource φ.eval) := by
  refine .conseqDomain ?_
    (QuantumPredicate.countedClosedDomain c (2^x) φ input.Defined
      (middleFormula x input lev) (by intros; simp)
      (fun k s hs => by simp only [middleFormula_eval])
      (fun k s v hs => by
        simp only [middleFormula_eval, preFormula_eval, hl, hA s v hs]) (BKTransformWp.rung x Function.Embedding.inl lev c)
      hφ hd ?_ (by exact ⟨trivial, trivial⟩)) ?_
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1, by simpa using h.2⟩
    · intro s h
      simp only [outerFormula_eval, middleFormula_eval, mid, outerUnitary, parityMid_zero]
      exact le_rfl
  · apply TotDerivable.cond
    · apply AssertionFormula.unitary_formula
        (fun s j => Sum.inl (regE x (lev s, c.get s) j))
        (fun s => gateE x (lev s, c.get s))
        ⟨.and (.and φ (ClassicalFormula.counterBelow c (fun _ => 2^x)))
          (.relation "live rung" (fun s => decide (liveG x (lev s) (c.get s)) = true)
            (.parameter "store" id)), _, middleFormula x input lev c.get⟩
        ⟨.and φ (ClassicalFormula.counterBelow c (fun _ => 2^x)), _,
          middleFormula x input lev (fun s => c.get s+1)⟩
        (fun s h => ⟨h.1.1, by simpa using h.2⟩)
        (fun s h => Sum.inl_injective.comp
          (distE_of_live x (σ := (lev s, c.get s)) (of_decide_eq_true h.1.2)))
      intro s h
      have hlive : liveG x (lev s) (c.get s) := of_decide_eq_true h.1.2
      simp only [QuantumPredicate.liftF_self]
      rw [middleFormula_eval, middleFormula_eval]
      have hm := middle_gate (R := R) x (lev s) (c.get s) hlive ((preFormula x input).eval s)
      exact le_of_eq hm
    · refine .conseqDomain ?_ (.skip _) (CQAssertion.domainEntails_refl _)
      apply QuantumPredicate.domainEntails_of_eval
      · intro s h
        exact ⟨h.1.1, by simpa using h.2⟩
      · intro s h
        have hdead : ¬liveG x (lev s) (c.get s) := of_decide_eq_false h.1.2
        simp only [middleFormula_eval, mid, parityMid_dead hdead]
        exact le_rfl
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1.1, by simpa using h.2⟩
    · intro s h
      simp only [middleFormula_eval, outerFormula_eval, mid, outerUnitary, parityMid_top]
      exact le_rfl

/-- Both nested loops use the supplied formula and preserve its domain. -/
theorem formulaDeriv (cl ck : CounterLens S)
    (hlk : ∀ s v, cl.get (ck.set s v) = cl.get s)
    (φ : ClassicalFormula S (QubitCells (Fin (2^x) ⊕ R))) (hφl : ∀ s v, φ.eval (cl.set s v) ↔ φ.eval s)
    (hφk : ∀ s v, φ.eval (ck.set s v) ↔ φ.eval s)
    (hdl : ∀ s v, input.Defined (cl.set s v) ↔ input.Defined s)
    (hdk : ∀ s v, input.Defined (ck.set s v) ↔ input.Defined s)
    (hAl : ∀ s v, input.Defined s → input.eval (cl.set s v) = input.eval s)
    (hAk : ∀ s v, input.Defined s → input.eval (ck.set s v) = input.eval s) :
    TotDerivable ((preFormula x input).toSource φ.eval)
      (BKTransformWp.prog x Function.Embedding.inl cl ck) (input.toSource φ.eval) := by
  refine .conseqDomain ?_
    (QuantumPredicate.countedClosedDomain cl x φ input.Defined
      (outerFormula x input) (by intros; simp)
      (fun k s hs => by simp only [outerFormula_eval])
      (fun k s v hs => by simp only [outerFormula_eval, preFormula_eval, hAl s v hs])
      (BKTransformWp.level x Function.Embedding.inl cl.get ck) hφl hdl
      (levelFormulaDeriv x input cl.get ck hlk
        (.and φ (ClassicalFormula.counterBelow cl (fun _ => x))) (fun s v => by
          change (φ.eval (ck.set s v) ∧ cl.get (ck.set s v) < x) ↔ (φ.eval s ∧ cl.get s < x)
          rw [hφk, hlk]) hdk hAk) ?_) ?_
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1, by simpa using h.2⟩
    · intro s h
      have hz : (outerUnitary (R := R) x 0).val = 1 := by
        change sysLift (L₂ := R) (parityAt x 0).val = 1
        rw [parityAt_zero, sysLift_one]
      simp only [outerFormula_eval, hz, LinearMap.adjoint_one,
        Module.End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.comp_id, le_refl]
  · apply countedProg_preservesParameters
    · intro s v
      simp only [hlk]
    · exact ⟨trivial, trivial⟩
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s h
      exact ⟨h.1.1, by simpa using h.2⟩
    · intro s h
      rw [outerFormula_eval, preFormula_eval]
      have he : (outerUnitary (R := R) x x).val = (beta (R := R) x).val := by
        simp only [outerUnitary, beta, parityAt_top]
      rw [he]
      have hu := (beta (R := R) x).isUnitary.2
      have eq : (beta (R := R) x).val ∘ₗ
          (LinearMap.adjoint (beta (R := R) x).val ∘ₗ input.eval s ∘ₗ (beta (R := R) x).val) ∘ₗ
          LinearMap.adjoint (beta (R := R) x).val = input.eval s := by
        calc
          _ = ((beta (R := R) x).val ∘ₗ LinearMap.adjoint (beta (R := R) x).val) ∘ₗ
              input.eval s ∘ₗ ((beta (R := R) x).val ∘ₗ LinearMap.adjoint (beta (R := R) x).val) := by
            simp only [LinearMap.comp_assoc]
          _ = input.eval s := by
            rw [hu]
            simp only [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
      exact eq.le

end Qhl.BKTransformIntervals
#print axioms Qhl.BKTransformIntervals.formulaDeriv
