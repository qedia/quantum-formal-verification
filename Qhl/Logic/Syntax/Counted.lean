import Qhl.Logic.Syntax.StateRules
import Qhl.Logic.Syntax.Coherent
import Qhl.Logic.Syntax.CoherentProductState
import Qhl.Logic.Syntax.AssertionControl
import Qhl.Logic.Source.CountedFamily

/-! Counted loops with formula-valued invariants. The underlying derived rule
supplies the joint invariant/rank premise, fresh coordinate and nonnegativity. -/
namespace Qhl.Syntax.ClassicalFormula
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

/-- The loop guard retains its counter and bound as classical terms. -/
abbrev counterBelow (c : CounterLens σ) (N : σ → ℕ) : ClassicalFormula σ D :=
  .relation "counter < bound"
    (fun p : ULift ℕ × ULift ℕ => p.1.down < p.2.down)
    (.pair (.parameter "counter" (fun s => ⟨c.get s⟩))
      (.parameter "bound" (fun s => ⟨N s⟩)))
end Qhl.Syntax.ClassicalFormula

namespace Qhl.Syntax.AssertionFormula
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

/-- Complete-assertion counted iteration, derived from the single source proof. -/
theorem counted (c : CounterLens σ) (N : σ → ℕ)
    (I : AssertionFormula σ D) (BODY : Prog σ D)
    (hN : ∀ s k, N (c.set s k) = N s)
    (hbody : TotDerivable
      (I.andClassical (ClassicalFormula.counterBelow c N)).toSource BODY
      ((I.subst fun s => c.set s (c.get s + 1)).andClassical
        (ClassicalFormula.counterBelow c N)).toSource)
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable (I.subst fun s => c.set s 0).toSource (countedProg c N BODY)
      (I.andClassical (.relation "counter = bound"
        (fun p : ULift ℕ × ULift ℕ => p.1.down = p.2.down)
        (.pair (.parameter "counter" (fun s => ⟨c.get s⟩))
          (.parameter "bound" (fun s => ⟨N s⟩))))).toSource := by
  simpa only [toSource_andClassical, toSource_subst, ClassicalFormula.counterBelow, ClassicalFormula.eval,
    ClassicalFormula.boolean, ClassicalTerm.eval, decide_eq_true_eq,
    CQAssertion.subst] using
    TotDerivable.countedAssertion c N I.toSource BODY hN
      (by simpa only [toSource_andClassical, toSource_subst, ClassicalFormula.counterBelow, ClassicalFormula.eval,
        ClassicalFormula.boolean, ClassicalTerm.eval, decide_eq_true_eq,
        CQAssertion.subst] using hbody) hrank

open scoped ComplexOrder

/-- Counted iteration with mathematical entry and exit consequences on the supplied
complete assertions, with total quantum invariant and postcondition. The input may
remain partial. Substitution and guard interpretation stay with the rule. -/
theorem countedWithConsequences (c : CounterLens σ) (n : Nat)
    (A I B : AssertionFormula σ D)
    (hI : ∀ s, I.quantum.Defined s := by intro s; simp)
    (hB : ∀ s, B.quantum.Defined s := by intro s; simp)
    (BODY : Prog σ D)
    (hbody : TotDerivable
      (I.andClassical (ClassicalFormula.counterBelow c (fun _ => n))).toSource BODY
      ((I.subst (fun s => c.set s (c.get s + 1))).andClassical
        (ClassicalFormula.counterBelow c (fun _ => n))).toSource)
    (hrank : BODY.PreservesParameters (fun s => (↑(n - c.get s) : Int)))
    (hinit : ∀ s, A.classical.eval s → I.classical.eval (c.set s 0))
    (hentry : ∀ s, liftF D (subset_univ _) (A.quantum.eval s) ≤
      liftF D (subset_univ _) (I.quantum.eval (c.set s 0)))
    (hexit : ∀ s, I.classical.eval s → c.get s = n → B.classical.eval s)
    (hfinal : ∀ s, c.get s = n → liftF D (subset_univ _) (I.quantum.eval s) ≤
      liftF D (subset_univ _) (B.quantum.eval s)) :
    TotDerivable A.toSource (countedProg c (fun _ => n) BODY) B.toSource := by
  refine .conseqDomain ?_ (counted c (fun _ => n) I BODY (fun _ _ => rfl) hbody hrank) ?_
  · apply domainEntails_of_eval
    · intro s hs
      exact ⟨(ClassicalFormula.eval_subst _ _ _).mpr (hinit s hs.1),
        (QuantumPredicate.defined_subst _ _ _).mpr (hI _)⟩
    · intro s _
      simpa only [subst, QuantumPredicate.eval_subst] using hentry s
  · apply domainEntails_of_eval
    · intro s hs
      exact ⟨hexit s hs.1.1 hs.1.2, hB s⟩
    · intro s hs
      exact hfinal s hs.1.2

/-- For a total quantum invariant, a unitary counted body needs classical
preservation and its operator inequality. The rule owns the unchanged guard and
counter substitution. -/
theorem countedUnitaryBody (c : CounterLens σ) (n : Nat)
    (I : AssertionFormula σ D) (hI : ∀ s, I.quantum.Defined s := by intro s; simp)
    {k : Nat} (r : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (r s)))
    (hr : ∀ s, Function.Injective (r s))
    (hc : ∀ s, I.classical.eval s → c.get s < n →
      I.classical.eval (c.set s (c.get s + 1)))
    (hq : ∀ s, c.get s < n → liftF D (subset_univ _) (I.quantum.eval s) ≤
      LinearMap.adjoint (regLift ⟨r s, hr s⟩ (U s)) ∘ₗ
        liftF D (subset_univ _) (I.quantum.eval (c.set s (c.get s + 1))) ∘ₗ
          regLift ⟨r s, hr s⟩ (U s)) :
    TotDerivable
      (I.andClassical (ClassicalFormula.counterBelow c (fun _ => n))).toSource (.unitary k r U)
      ((I.subst (fun s => c.set s (c.get s + 1))).andClassical
        (ClassicalFormula.counterBelow c (fun _ => n))).toSource := by
  refine unitary_formula r U _ _ ?_ (fun s _ => hr s) ?_
  · intro s hs
    exact ⟨⟨(ClassicalFormula.eval_subst _ _ _).mpr (hc s hs.1.1 hs.1.2), hs.1.2⟩,
      (QuantumPredicate.defined_subst _ _ _).mpr (hI _)⟩
  · intro s hs
    simpa only [andClassical, withClassical, subst, QuantumPredicate.eval_subst] using hq s hs.1.2

end Qhl.Syntax.AssertionFormula

namespace Qhl.Syntax.QuantumPredicate
open Finset
open scoped ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

/-- Counted iteration preserves the complete interpreted assertion. -/
private theorem counted (c : CounterLens σ) (N : σ → ℕ) (φ : σ → Prop)
    (hφ : ∀ s k, φ (c.set s k) ↔ φ s)
    (hN : ∀ s k, N (c.set s k) = N s)
    (A : QuantumPredicate σ D (fun _ => univ))
    (BODY : Prog σ D)
    (hbody : TotDerivable (A.toSource (fun s => φ s ∧ c.get s < N s)) BODY
      ((A.subst (fun s => c.set s (c.get s + 1))).toSource
        (fun s => φ s ∧ c.get s < N s)))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable ((A.subst (fun s => c.set s 0)).toSource φ)
      (countedProg c N BODY) (A.toSource (fun s => φ s ∧ c.get s = N s)) := by
  refine .conseqDomain ?_
    (TotDerivable.countedAssertion c N (A.toSource φ) BODY hN ?_ hrank)
    (CQAssertion.domainEntails_refl _)
  · rw [← toSource_subst]
    exact domainEntails_of_eval _ _ _ _
      (fun s h => ⟨(hφ s 0).mpr h.1, h.2⟩) (fun _ _ => le_rfl)
  · rw [← toSource_subst]
    exact .conseqDomain (CQAssertion.domainEntails_refl _) hbody
      (domainEntails_of_eval _ _ _ _
        (fun s h => ⟨⟨(hφ s _).mpr h.1.1, h.1.2⟩, h.2⟩) (fun _ _ => le_rfl))

/-- Closed families with a preserved partial domain. Undefined operands remain
undefined even when their masked effect is zero. -/
theorem countedClosedDomainVar (c : CounterLens σ) (N : σ → ℕ) (φ : ClassicalFormula σ D) (ρ : σ → Prop)
    (F : (σ → ℕ) → QuantumPredicate σ D (fun _ => univ))
    (hF : ∀ k s, (F k).Defined s ↔ ρ s)
    (hindex : ∀ k s, ρ s → (F k).eval s = (F (fun _ => k s)).eval s)
    (hpres : ∀ k s v, ρ s → (F (fun _ => k)).eval (c.set s v) =
      (F (fun _ => k)).eval s)
    (BODY : Prog σ D) (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s)
    (hρ : ∀ s k, ρ (c.set s k) ↔ ρ s)
    (hN : ∀ s k, N (c.set s k) = N s)
    (hbody : TotDerivable ((F c.get).toSource (fun s => φ.eval s ∧ c.get s < N s)) BODY
      ((F (fun s => c.get s + 1)).toSource (fun s => φ.eval s ∧ c.get s < N s)))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable ((F (fun _ => 0)).toSource φ.eval) (countedProg c N BODY)
      ((F N).toSource (fun s => φ.eval s ∧ c.get s = N s)) := by
  let I := F c.get
  have hd (f : σ → σ) (s : σ) :
      (I.subst f).Defined s ↔ ρ (f s) := by
    rw [defined_subst, hF]
  have hstep : TotDerivable (I.toSource (fun s => φ.eval s ∧ c.get s < N s)) BODY
      ((I.subst (fun s => c.set s (c.get s + 1))).toSource
        (fun s => φ.eval s ∧ c.get s < N s)) := by
    refine .conseqDomain (CQAssertion.domainEntails_refl _) hbody
      (domainEntails_of_eval _ _ _ _ ?_ ?_)
    · intro s h
      exact ⟨h.1, (hd _ s).mpr ((hρ s _).mpr ((hF _ s).mp h.2))⟩
    · intro s h
      have hs := (hF _ s).mp h.2
      apply le_of_eq
      simp only [I, eval_subst, hindex _ _ hs, c.get_set,
        hindex _ _ ((hρ s _).mpr hs), hpres _ _ _ hs]
  have hloop := counted c N φ.eval hφ hN I BODY hstep hrank
  refine .conseqDomain (domainEntails_of_eval _ _ _ _ ?_ ?_) hloop
    (domainEntails_of_eval _ _ _ _ ?_ ?_)
  · intro s h
    exact ⟨h.1, (hd _ s).mpr ((hρ s 0).mpr ((hF _ s).mp h.2))⟩
  · intro s h
    have hs := (hF _ s).mp h.2
    apply le_of_eq
    simp only [I, eval_subst, hindex _ _ hs, c.get_set,
      hindex _ _ ((hρ s 0).mpr hs), hpres _ _ _ hs]
  · intro s h
    exact ⟨h.1, (hF _ s).mpr ((hF _ s).mp h.2)⟩
  · intro s h
    have hs := (hF _ s).mp h.2
    exact le_of_eq (by simp only [I, hindex _ _ hs, h.1.2])

/-- Closed formula families need only index specialization and counter independence.
The semantic invariant is derived internally from the supplied formula. -/
theorem countedClosedVar (c : CounterLens σ) (N : σ → ℕ) (φ : ClassicalFormula σ D)
    (F : (σ → ℕ) → QuantumPredicate σ D (fun _ => univ))
    (hF : ∀ k s, (F k).Defined s)
    (hindex : ∀ k s, (F k).eval s = (F (fun _ => k s)).eval s := by
      intros; simp [Qhl.Syntax.QuantumPredicate.eval_coherent, Qhl.Syntax.FormalState.eval_productSum,
        Qhl.Syntax.FormalState.eval_qubitProduct, Qhl.Syntax.eval_ambientProductFormula])
    (hpres : ∀ k s v, (F (fun _ => k)).eval (c.set s v) =
      (F (fun _ => k)).eval s)
    (BODY : Prog σ D) (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s)
    (hN : ∀ s k, N (c.set s k) = N s)
    (hbody : TotDerivable ((F c.get).toSource (fun s => φ.eval s ∧ c.get s < N s)) BODY
      ((F (fun s => c.get s + 1)).toSource (fun s => φ.eval s ∧ c.get s < N s)))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable ((F (fun _ => 0)).toSource φ.eval) (countedProg c N BODY)
      ((F N).toSource (fun s => φ.eval s ∧ c.get s = N s)) :=
  countedClosedDomainVar c N φ (fun _ => True) F
    (fun k s => ⟨fun _ => trivial, fun _ => hF k s⟩)
    (fun k s _ => hindex k s) (fun k s v _ => hpres k s v)
    BODY hφ (fun _ _ => Iff.rfl) hN hbody hrank

theorem countedClosed (c : CounterLens σ) (n : ℕ) (φ : ClassicalFormula σ D)
    (F : (σ → ℕ) → QuantumPredicate σ D (fun _ => univ))
    (hpres : ∀ k s v, (F (fun _ => k)).eval (c.set s v) =
      (F (fun _ => k)).eval s)
    (BODY : Prog σ D) (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s)
    (hbody : TotDerivable ((F c.get).toSource (fun s => φ.eval s ∧ c.get s < n)) BODY
      ((F (fun s => c.get s + 1)).toSource (fun s => φ.eval s ∧ c.get s < n)))
    (hrank : BODY.PreservesParameters (fun s => (↑(n - c.get s) : Int)))
    (hF : ∀ k s, (F k).Defined s := by
      intros; simp only [Qhl.Syntax.QuantumPredicate.defined_coherent]; solve_by_elim)
    (hindex : ∀ k s, (F k).eval s = (F (fun _ => k s)).eval s := by
      intros; simp [Qhl.Syntax.QuantumPredicate.eval_coherent, Qhl.Syntax.FormalState.eval_productSum,
        Qhl.Syntax.FormalState.eval_qubitProduct, Qhl.Syntax.eval_ambientProductFormula]) :
    TotDerivable ((F (fun _ => 0)).toSource φ.eval) (countedProg c (fun _ => n) BODY)
      ((F (fun _ => n)).toSource (fun s => φ.eval s ∧ c.get s = n)) :=
  countedClosedVar c (fun _ => n) φ F hF hindex hpres BODY hφ (fun _ _ => rfl) hbody hrank


/-- Closed families with a preserved partial domain. Undefined operands remain
undefined even when their masked effect is zero. -/
theorem countedClosedDomain (c : CounterLens σ) (n : ℕ) (φ : ClassicalFormula σ D) (ρ : σ → Prop)
    (F : (σ → ℕ) → QuantumPredicate σ D (fun _ => univ))
    (hF : ∀ k s, (F k).Defined s ↔ ρ s)
    (hindex : ∀ k s, ρ s → (F k).eval s = (F (fun _ => k s)).eval s)
    (hpres : ∀ k s v, ρ s → (F (fun _ => k)).eval (c.set s v) =
      (F (fun _ => k)).eval s)
    (BODY : Prog σ D) (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s)
    (hρ : ∀ s k, ρ (c.set s k) ↔ ρ s)
    (hbody : TotDerivable ((F c.get).toSource (fun s => φ.eval s ∧ c.get s < n)) BODY
      ((F (fun s => c.get s + 1)).toSource (fun s => φ.eval s ∧ c.get s < n)))
    (hrank : BODY.PreservesParameters (fun s => (↑(n - c.get s) : Int))) :
    TotDerivable ((F (fun _ => 0)).toSource φ.eval) (countedProg c (fun _ => n) BODY)
      ((F (fun _ => n)).toSource (fun s => φ.eval s ∧ c.get s = n)) :=
  countedClosedDomainVar c (fun _ => n) φ ρ F hF hindex hpres BODY hφ hρ
    (fun _ _ => rfl) hbody hrank

end Qhl.Syntax.QuantumPredicate
