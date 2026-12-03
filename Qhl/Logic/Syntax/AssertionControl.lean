import Qhl.Logic.Syntax.AssertionReindex
import Qhl.Logic.Source.Rules
import Qhl.Logic.Syntax.StateRules

namespace Qhl.Syntax
universe u
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type u}
namespace ClassicalFormula
def rankCompare (name : String) (r : Int → Int → Prop)
    (left right : σ → Int) : ClassicalFormula σ D :=
  .relation name (fun p : ULift.{u} Int × ULift.{u} Int => r p.1.down p.2.down)
    (.pair (.parameter "rank" (fun s => ⟨left s⟩))
      (.parameter "ghost" (fun s => ⟨right s⟩)))
@[simp] theorem eval_rankCompare (name : String) (r : Int → Int → Prop)
    (left right : σ → Int) (s : σ) :
    (rankCompare (D := D) name r left right).eval s ↔ r (left s) (right s) := Iff.rfl

end ClassicalFormula
namespace AssertionFormula

/-- Add a classical condition without replacing the existing condition or domain. -/
abbrev andClassical (A : AssertionFormula σ D) (θ : ClassicalFormula σ D) :
    AssertionFormula σ D :=
  A.withClassical (.and A.classical θ)

theorem toSource_andClassical (A : AssertionFormula σ D) (θ : ClassicalFormula σ D) :
    (A.andClassical θ).toSource = A.toSource.withClassical
      (fun s => A.toSource.classical s ∧ θ.eval s) := rfl

/-- The invariant and the false loop guard, with its full quantum domain. -/
abbrev loopExit (A : AssertionFormula σ D) (b : σ → Bool) : AssertionFormula σ D :=
  A.andClassical (.not (.boolean b))

theorem toSource_loopExit (A : AssertionFormula σ D) (b : σ → Bool) :
    (A.loopExit b).toSource =
      A.toSource.withClassical (fun s => A.toSource.classical s ∧ b s = false) := by
  rw [loopExit, andClassical, toSource_withClassical]
  congr 1
  funext s
  apply propext
  simp [ClassicalFormula.eval, ClassicalFormula.boolean, ClassicalTerm.eval,
    AssertionFormula.toSource, QuantumPredicate.toSource]

def ghostPre (A : AssertionFormula σ D) (b : σ → Bool) (rank : σ → Int) :
    AssertionFormula (σ × Int) D :=
  (A.liftGhost).withClassical
    (.and (A.classical.liftGhost)
      (.and (.boolean (b ∘ Prod.fst))
        (.rankCompare "Int.eq" Eq (rank ∘ Prod.fst) Prod.snd)))

def ghostPost (A : AssertionFormula σ D) (rank : σ → Int) :
    AssertionFormula (σ × Int) D :=
  (A.liftGhost).withClassical
    (.and (A.classical.liftGhost)
      (.rankCompare "Int.lt" (· < ·) (rank ∘ Prod.fst) Prod.snd))

/-- Ghost conditions preserve the ambient operand at the original store. -/
@[simp] theorem eval_ambient_ghostPre (A : AssertionFormula σ D)
    (b : σ → Bool) (rank : σ → Int) (s : σ × Int) :
    (A.ghostPre b rank).ambient.quantum.eval s = A.ambient.quantum.eval s.1 :=
  eval_ambient_pull A Prod.fst s

@[simp] theorem eval_ambient_ghostPost (A : AssertionFormula σ D)
    (rank : σ → Int) (s : σ × Int) :
    (A.ghostPost rank).ambient.quantum.eval s = A.ambient.quantum.eval s.1 :=
  eval_ambient_pull A Prod.fst s

theorem defined_ghostPre (A : AssertionFormula σ D)
    (b : σ → Bool) (rank : σ → Int) (s : σ × Int) :
    (A.ghostPre b rank).quantum.Defined s ↔ A.quantum.Defined s.1 :=
  defined_pull A Prod.fst s

theorem defined_ghostPost (A : AssertionFormula σ D)
    (rank : σ → Int) (s : σ × Int) :
    (A.ghostPost rank).quantum.Defined s ↔ A.quantum.Defined s.1 :=
  defined_pull A Prod.fst s

/-- Interpret visible structural operator heads after formula projection. Unknown
mathematical heads are barriers; cuts defined by structural constructors reduce. -/
syntax "qedia_formula_eval_head" : conv

open Lean Meta Elab Tactic in
elab_rules : conv
| `(conv| qedia_formula_eval_head) => withMainContext do
  let mut progress := true
  while progress do
    progress := false
    let lhs := (← Conv.getLhs).consumeMData.headBeta
    let mut ruleProof : Option Expr := none
    if lhs.isAppOf ``Qhl.Syntax.QuantumPredicate.eval then
      let args := lhs.getAppArgs
      let operand := args[args.size - 2]!.consumeMData.headBeta
      let oa := operand.getAppArgs
      let rule := if operand.isAppOf ``Qhl.Syntax.QuantumPredicate.extend then
          some ``Qhl.Syntax.QuantumPredicate.eval_extend
        else if operand.isAppOf ``Qhl.Syntax.QuantumPredicate.subst then
          some ``Qhl.Syntax.QuantumPredicate.eval_subst
        else if operand.isAppOf ``Qhl.Syntax.QuantumPredicate.pull then
          some ``Qhl.Syntax.QuantumPredicate.eval_pull
        else none
      if let some rule := rule then
        -- pull declares its store map before the implicit signature and
        -- predicate; extend and subst put their two operands last.
        let operands := if operand.isAppOf ``Qhl.Syntax.QuantumPredicate.pull then
            #[oa.back!, oa[oa.size - 3]!, args.back!]
          else #[oa[oa.size - 2]!, oa.back!, args.back!]
        ruleProof := some (← mkAppM rule operands)
    else if lhs.isAppOf ``Qhl.liftF then
      -- The bridge applies only to full-register lifts; a local lift remains.
      try
        ruleProof := some (← mkAppM ``Qhl.Syntax.QuantumPredicate.liftF_self
          #[lhs.getAppArgs.back!])
      catch _ => pure ()
    if let some equality := ruleProof then
      let rhs := (← inferType equality).getAppArgs.back!
      Conv.updateLhs rhs equality
      progress := true
  -- Visit explicit composition operands without unfolding their mathematical
  -- definitions. Every other unknown head, including gates, remains a barrier.
  let lhs := (← Conv.getLhs).consumeMData.headBeta
  if lhs.isAppOf ``LinearMap.comp then
    evalTactic (← `(conv| (congr <;> qedia_formula_eval_head)))

/- Reduce dependent record projections before rewriting their predicate values.
The separate dsimp phase retains the types of signature-containment proofs. -/
macro "qedia_formula_eval" : tactic => `(tactic|
  (dsimp only [AssertionFormula.ambient, AssertionFormula.unitaryPre,
     AssertionFormula.subst, AssertionFormula.withClassical,
     AssertionFormula.pull, AssertionFormula.liftGhost,
     AssertionFormula.andClassical, AssertionFormula.ghostPre, AssertionFormula.ghostPost]
   conv => lhs; qedia_formula_eval_head
   conv => rhs; qedia_formula_eval_head
   all_goals simp -failIfUnchanged (disch := assumption) only [qedia_formula_eval]
   all_goals
     conv => lhs; qedia_formula_eval_head
     conv => rhs; qedia_formula_eval_head))

theorem toSource_ghostPre (A : AssertionFormula σ D) (b : σ → Bool) (rank : σ → Int) :
    (A.ghostPre b rank).toSource = A.toSource.mergedGhostPre b rank := by
  rw [ghostPre, toSource_withClassical, toSource_liftGhost]
  have hc : (A.classical.liftGhost).eval = fun p : σ × Int => A.classical.eval p.1 := by
    funext p
    exact propext (ClassicalFormula.eval_liftGhost _ _)
  simp only [ClassicalFormula.eval, ClassicalFormula.boolean,
    ClassicalFormula.rankCompare, ClassicalTerm.eval, hc]
  rfl

theorem toSource_ghostPost (A : AssertionFormula σ D) (rank : σ → Int) :
    (A.ghostPost rank).toSource = A.toSource.mergedGhostPost rank := by
  rw [ghostPost, toSource_withClassical, toSource_liftGhost]
  have hc : (A.classical.liftGhost).eval = fun p : σ × Int => A.classical.eval p.1 := by
    funext p
    exact propext (ClassicalFormula.eval_liftGhost _ _)
  simp only [ClassicalFormula.eval, ClassicalFormula.rankCompare, ClassicalTerm.eval, hc]
  rfl

/-- The source total-loop rule at complete formula endpoints. The fresh-store
body jointly preserves the invariant and decreases the rank; nonnegativity is
required under the classical invariant, independently of quantum definedness. -/
theorem whileLoop (A : AssertionFormula σ D) (b : σ → Bool) (rank : σ → Int)
    {P : Prog σ D}
    (hbound : ∀ s, A.classical.eval s → 0 ≤ rank s)
    (hbody : TotDerivable (A.ghostPre b rank).toSource
      (P.mapStore (StoreLens.fst (R := Int))) (A.ghostPost rank).toSource) :
    TotDerivable A.toSource (.while b P) (A.loopExit b).toSource := by
  rw [toSource_ghostPre, toSource_ghostPost] at hbody
  rw [toSource_loopExit]
  exact TotDerivable.whileLoop b rank hbound hbody

end AssertionFormula
/- The branch bridge is pure assertion mathematics, independent of programs. -/
theorem branch_entry {L S : Type*} [Fintype L] [DecidableEq L]
    {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Inhabited (D i)] (A : CQAssertion S D)
    (b : S → Bool) (B C : AssertionFormula S D)
    (yes : (A.withClassical fun s => A.classical s ∧ b s = true).DomainEntails B.toSource)
    (no : (A.withClassical fun s => A.classical s ∧ b s = false).DomainEntails C.toSource) :
    A.DomainEntails (AssertionFormula.branchBool b B C).toSource := by
  rw [AssertionFormula.toSource_branchBool]
  constructor
  · intro s hs
    cases hb : b s with
    | false => simpa [hb] using no.1 s ⟨⟨hs.1, hb⟩, hs.2⟩
    | true => simpa [hb] using yes.1 s ⟨⟨hs.1, hb⟩, hs.2⟩
  · intro s hs
    cases hb : b s with
    | false => simpa [Assn.guard, hb, CQAssertion.withClassical] using no.2 s ⟨⟨hs.1, hb⟩, hs.2⟩
    | true => simpa [Assn.guard, hb, CQAssertion.withClassical] using yes.2 s ⟨⟨hs.1, hb⟩, hs.2⟩

end Qhl.Syntax

/- Interpret structural formula operations using shared proved equalities.
Partial-domain equivalences (measurement and accumulation) are not rewritten. -/
open Lean.Parser.Tactic in
macro "qedia_formula_source_with" args:simpArgs : conv => do
  let `(simpArgs| [$extra,*]) := args | Lean.Macro.throwUnsupported
  `(conv|
  (simp -failIfUnchanged only [
    Qhl.Syntax.AssertionFormula.toSource_ghostPre,
    Qhl.Syntax.AssertionFormula.toSource_ghostPost,
    Qhl.Syntax.AssertionFormula.toSource_subst,
    Qhl.Syntax.AssertionFormula.toSource_withClassical,
    Qhl.Syntax.AssertionFormula.toSource_unitaryPre,
    Qhl.Syntax.AssertionFormula.toSource_mask,
    Qhl.Syntax.AssertionFormula.toSource_pull,
    Qhl.Syntax.AssertionFormula.toSource_liftGhost,
    Qhl.Syntax.effect_source, Qhl.Syntax.effect_classical,
    Qhl.Syntax.ClassicalFormula.eval_liftGhost, Qhl.Syntax.ClassicalFormula.eval_pull,
    Qhl.Syntax.ClassicalFormula.eval_boolean, Qhl.Syntax.ClassicalFormula.eval_rankCompare,
    Qhl.Syntax.ClassicalFormula.eval, Qhl.Syntax.ClassicalTerm.eval, $extra,*]
   simp -failIfUnchanged only [Qhl.Syntax.AssertionFormula.withClassical,
     Qhl.Syntax.AssertionFormula.pull, Qhl.Syntax.AssertionFormula.subst,
     Qhl.Syntax.AssertionFormula.andClassical, Qhl.Syntax.effect_classical,
     Qhl.Syntax.ClassicalFormula.eval_subst, Qhl.Syntax.ClassicalFormula.eval_pull,
     Qhl.Syntax.ClassicalFormula.eval_liftGhost, Qhl.Syntax.ClassicalFormula.eval,
     Qhl.Syntax.ClassicalTerm.eval, id_eq, $extra,*]))

/- Normalize total-effect source records only when a semantic export needs them. -/
open Lean.Parser.Tactic in
macro "qedia_formula_source_with" args:simpArgs " reducing_records" : conv =>
  `(conv|
    (simp -failIfUnchanged only [Qhl.Syntax.AssertionFormula.toSource_loopExit]
     qedia_formula_source_with $args
     simp -failIfUnchanged only [Qhl.CQAssertion.subst, Qhl.CQAssertion.withClassical, Qhl.CQAssertion.ofAssn]))
