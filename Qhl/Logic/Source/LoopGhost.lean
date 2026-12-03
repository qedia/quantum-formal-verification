import Qhl.History.GhostStore
import Qhl.Logic.Source.TotalLoop
import Qhl.Logic.Source.Variable

/-! # The source total-loop rank as an immutable classical ghost variable -/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

namespace CQAssertion

/-- Joint loop premise with a genuine fresh integer variable in the store.
The full assertion, including its definedness, is lifted through the first projection. -/
def mergedGhostPre (A : CQAssertion σT D) (b : σT → Bool) (t : σT → Int) :
    CQAssertion (σT × Int) D :=
  (A.withGhost Int).withClassical (fun p => A.classical p.1 ∧ b p.1 = true ∧ t p.1 = p.2)

/-- Joint postcondition compares the new rank with the unchanged fresh variable. -/
def mergedGhostPost (A : CQAssertion σT D) (t : σT → Int) :
    CQAssertion (σT × Int) D :=
  (A.withGhost Int).withClassical (fun p => A.classical p.1 ∧ t p.1 < p.2)

end CQAssertion

/-- The actual ghost-store body premise is equivalent to its valuations.
Operational store transport keeps the fresh variable unchanged. -/
theorem validTot_mergedGhost_iff (A : CQAssertion σT D) (b : σT → Bool)
    (t : σT → Int) (P : Prog σT D) :
    validTot (A.mergedGhostPre b t).toAssn
      (P.mapStore (StoreLens.fst (R := Int))) (A.mergedGhostPost t).toAssn ↔
      ∀ z : Int, validTot
        (A.withClassical fun σ => A.classical σ ∧ b σ = true ∧ t σ = z).toAssn P
        (A.withClassical fun σ => A.classical σ ∧ t σ < z).toAssn := by
  rw [validTot_mapStore_fst_iff]
  rfl

/-- Soundness of the replacement rule with an explicit fresh classical variable. -/
theorem validTot_sourceWhileMerged_ghost {A : CQAssertion σT D} {b : σT → Bool}
    {P : Prog σT D} (t : σT → Int)
    (hbound : ∀ σ, A.classical σ → 0 ≤ t σ)
    (hBody : validTot (A.mergedGhostPre b t).toAssn
      (P.mapStore (StoreLens.fst (R := Int))) (A.mergedGhostPost t).toAssn) :
    validTot A.toAssn (.while b P)
      (A.withClassical fun σ => A.classical σ ∧ b σ = false).toAssn :=
  validTot_sourceWhileMerged t hbound ((validTot_mergedGhost_iff A b t P).mp hBody)

end Qhl
