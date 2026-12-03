import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.Source.ClassicalFrame
import Qhl.Logic.Source.ReadOnly
import Qhl.Logic.CountedWhile
import Qhl.Program.PreservesParameters

/-! Source counted iteration with a fresh frozen rank and a joint loop premise. -/
namespace Qhl
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

namespace TotDerivable
/-- Counted iteration over a complete invariant, including its partial domain.
The body establishes the invariant after the pending counter increment. -/
theorem countedAssertion (c : CounterLens σT) (N : σT → ℕ)
    (I : CQAssertion σT D) (BODY : Prog σT D)
    (hN : ∀ s k, N (c.set s k) = N s)
    (hbody : TotDerivable
      (I.withClassical fun s => I.classical s ∧ c.get s < N s) BODY
      ((I.subst fun s => c.set s (c.get s + 1)).withClassical
        fun s => I.classical (c.set s (c.get s + 1)) ∧ c.get s < N s))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable (I.subst fun s => c.set s 0) (countedProg c N BODY)
      (I.withClassical fun s => I.classical s ∧ c.get s = N s) := by
  classical
  let J := I.withClassical fun s => I.classical s ∧ c.get s ≤ N s
  let b := fun s => decide (c.get s < N s)
  let inc := fun s => c.set s (c.get s + 1)
  let t := fun s => (↑(N s - c.get s) : Int)
  let χ : σT × Int → Prop := fun p => t p.1 = p.2
  have hlift := hbody.mapStore_pull (τ := σT × Int)
    (StoreLens.fst (R := Int)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  have hχ : (BODY.mapStore (StoreLens.fst (R := Int))).PreservesParameters χ := by
    refine Prog.PreservesParameters.mapStore (StoreLens.fst (R := Int)) t χ ?_ BODY hrank
    intro p s h
    change t s = t p.1 at h
    change (t s = p.2) = (t p.1 = p.2)
    rw [h]
  have hframed := hlift.frameClassicalSource χ hχ
  have hjoint : TotDerivable (J.mergedGhostPre b t)
      ((BODY.seq (.assign inc)).mapStore (StoreLens.fst (R := Int)))
      (J.mergedGhostPost t) := by
    change TotDerivable _
      ((BODY.mapStore (StoreLens.fst (R := Int))).seq
        (.assign (fun p : σT × Int => (inc p.1, p.2)))) _
    refine .seq (.conseq ?_ hframed (CQAssertion.entails_refl _))
      (.conseq ?_ (.assign (fun p : σT × Int => (inc p.1, p.2)) _)
        (CQAssertion.entails_refl _))
    · refine ⟨?_, fun p _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
      intro p h
      exact ⟨⟨h.1.1, of_decide_eq_true h.2.1⟩, h.2.2⟩
    · refine ⟨?_, fun p _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
      intro p h
      change (I.classical (inc p.1) ∧ c.get p.1 < N p.1) ∧ t p.1 = p.2 at h
      change (I.classical (inc p.1) ∧ c.get (inc p.1) ≤ N (inc p.1)) ∧ t (inc p.1) < p.2
      refine ⟨⟨h.1.1, ?_⟩, ?_⟩
      · simpa [inc, c.get_set, hN] using h.1.2
      · dsimp [t, inc]
        rw [hN, c.get_set]
        have he : (↑(N p.1 - c.get p.1) : Int) = p.2 := h.2
        omega
  have hw := TotDerivable.whileLoop b t
    (A := J) (fun _ _ => Int.natCast_nonneg _) hjoint
  refine .seq (.conseq ?_ (.assign (fun s => c.set s 0) J)
    (CQAssertion.entails_refl _)) (.conseq (CQAssertion.entails_refl _) hw ?_)
  · refine ⟨?_, fun s _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
    intro s h
    exact ⟨h, by simp [c.get_set]⟩
  · refine ⟨?_, fun s _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
    intro s h
    have hn : ¬ c.get s < N s := of_decide_eq_false h.2
    exact ⟨h.1.1, Nat.le_antisymm h.1.2 (Nat.le_of_not_gt hn)⟩

/-- A counted program retains its classical input condition and establishes the exact
exit counter. Structural preservation of the remaining-iteration rank frames its
frozen value through the quantum body; the counter increment then decreases it.
This total-domain specialization uses the same complete-invariant proof. -/
theorem countedWhile (c : CounterLens σT) (N : σT → ℕ) (φ : σT → Prop)
    (hφ : ∀ σ k, φ (c.set σ k) ↔ φ σ)
    (hN : ∀ σ k, N (c.set σ k) = N σ)
    (A : Assn σT D) (BODY : Prog σT D)
    (hbody : TotDerivable
      (CQAssertion.ofAssn A (fun σ => φ σ ∧ c.get σ < N σ)) BODY
      (CQAssertion.ofAssn (A.comp (fun σ => c.set σ (c.get σ + 1)))
        (fun σ => φ σ ∧ c.get σ < N σ)))
    (hrank : BODY.PreservesParameters
      (fun σ => (↑(N σ - c.get σ) : Int))) :
    TotDerivable
      (CQAssertion.ofAssn (A.comp (fun σ => c.set σ 0)) φ)
      (countedProg c N BODY)
      (CQAssertion.ofAssn A (fun σ => φ σ ∧ c.get σ = N σ)) := by
  refine .conseq ?_ (countedAssertion c N (CQAssertion.ofAssn A φ) BODY hN ?_ hrank)
    (CQAssertion.entails_refl _)
  · exact ⟨fun s h => (hφ s 0).mpr h, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
  · refine .conseq (CQAssertion.entails_refl _) hbody ?_
    exact ⟨fun s h => ⟨(hφ s _).mpr h.1, h.2⟩,
      fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
end TotDerivable
end Qhl
