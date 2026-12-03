import Qhl.Logic.Source.Consequence

/-! # The source total-loop rule for explicit classical-quantum assertions -/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

namespace CQAssertion

/-- Replace only the classical formula, keeping the quantum formula and its
domain unchanged. -/
def withClassical (A : CQAssertion σT D) (φ : σT → Prop) :
    CQAssertion σT D := { A with classical := φ }

/-- The source identity quantum predicate, defined at every classical state. -/
def identity (φ : σT → Prop) : CQAssertion σT D where
  classical := φ
  defined := fun _ => True
  quantum := Assn.one

/-- The source identity predicate interprets as the usual masked identity. -/
theorem identity_toAssn (φ : σT → Prop) :
    (identity (D := D) φ).toAssn = (Assn.one : Assn σT D).mask φ := by
  apply Assn.ext
  funext σ
  change ((Assn.one : Assn σT D).mask (fun τ => φ τ ∧ True)).op σ =
    ((Assn.one : Assn σT D).mask φ).op σ
  by_cases hφ : φ σ
  · rw [Assn.mask_op_of_pos hφ, Assn.mask_op_of_pos ⟨hφ, trivial⟩]
  · rw [Assn.mask_op_of_neg hφ,
      Assn.mask_op_of_neg (fun h => hφ h.1)]

/-- Guarded source assertions agree with the backend's nested masks. -/
theorem guard_toAssn (A : CQAssertion σT D) (b : σT → Bool) :
    (A.withClassical fun σ => A.classical σ ∧ b σ = true).toAssn =
      ((A.quantum.mask A.defined).mask A.classical).mand b := by
  apply Assn.ext
  funext σ
  by_cases hc : A.classical σ
  · by_cases hd : A.defined σ
    · by_cases hb : b σ = true
      · simp [toAssn, withClassical, Assn.mand, Assn.mask, hc, hd, hb]
      · simp [toAssn, withClassical, Assn.mand, Assn.mask, hc, hd, hb]
    · simp [toAssn, withClassical, Assn.mand, Assn.mask, hc, hd]
  · simp [toAssn, withClassical, Assn.mand, Assn.mask, hc]

/-- Exit source assertions agree with the backend's negated-guard mask. -/
theorem exit_toAssn (A : CQAssertion σT D) (b : σT → Bool) :
    (A.withClassical fun σ => A.classical σ ∧ b σ = false).toAssn =
      ((A.quantum.mask A.defined).mask A.classical).mandNot b := by
  apply Assn.ext
  funext σ
  by_cases hc : A.classical σ
  · by_cases hd : A.defined σ
    · by_cases hb : b σ = false
      · simp [toAssn, withClassical, Assn.mandNot, Assn.mask, hc, hd, hb]
      · simp [toAssn, withClassical, Assn.mandNot, Assn.mask, hc, hd, hb]
    · simp [toAssn, withClassical, Assn.mandNot, Assn.mask, hc, hd]
  · simp [toAssn, withClassical, Assn.mandNot, Assn.mask, hc]

/-- The definedness mask is associative with the classical mask. -/
theorem toAssn_eq_nested_mask (A : CQAssertion σT D) :
    A.toAssn = (A.quantum.mask A.defined).mask A.classical := by
  apply Assn.ext
  funext σ
  by_cases hc : A.classical σ
  · by_cases hd : A.defined σ
    · simp [toAssn, Assn.mask, hc, hd]
    · simp [toAssn, Assn.mask, hc, hd]
  · simp [toAssn, Assn.mask, hc]

end CQAssertion

/-- The source total-loop rule with joint preservation and decrease.
The integer family ranges over valuations of a fresh auxiliary variable;
the assertion (including its domain), guard, rank and body cannot read it. -/
theorem validTot_sourceWhileMerged {A : CQAssertion σT D} {b : σT → Bool}
    {P : Prog σT D} (t : σT → Int)
    (hbound : ∀ σ, A.classical σ → 0 ≤ t σ)
    (hBody : ∀ z : Int, validTot
      (A.withClassical fun σ => A.classical σ ∧ b σ = true ∧ t σ = z).toAssn P
      (A.withClassical fun σ => A.classical σ ∧ t σ < z).toAssn) :
    validTot A.toAssn (.while b P)
      (A.withClassical fun σ => A.classical σ ∧ b σ = false).toAssn := by
  have hNat : ∀ n : ℕ, validTot
      ((A.toAssn.mand b).mask fun σ => (t σ).toNat = n) P
      (A.toAssn.mask fun σ => (t σ).toNat < n) := by
    intro n
    have hpre :
        (A.withClassical fun σ => A.classical σ ∧ b σ = true ∧ t σ = (n : Int)).toAssn =
          (A.toAssn.mand b).mask (fun σ => (t σ).toNat = n) := by
      apply Assn.ext
      funext σ
      by_cases hc : A.classical σ
      · have ht : t σ = (n : Int) ↔ (t σ).toNat = n := by
          have hn := hbound σ hc
          omega
        by_cases hd : A.defined σ <;> by_cases hb : b σ = true <;>
          simp [CQAssertion.toAssn, CQAssertion.withClassical,
            Assn.mand, Assn.mask, hc, hd, hb, ht]
      · simp [CQAssertion.toAssn, CQAssertion.withClassical,
          Assn.mand, Assn.mask, hc]
    have hpost :
        (A.withClassical fun σ => A.classical σ ∧ t σ < (n : Int)).toAssn =
          A.toAssn.mask (fun σ => (t σ).toNat < n) := by
      apply Assn.ext
      funext σ
      by_cases hc : A.classical σ
      · have ht : t σ < (n : Int) ↔ (t σ).toNat < n := by
          have hn := hbound σ hc
          omega
        by_cases hd : A.defined σ <;>
          simp [CQAssertion.toAssn, CQAssertion.withClassical,
            Assn.mask, hc, hd, ht]
      · simp [CQAssertion.toAssn, CQAssertion.withClassical, Assn.mask, hc]
    simpa only [hpre, hpost] using hBody (n : Int)
  have h := validTot_while (fun σ => (t σ).toNat) hNat
  rw [CQAssertion.exit_toAssn]
  simpa only [CQAssertion.toAssn_eq_nested_mask] using h

end Qhl
