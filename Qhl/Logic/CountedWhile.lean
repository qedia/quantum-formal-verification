import Qhl.Logic.Soundness
import Qhl.Program.FrameParameters

/-!
# Counted-program infrastructure

Counter lenses, counted-program syntax, assertion identities, and non-loop
step helpers. The former backend counted-loop derivation interfaces were
removed with `validTot.whileLoop`; total loops use the product-store rule in
`Qhl.Logic.Source.Rules`. The program definitions are unchanged.
-/

namespace Qhl

open Finset
open scoped NNReal ENNReal ComplexOrder

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-! ## Counter lenses -/

/-- A counter lens: a `ℕ`-valued coordinate of the classical store, with the
read-after-write law.  This is the `StoreLens` idea specialised to the loop
counter, with the one law the counted-loop rule needs. -/
structure CounterLens (σT : Type*) where
  /-- Read the counter. -/
  get : σT → ℕ
  /-- Write the counter, keeping the rest of the store. -/
  set : σT → ℕ → σT
  /-- Read-after-write. -/
  get_set : ∀ σ v, get (set σ v) = v

namespace CounterLens

/-- The whole store is the counter (`σT = ℕ`). -/
def nat : CounterLens ℕ := ⟨fun σ => σ, fun _ v => v, fun _ _ => rfl⟩

/-- The left component of a product store is the counter. -/
def fst (R : Type*) : CounterLens (ℕ × R) :=
  ⟨Prod.fst, fun σ v => (v, σ.2), fun _ _ => rfl⟩

/-- The right component of a product store is the counter. -/
def snd (R : Type*) : CounterLens (R × ℕ) :=
  ⟨Prod.snd, fun σ v => (σ.1, v), fun _ _ => rfl⟩

/-- The first component of a triple store `ℕ × ℕ × R` is the counter. -/
def fst3 (R : Type*) : CounterLens (ℕ × ℕ × R) :=
  ⟨fun σ => σ.1, fun σ v => (v, σ.2), fun _ _ => rfl⟩

/-- The middle component of a triple store `ℕ × ℕ × R` is the counter. -/
def snd3 (R : Type*) : CounterLens (ℕ × ℕ × R) :=
  ⟨fun σ => σ.2.1, fun σ v => (σ.1, v, σ.2.2), fun _ _ => rfl⟩

end CounterLens

/-! ## The program shape -/

/-- The counted loop over the counter lens `c`:
`cnt := 0 ; while cnt < N do BODY ; cnt := cnt + 1 od`, with the bound `N`
read from the store (a literal bound is `N := fun _ => n`). -/
def countedProg (c : CounterLens σT) (N : σT → ℕ) (BODY : Prog σT D) :
    Prog σT D :=
  (Prog.assign fun σ => c.set σ 0).seq
    (Prog.while (fun σ => decide (c.get σ < N σ))
      (BODY.seq (Prog.assign fun σ => c.set σ (c.get σ + 1))))

/-- A counted program preserves any parameter untouched by its counter writes
and body. In nested loops this retains the outer loop's frozen rank. -/
theorem countedProg_preservesParameters {E : Type*} (c : CounterLens σT)
    (N : σT → ℕ) (BODY : Prog σT D) (e : σT → E)
    (hc : ∀ σ k, e (c.set σ k) = e σ) (hp : BODY.PreservesParameters e) :
    (countedProg c N BODY).PreservesParameters e :=
  ⟨fun σ => hc σ 0, hp, fun σ => hc σ (c.get σ + 1)⟩

/-! ## Assertion-side helpers -/

namespace Assn

/-- Read a counter-indexed assertion family at the counter value stored in
`σ` — the loop invariant of the counted-loop rule, before masking. -/
noncomputable def ofFam (g : σT → ℕ) (J : ℕ → Assn σT D) : Assn σT D :=
  ⟨fun σ => (J (g σ)).op σ, fun σ => (J (g σ)).isEffect σ⟩

omit [∀ i, Inhabited (D i)] in
@[simp] theorem ofFam_op (g : σT → ℕ) (J : ℕ → Assn σT D) (σ : σT) :
    (ofFam g J).op σ = (J (g σ)).op σ := rfl

/-- A unitary reads a counter-indexed assertion at the unchanged store. -/
theorem unitaryPre_ofFam_op (g : σT → ℕ) (J : ℕ → Assn σT D)
    {k : ℕ} (r : RegExpr σT L k) (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (σ : σT) :
    ((ofFam g J).unitaryPre r U).op σ = ((J (g σ)).unitaryPre r U).op σ := by
  by_cases hd : Function.Injective (r σ)
  · rw [unitaryPre_op_of_dist _ r U hd, unitaryPre_op_of_dist _ r U hd, ofFam_op]
  · rw [unitaryPre_op_of_not_dist _ r U hd, unitaryPre_op_of_not_dist _ r U hd]

/-- Masks with pointwise-equivalent classical parts are equal. -/
theorem mask_congr {A : Assn σT D} {φ ψ : σT → Prop} (h : ∀ σ, φ σ ↔ ψ σ) :
    A.mask φ = A.mask ψ := by
  ext σ
  by_cases hσ : φ σ
  · rw [mask_op_of_pos hσ, mask_op_of_pos ((h σ).mp hσ)]
  · rw [mask_op_of_neg hσ, mask_op_of_neg fun hc => hσ ((h σ).mpr hc)]

/-- Drop a mask on the left of an entailment: it suffices to compare the
effects where the classical part holds (companion of `mask_le_mask`). -/
theorem mask_le_of_imp_le {A B : Assn σT D} {φ : σT → Prop}
    (h : ∀ σ, φ σ → A.op σ ≤ B.op σ) : A.mask φ ≤ B := by
  intro σ
  by_cases hσ : φ σ
  · rw [mask_op_of_pos hσ]; exact h σ hσ
  · exact op_zero_le (mask_op_of_neg hσ)

/-! The guard/mask bridges: inside a ranked loop body the assertions carry the
guard and the ranking mask as `(A.mand b).mask p`; the counted-chain layer
consumes a single conjunction mask.  The two shapes read the same effect at
every store, so they entail each other pointwise. -/

theorem mand_mask_le (A : Assn σT D) (b : σT → Bool) (p : σT → Prop) :
    (A.mand b).mask p ≤ A.mask fun σ => b σ = true ∧ p σ := by
  intro σ
  by_cases hp : p σ
  · by_cases hb : b σ = true
    · refine le_of_eq ?_
      rw [Assn.mask_op_of_pos (A := A.mand b) hp, Assn.mand_op_of_true hb,
        Assn.mask_op_of_pos (A := A) (show b σ = true ∧ p σ from ⟨hb, hp⟩)]
    · refine Assn.op_zero_le ?_
      rw [Assn.mask_op_of_pos (A := A.mand b) hp]
      exact Assn.mand_op_of_false (by simpa using hb)
  · exact Assn.op_zero_le (Assn.mask_op_of_neg (A := A.mand b) hp)

theorem le_mand_mask (A : Assn σT D) (b : σT → Bool) (p : σT → Prop) :
    (A.mask fun σ => b σ = true ∧ p σ) ≤ (A.mand b).mask p := by
  intro σ
  by_cases h : b σ = true ∧ p σ
  · refine le_of_eq ?_
    rw [Assn.mask_op_of_pos (A := A) h,
      Assn.mask_op_of_pos (A := A.mand b) h.2, Assn.mand_op_of_true h.1]
  · exact Assn.op_zero_le (Assn.mask_op_of_neg (A := A) h)

end Assn

/-! ## The proof obligations of the derived rule

Counted-program assertion identities: the guard, the ranking function, the
masked loop invariant, and the four entailments (R-Conseq) consumes.  They are
stated over the rule's full hypothesis pack. -/

namespace CountedWhile

variable (c : CounterLens σT) (N : σT → ℕ) (n : ℕ) (φ : σT → Prop)
variable (J : ℕ → Assn σT D)

/-- The loop guard `cnt < N`. -/
def loopGuard : σT → Bool := fun σ => decide (c.get σ < N σ)

/-- The ranking function of the counted-loop extension: the passes still to run. -/
def rank : σT → ℕ := fun σ => n - c.get σ

/-- The loop invariant: the family read at the stored counter, masked to the
frame predicate and to `cnt ≤ n`. -/
noncomputable def inv : Assn σT D :=
  (Assn.ofFam c.get J).mask fun σ => φ σ ∧ c.get σ ≤ n

section Obligations

variable {c N n φ J}
variable (hφ : ∀ σ v, φ (c.set σ v) ↔ φ σ)
variable (hN : ∀ σ, φ σ → N σ = n)
variable (hJ : ∀ k σ v, (J k).op (c.set σ v) = (J k).op σ)

include hN in
/-- Entering the loop body at ranking value `m`: the masked invariant entails
the step premise at the counter value `n - m`. -/
private theorem front_le (m : ℕ) :
    ((inv c n φ J).mand (loopGuard c N)).mask (fun σ => rank c n σ = m)
      ≤ (J (n - m)).mask fun σ => φ σ ∧ c.get σ = n - m ∧ n - m < n := by
  intro σ
  by_cases hm : rank c n σ = m
  · rw [Assn.mask_op_of_pos (A := (inv c n φ J).mand (loopGuard c N))
      (φ := fun σ => rank c n σ = m) (σ := σ) hm]
    by_cases hg : loopGuard c N σ = true
    · rw [Assn.mand_op_of_true (A := inv c n φ J) (b := loopGuard c N)
        (σ := σ) hg]
      by_cases hj : φ σ ∧ c.get σ ≤ n
      · obtain ⟨hjφ, hjle⟩ := hj
        simp only [inv]
        rw [Assn.mask_op_of_pos (A := Assn.ofFam c.get J)
          (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := σ) ⟨hjφ, hjle⟩,
          Assn.ofFam_op]
        have hgN : c.get σ < N σ := by
          simpa [loopGuard, decide_eq_true_eq] using hg
        have hlt : c.get σ < n := by rw [hN σ hjφ] at hgN; exact hgN
        simp only [rank] at hm
        have hget : c.get σ = n - m := by omega
        have hmn : n - m < n := by omega
        rw [Assn.mask_op_of_pos (A := J (n - m))
          (φ := fun σ => φ σ ∧ c.get σ = n - m ∧ n - m < n) (σ := σ)
          ⟨hjφ, hget, hmn⟩]
        exact le_of_eq (by rw [hget])
      · simp only [inv]
        exact Assn.op_zero_le (Assn.mask_op_of_neg (A := Assn.ofFam c.get J)
          (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := σ) hj)
    · exact Assn.op_zero_le (Assn.mand_op_of_false (A := inv c n φ J)
        (b := loopGuard c N) (σ := σ) (by simpa using hg))
  · exact Assn.op_zero_le
      (Assn.mask_op_of_neg (A := (inv c n φ J).mand (loopGuard c N))
        (φ := fun σ => rank c n σ = m) (σ := σ) hm)

include hφ hJ in
/-- Leaving the loop body at ranking value `m`: the step conclusion entails
the (Ax-Ass) precondition of the trailing increment. -/
private theorem back_le (m : ℕ) :
    ((J (n - m + 1)).mask fun σ => φ σ ∧ c.get σ = n - m ∧ n - m < n)
      ≤ ((inv c n φ J).mask fun σ => rank c n σ < m).comp
          fun σ => c.set σ (c.get σ + 1) := by
  intro σ
  by_cases h : φ σ ∧ c.get σ = n - m ∧ n - m < n
  · obtain ⟨hφσ, hget, hmn⟩ := h
    rw [Assn.mask_op_of_pos (A := J (n - m + 1))
      (φ := fun σ => φ σ ∧ c.get σ = n - m ∧ n - m < n) (σ := σ)
      ⟨hφσ, hget, hmn⟩, Assn.comp_op]
    have hg' : c.get (c.set σ (c.get σ + 1)) = n - m + 1 := by
      rw [c.get_set, hget]
    have hr' : rank c n (c.set σ (c.get σ + 1)) < m := by
      simp only [rank, hg']; omega
    rw [Assn.mask_op_of_pos (A := inv c n φ J)
      (φ := fun σ => rank c n σ < m) (σ := c.set σ (c.get σ + 1)) hr']
    simp only [inv]
    have hle : c.get (c.set σ (c.get σ + 1)) ≤ n := by rw [hg']; omega
    rw [Assn.mask_op_of_pos (A := Assn.ofFam c.get J)
      (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := c.set σ (c.get σ + 1))
      ⟨(hφ σ (c.get σ + 1)).mpr hφσ, hle⟩, Assn.ofFam_op, hg']
    exact le_of_eq (hJ (n - m + 1) σ (c.get σ + 1)).symm
  · exact Assn.op_zero_le (Assn.mask_op_of_neg (A := J (n - m + 1))
      (φ := fun σ => φ σ ∧ c.get σ = n - m ∧ n - m < n) (σ := σ) h)

include hφ hJ in
/-- Entering the loop: the relativised `J 0` entails the (Ax-Ass)
precondition of the initialiser `cnt := 0`. -/
private theorem entry_le :
    (J 0).mask φ ≤ (inv c n φ J).comp fun σ => c.set σ 0 := by
  intro σ
  by_cases hφσ : φ σ
  · rw [Assn.mask_op_of_pos (A := J 0) (φ := φ) (σ := σ) hφσ, Assn.comp_op]
    simp only [inv]
    have h0 : c.get (c.set σ 0) = 0 := c.get_set σ 0
    rw [Assn.mask_op_of_pos (A := Assn.ofFam c.get J)
      (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := c.set σ 0)
      ⟨(hφ σ 0).mpr hφσ, by rw [h0]; exact Nat.zero_le n⟩,
      Assn.ofFam_op, h0]
    exact le_of_eq (hJ 0 σ 0).symm
  · exact Assn.op_zero_le
      (Assn.mask_op_of_neg (A := J 0) (φ := φ) (σ := σ) hφσ)

include hN in
/-- Leaving the loop: at a false guard the masked invariant pins the counter
to `n` exactly. -/
private theorem exit_le :
    (inv c n φ J).mandNot (loopGuard c N)
      ≤ (J n).mask fun σ => φ σ ∧ c.get σ = n := by
  intro σ
  by_cases hg : loopGuard c N σ = true
  · exact Assn.op_zero_le (Assn.mandNot_op_of_true (A := inv c n φ J)
      (b := loopGuard c N) (σ := σ) hg)
  · rw [Assn.mandNot_op_of_false (A := inv c n φ J) (b := loopGuard c N)
      (σ := σ) (by simpa using hg)]
    by_cases hj : φ σ ∧ c.get σ ≤ n
    · obtain ⟨hjφ, hjle⟩ := hj
      have hge : ¬ c.get σ < N σ := by
        simpa [loopGuard, decide_eq_true_eq] using hg
      have hn : c.get σ = n := by rw [hN σ hjφ] at hge; omega
      simp only [inv]
      rw [Assn.mask_op_of_pos (A := Assn.ofFam c.get J)
        (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := σ) ⟨hjφ, hjle⟩,
        Assn.ofFam_op, hn,
        Assn.mask_op_of_pos (A := J n)
          (φ := fun σ => φ σ ∧ c.get σ = n) (σ := σ) ⟨hjφ, hn⟩]
    · simp only [inv]
      exact Assn.op_zero_le (Assn.mask_op_of_neg (A := Assn.ofFam c.get J)
        (φ := fun σ => φ σ ∧ c.get σ ≤ n) (σ := σ) hj)

end Obligations

end CountedWhile

/-! ## Non-loop step helpers -/

/-- Discharge a one-gate step premise of the counted-`while` rule by
(Ax-Uni)+(R-Conseq): it suffices to check the transformed effect where the
step mask holds. -/
theorem validTot.unitary_stepMask {k : ℕ} (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) {A B : Assn σT D} {φ : σT → Prop}
    (h : ∀ σ, φ σ → A.op σ ≤ ((B.mask φ).unitaryPre r U).op σ) :
    validTot (A.mask φ) (.unitary k r U) (B.mask φ) :=
  validTot_conseq (Assn.mask_le_of_imp_le h)
    (validTot_unitary r U (B.mask φ)) (Assn.le_refl' _)

/-- A unitary preserves an identity assertion masked by a classical predicate.
Only register distinctness on that predicate is required. -/
theorem validTot.unitary_identityMask {k : ℕ} (r : RegExpr σT L k)
    (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (φ : σT → Prop)
    (hd : ∀ σ, φ σ → Function.Injective (r σ)) :
    validTot ((Assn.one : Assn σT D).mask φ) (.unitary k r U)
      (Assn.one.mask φ) := by
  refine validTot_conseq (Assn.mask_le_of_imp_le ?_)
    (validTot_unitary r U _) (Assn.le_refl' _)
  intro σ hσ
  refine Assn.le_op_of_eq_one ?_
  rw [Assn.unitaryPre_op_of_dist _ r U (hd σ hσ), Assn.mask_op_of_pos hσ,
    Assn.one_op, Module.End.one_eq_id, LinearMap.id_comp]
  exact (isUnitary_regLift ⟨r σ, hd σ hσ⟩ (U σ)).1

/-- Identity-mask preservation for a unitary, with an implicit predicate. -/
theorem validTot.unitary_identity_mask {k : ℕ} {φ : σT → Prop}
    (r : RegExpr σT L k) (U : ∀ σ, UnitaryOp (TSpace D (r σ)))
    (hdist : ∀ σ, φ σ → Function.Injective (r σ)) :
    validTot ((Assn.one : Assn σT D).mask φ) (.unitary k r U)
      (Assn.one.mask φ) :=
  validTot.unitary_identityMask r U φ hdist

/-- Assignment preserves an identity mask when its update preserves the
classical predicate. -/
theorem validTot.assign_identityMask (f : σT → σT) (φ : σT → Prop)
    (hφ : ∀ σ, φ σ → φ (f σ)) :
    validTot ((Assn.one : Assn σT D).mask φ) (.assign f) (Assn.one.mask φ) := by
  refine validTot_conseq (Assn.mask_le_of_imp_le ?_) (validTot_assign f _)
    (Assn.le_refl' _)
  intro σ hσ
  rw [Assn.comp_op, Assn.mask_op_of_pos (hφ σ hσ)]
  exact le_rfl

/-! ## Retained nested counted-program syntax

The former backend derivations of this program were removed with the backend
loop rule. The program definition is retained without a derivability claim.
-/

namespace CountedWhileTest

/-- Two nested counted loops of `skip`s; the inner bound is the outer
counter. -/
def toyProg (n : ℕ) : Prog (ℕ × ℕ) D :=
  countedProg (.fst ℕ) (fun _ => n)
    (countedProg (.snd ℕ) (fun σ => σ.1) .skip)

end CountedWhileTest

end Qhl
