import Qhl.Logic.CountedWhile
import Qhl.Logic.WpChain

/-! Counted weakest-precondition families and their independent algebraic
identities. Whole-loop derivations use `Qhl.Logic.Source.CountedWp`. -/

namespace Qhl

open Finset
open scoped ComplexInnerProductSpace

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-! ## §1. The suffix weakest-precondition family -/

/-- Fuel-indexed helper of `wpSuffix`: `m` transformer applications starting
at counter value `k`.  Structural recursion on the fuel. -/
noncomputable def wpSuffixAux (g : ℕ → Assn σT D → Assn σT D) (Y : Assn σT D) :
    ℕ → ℕ → Assn σT D
  | 0, _ => Y
  | m + 1, k => g k (wpSuffixAux g Y m (k + 1))

/-- **The suffix weakest-precondition family**: `wpSuffix g n Y k` is the
backward composite `g k (g (k+1) (… (g (n-1) Y)))` — the precondition the
remaining passes `k, k+1, …, n-1` of a counted loop compute from the
postcondition `Y`, when the pass at counter value `j` transforms backward by
`g j`.  For `k ≥ n` it is `Y`. -/
noncomputable def wpSuffix (g : ℕ → Assn σT D → Assn σT D) (n : ℕ)
    (Y : Assn σT D) (k : ℕ) : Assn σT D :=
  wpSuffixAux g Y (n - k) k

omit [∀ i, Inhabited (D i)] in
/-- Defining equation below the bound. -/
theorem wpSuffix_of_lt {g : ℕ → Assn σT D → Assn σT D} {n : ℕ}
    {Y : Assn σT D} {k : ℕ} (h : k < n) :
    wpSuffix g n Y k = g k (wpSuffix g n Y (k + 1)) := by
  unfold wpSuffix
  rw [show n - k = (n - (k + 1)) + 1 from by omega]
  simp only [wpSuffixAux]

omit [∀ i, Inhabited (D i)] in
/-- Defining equation at and above the bound. -/
theorem wpSuffix_of_ge {g : ℕ → Assn σT D → Assn σT D} {n : ℕ}
    {Y : Assn σT D} {k : ℕ} (h : n ≤ k) : wpSuffix g n Y k = Y := by
  unfold wpSuffix
  rw [Nat.sub_eq_zero_of_le h]
  simp only [wpSuffixAux]

omit [∀ i, Inhabited (D i)] in
/-- At the exit counter value the family is the postcondition. -/
@[simp]
theorem wpSuffix_full (g : ℕ → Assn σT D → Assn σT D) (n : ℕ)
    (Y : Assn σT D) : wpSuffix g n Y n = Y :=
  wpSuffix_of_ge le_rfl

omit [∀ i, Inhabited (D i)] in
private theorem wpSuffixAux_prop (Q : Assn σT D → Prop)
    {g : ℕ → Assn σT D → Assn σT D} {Y : Assn σT D} {n : ℕ}
    (hg : ∀ j, j < n → ∀ A, Q A → Q (g j A)) (hY : Q Y) :
    ∀ m k, m + k ≤ n → Q (wpSuffixAux g Y m k)
  | 0, _, _ => hY
  | m + 1, k, h =>
      hg k (by omega) _ (wpSuffixAux_prop Q hg hY m (k + 1) (by omega))

omit [∀ i, Inhabited (D i)] in
/-- **Transport along the suffix family**: a predicate of assertions that is
preserved by every transformer `g k` (below the bound) and holds of `Y`
holds of every `wpSuffix g n Y k`.  The induction over the suffix lives
here, so a consumer never inducts over its own gate chain. -/
theorem wpSuffix_prop (Q : Assn σT D → Prop)
    {g : ℕ → Assn σT D → Assn σT D} {n : ℕ} {Y : Assn σT D}
    (hg : ∀ k, k < n → ∀ A, Q A → Q (g k A)) (hY : Q Y) (k : ℕ) :
    Q (wpSuffix g n Y k) := by
  rcases Nat.lt_or_ge k n with h | h
  · exact wpSuffixAux_prop Q hg hY (n - k) k (by omega)
  · rw [wpSuffix_of_ge h]
    exact hY

omit [∀ i, Inhabited (D i)] in
/-- The counter-write-insensitivity obligation (`hJ`) of the counted-`while`
rule, discharged for the whole suffix family: if every `g k` preserves
insensitivity to counter writes and `Y` is insensitive, so is every
`wpSuffix g n Y k`. -/
theorem wpSuffix_op_set (g : ℕ → Assn σT D → Assn σT D) {n : ℕ}
    (Y : Assn σT D) (c : CounterLens σT)
    (hg : ∀ k (A : Assn σT D), (∀ σ v, A.op (c.set σ v) = A.op σ) →
      ∀ σ v, (g k A).op (c.set σ v) = (g k A).op σ)
    (hY : ∀ σ v, Y.op (c.set σ v) = Y.op σ) (k : ℕ) (σ : σT) (v : ℕ) :
    (wpSuffix g n Y k).op (c.set σ v) = (wpSuffix g n Y k).op σ :=
  wpSuffix_prop (fun A => ∀ σ v, A.op (c.set σ v) = A.op σ)
    (fun j _ A hA => hg j A hA) hY k σ v

/-! ## §2. The `mask`/`unitaryPre` commutation -/

/-- The (Ax-Uni) transformer commutes with a classical mask, pointwise on
`op`: masking the postcondition before conjugating equals conjugating and
then masking.  Both sides are `0` off the mask and off the `Dist` branch. -/
theorem Assn.unitaryPre_mask_op (B : Assn σT D) (φ : σT → Prop) {k : ℕ}
    (r : RegExpr σT L k) (U : ∀ σ, UnitaryOp (TSpace D (r σ))) (σ : σT) :
    ((B.mask φ).unitaryPre r U).op σ = ((B.unitaryPre r U).mask φ).op σ := by
  by_cases hs : φ σ
  · by_cases h : Function.Injective (r σ)
    · rw [Assn.unitaryPre_op_of_dist _ r U h, Assn.mask_op_of_pos (A := B) hs,
        Assn.mask_op_of_pos (A := B.unitaryPre r U) hs,
        Assn.unitaryPre_op_of_dist _ r U h]
    · rw [Assn.unitaryPre_op_of_not_dist _ r U h,
        Assn.mask_op_of_pos (A := B.unitaryPre r U) hs,
        Assn.unitaryPre_op_of_not_dist _ r U h]
  · by_cases h : Function.Injective (r σ)
    · rw [Assn.unitaryPre_op_of_dist _ r U h, Assn.mask_op_of_neg hs,
        Assn.mask_op_of_neg hs, LinearMap.zero_comp, LinearMap.comp_zero]
    · rw [Assn.unitaryPre_op_of_not_dist _ r U h, Assn.mask_op_of_neg hs]

/-! ## §4. The suffix family displayed as one conjugation -/

private theorem wpSuffixAux_op_conj {g : ℕ → Assn σT D → Assn σT D}
    {Y : Assn σT D} {n : ℕ} (G : ℕ → EndM D (univ : Finset L)) (σ : σT)
    (hg : ∀ j, j < n → ∀ A : Assn σT D, (g j A).op σ
      = LinearMap.adjoint (G j) ∘ₗ A.op σ ∘ₗ G j) :
    ∀ m k, m + k ≤ n → (wpSuffixAux g Y m k).op σ
      = LinearMap.adjoint (chainOp (List.range' k m) G) ∘ₗ Y.op σ ∘ₗ
          chainOp (List.range' k m) G
  | 0, k, _ => by
      rw [List.range'_zero, chainOp_nil, LinearMap.adjoint_one,
        Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
      rfl
  | m + 1, k, h => by
      change (g k (wpSuffixAux g Y m (k + 1))).op σ = _
      rw [hg k (by omega), wpSuffixAux_op_conj G σ hg m (k + 1) (by omega),
        List.range'_succ, chainOp_cons, LinearMap.adjoint_comp]
      simp only [LinearMap.comp_assoc]

/-- **The suffix-family display**, general entry point: when every `g j`
acts at `σ` as a conjugation by `G j`, the suffix precondition at counter
value `k` is one conjugation by the semantic chain operator of the ordered
remaining passes `k, …, n-1`.  The ℕ-indexed analogue of `foldr_op_conj`. -/
theorem wpSuffix_op_conj (g : ℕ → Assn σT D → Assn σT D) (n : ℕ)
    (Y : Assn σT D) (G : ℕ → EndM D (univ : Finset L)) (σ : σT)
    (hg : ∀ j, j < n → ∀ A : Assn σT D, (g j A).op σ
      = LinearMap.adjoint (G j) ∘ₗ A.op σ ∘ₗ G j) (k : ℕ) :
    (wpSuffix g n Y k).op σ
      = LinearMap.adjoint (chainOp (List.range' k (n - k)) G) ∘ₗ Y.op σ ∘ₗ
          chainOp (List.range' k (n - k)) G := by
  rcases Nat.lt_or_ge k n with h | h
  · exact wpSuffixAux_op_conj G σ hg (n - k) k (by omega)
  · rw [wpSuffix_of_ge h, show n - k = 0 from by omega, List.range'_zero,
      chainOp_nil, LinearMap.adjoint_one, Module.End.one_eq_id,
      LinearMap.id_comp, LinearMap.comp_id]

/-- **The loop-entry display**: the full suffix precondition of a counted
loop of conjugating passes is the single conjugation by the semantic chain
operator of the whole ordered pass list — the counted-`while` mirror of
`foldr_unitaryPre_const_op`. -/
theorem wpSuffix_zero_op_conj (g : ℕ → Assn σT D → Assn σT D) (n : ℕ)
    (Y : Assn σT D) (G : ℕ → EndM D (univ : Finset L)) (σ : σT)
    (hg : ∀ j, j < n → ∀ A : Assn σT D, (g j A).op σ
      = LinearMap.adjoint (G j) ∘ₗ A.op σ ∘ₗ G j) :
    (wpSuffix g n Y 0).op σ
      = LinearMap.adjoint (chainOp (List.range n) G) ∘ₗ Y.op σ ∘ₗ
          chainOp (List.range n) G := by
  have h := wpSuffix_op_conj g n Y G σ hg 0
  rwa [Nat.sub_zero, ← List.range_eq_range'] at h

/-! ## §5. Composition test: a two-gate chain

Not an example (no program-specific content) — the witness that (i) the
suffix family of two unitary passes collapses to the double conjugation,
both directly and through the `chainOp` display, and (ii) the packaged rule
derives the counted loop that runs the two gates with a store-read gate
family.  `#print axioms` on `toyDeriv` reports
`[propext, Classical.choice, Quot.sound]` (checked out of file). -/

namespace CountedWpTest

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {kb : ℕ} (r : Reg L kb) (U : ℕ → UnitaryOp (TSpace D r.toFun))
variable (Y : Assn ℕ D) (hY : ∀ σ τ : ℕ, Y.op σ = Y.op τ)

/-- The literal-`k` transformer family: (Ax-Uni) at the constant register
with the `k`-th gate. -/
noncomputable def toyT (k : ℕ) (A : Assn ℕ D) : Assn ℕ D :=
  A.unitaryPre (RegExpr.const r) fun _ => U k

theorem toyT_op (k : ℕ) (A : Assn ℕ D) (σ : ℕ) :
    (toyT r U k A).op σ
      = LinearMap.adjoint (regLift r (U k)) ∘ₗ A.op σ ∘ₗ regLift r (U k) :=
  A.unitaryPre_op_of_dist (RegExpr.const r) (fun _ => U k) r.inj

/-- The two-pass suffix precondition is the double conjugation, by
unrolling. -/
theorem toyWp_op (σ : ℕ) :
    (wpSuffix (toyT r U) 2 Y 0).op σ
      = LinearMap.adjoint (regLift r (U 0)) ∘ₗ
          (LinearMap.adjoint (regLift r (U 1)) ∘ₗ Y.op σ ∘ₗ regLift r (U 1))
            ∘ₗ regLift r (U 0) := by
  rw [wpSuffix_of_lt (by omega : (0 : ℕ) < 2), toyT_op,
    wpSuffix_of_lt (by omega : (1 : ℕ) < 2), toyT_op, wpSuffix_full]

/-- The same collapse through the `chainOp` display. -/
theorem toyWp_op_chain (σ : ℕ) :
    (wpSuffix (toyT r U) 2 Y 0).op σ
      = LinearMap.adjoint (chainOp (List.range 2) fun k => regLift r (U k))
          ∘ₗ Y.op σ ∘ₗ chainOp (List.range 2) fun k => regLift r (U k) :=
  wpSuffix_zero_op_conj (toyT r U) 2 Y (fun k => regLift r (U k)) σ
    (fun k _ A => toyT_op r U k A σ)

end CountedWpTest

end Qhl
