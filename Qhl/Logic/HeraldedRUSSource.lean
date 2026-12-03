import Qhl.Logic.HeraldedRUSFormulas
import Qhl.Logic.Syntax.RetryBody
import Qhl.Logic.Syntax.Reindex
import Qhl.Logic.Syntax.AssertionControl
import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.Source.Rules
import Qhl.Program.FrameParameters

/-! # Bounded RUS using derived selected-outcome measurement

The loop body preserves its invariant and decreases its rank on a store with a
fresh frozen integer coordinate. Independent identity contracts remain available.
The quantitative invariant selects only success on the final attempt: the omitted
failure branch has zero quantitative effect, not zero physical probability.
-/

namespace Qhl.HeraldedRUS

open Qhl TwoQubits Finset Syntax
open scoped ComplexInnerProductSpace ComplexOrder

/-- The measured Boolean cell, read as a two-element outcome type. -/
def outcomeVariable : SourceVariable Store (Fin 2) where
  get σ := finTwoEquiv.symm σ.1
  set := updM
  get_set i σ := finTwoEquiv.symm_apply_apply i
  set_get σ := by simp [updM]
  set_set i j σ := rfl

/-- Source backward chain for a selected measurement, followed by counter increment. -/
noncomputable def bodySelectedPre
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (B : CQAssertion Store D) (S : Store → Fin 2 → Bool) : CQAssertion Store D :=
  (((B.subst incK).measureSelectedPreSource rA measA outcomeVariable.set S).unitaryPreSource
    rAT (gateW W)).initPreSource (fun _ => regA.sig)

/-- Selected and complete backward effects agree when every omitted operand is zero. -/
theorem bodySelectedPre_op
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (B : Assn Store D) (ψ : Store → Prop) (S : Store → Fin 2 → Bool) (σ : Store)
    (hz : ∀ i, S σ i ≠ true → B.op (incK (updM i σ)) = 0) :
    (bodySelectedPre W (CQAssertion.ofAssn B ψ) S).quantum.op σ =
      (bodyBackward W B).op σ := by
  classical
  have hm :
      ((CQAssertion.ofAssn B ψ).subst incK |>.measureSelectedPreSource
        rA measA outcomeVariable.set S).quantum.op σ =
      ((B.comp incK).measurePre rA measA updM).op σ := by
    rw [Assn.measurePre_op_of_dist _ _ _ _ (distA σ)]
    dsimp only [CQAssertion.measureSelectedPreSource]
    rw [dif_pos (distA σ)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : S σ i = true
    · simp only [hi, if_true]
      rfl
    · rw [if_neg hi, Assn.comp_op, hz i hi]
  change (((((CQAssertion.ofAssn B ψ).subst incK).measureSelectedPreSource
    rA measA outcomeVariable.set S).quantum.unitaryPre rAT (gateW W)).initPre
      (fun _ => regA.sig)).op σ = _
  simp only [bodyBackward, Assn.initPre_op,
    Assn.unitaryPre_op_of_dist _ _ _ (distAT σ), hm]

/-- One attempt between complete formulas, retaining all outcome domains. -/
theorem bodyFormula
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (A B : AssertionFormula Store D)
    (hA : ∀ s, A.quantum.Defined s) (hB : ∀ s, B.quantum.Defined s)
    (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (outcomeVariable.set i σ) = S σ)
    (hc : ∀ σ, A.classical.eval σ → ∀ i, S σ i = true → B.classical.eval (incK (updM i σ)))
    (hz : ∀ σ, A.classical.eval σ → ∀ i, S σ i ≠ true → B.ambient.quantum.eval (incK (updM i σ)) = 0)
    (hq : ∀ σ, A.classical.eval σ → A.ambient.quantum.eval σ ≤ (bodyPreFormula W B.ambient.quantum).eval σ) :
    TotDerivable A.toSource (heraldBody W) B.toSource := by
  have hd := QuantumPredicate.retryBody B.ambient.quantum hB B.classical.eval regA
    rAT (gateW W) rA measA outcomeVariable incK S hS
  change TotDerivable (bodySelectedPre W B.ambient.toSource S) (heraldBody W) B.ambient.toSource at hd
  rw [AssertionFormula.toSource_ambient B] at hd
  refine .conseq ?_ hd (CQAssertion.entails_refl _)
  refine ⟨hc, ?_⟩
  intro σ hφ
  refine ⟨⟨fun _ => ⟨distAT σ, distA σ, fun _ _ => hB _⟩,
    fun _ => hA _⟩, ?_⟩
  intro _
  change A.toSource.quantum.op σ ≤
    (bodySelectedPre W (CQAssertion.ofAssn B.toSource.quantum B.classical.eval) S).quantum.op σ
  rw [bodySelectedPre_op W B.toSource.quantum _ S σ (by
    intro i hi
    rw [AssertionFormula.toSource_op_of_defined B _ (hB _)]
    exact hz σ hφ i hi), AssertionFormula.toSource_op_of_defined A σ (hA σ),
    ← bodyPreFormula_eval W B.ambient.quantum B.toSource.quantum
      (fun s => (AssertionFormula.toSource_op_of_defined B s (hB s)).symm)]
  exact hq σ hφ

/-- Supplied mathematical effects instantiate the same formula rule. -/
theorem bodySource_ofAssn
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (A B : Assn Store D) (φ ψ : Store → Prop) (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (outcomeVariable.set i σ) = S σ)
    (hc : ∀ σ, φ σ → ∀ i, S σ i = true → ψ (incK (updM i σ)))
    (hz : ∀ σ, φ σ → ∀ i, S σ i ≠ true → B.op (incK (updM i σ)) = 0)
    (hq : ∀ σ, φ σ → A.op σ ≤ (bodyBackward W B).op σ) :
    TotDerivable (CQAssertion.ofAssn A φ) (heraldBody W)
      (CQAssertion.ofAssn B ψ) := by
  let P : AssertionFormula Store D :=
    ⟨.relation "condition" φ (.parameter "store" id), fun _ => univ,
      effectFamilyParameter univ A.op A.isEffect⟩
  let Q : AssertionFormula Store D :=
    ⟨.relation "condition" ψ (.parameter "store" id), fun _ => univ,
      effectFamilyParameter univ B.op B.isEffect⟩
  have hP := defined_effectFamilyParameter univ A.op A.isEffect
  have hQ := defined_effectFamilyParameter univ B.op B.isEffect
  have eP : P.toSource = CQAssertion.ofAssn A φ :=
    QuantumPredicate.toSource_eq_of_eval _ hP A (fun _ => rfl) φ
  have eQ : Q.toSource = CQAssertion.ofAssn B ψ :=
    QuantumPredicate.toSource_eq_of_eval _ hQ B (fun _ => rfl) ψ
  rw [← eP, ← eQ]
  have evalP (s : Store) : P.ambient.quantum.eval s = A.op s := by
    simp only [P, AssertionFormula.ambient, QuantumPredicate.eval,
      eval_effectFamilyParameter, QuantumPredicate.liftF_self]
  have evalQ (s : Store) : Q.ambient.quantum.eval s = B.op s := by
    simp only [Q, AssertionFormula.ambient, QuantumPredicate.eval,
      eval_effectFamilyParameter, QuantumPredicate.liftF_self]
  apply bodyFormula W P Q hP hQ S hS hc
  · intro σ h i hi
    rw [evalQ]
    exact hz σ h i hi
  · intro σ h
    rw [evalP, bodyPreFormula_eval W Q.ambient.quantum B evalQ]
    exact hq σ h

/-- Joint invariant preservation and rank decrease from one complete formula.
The formula determines both endpoints; all outcome domains remain required. -/
theorem bodyJointFormula
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (I : AssertionFormula Store D) (hI : ∀ s, I.quantum.Defined s)
    (N : ℕ) (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (updM i σ) = S σ)
    (hc : ∀ σ, I.classical.eval σ ∧ guard N σ = true → ∀ i,
      S σ i = true → I.classical.eval (incK (updM i σ)))
    (hz : ∀ σ, I.classical.eval σ ∧ guard N σ = true → ∀ i,
      S σ i ≠ true → I.ambient.quantum.eval (incK (updM i σ)) = 0)
    (hq : ∀ σ, I.classical.eval σ ∧ guard N σ = true →
      I.ambient.quantum.eval σ ≤ (bodyPreFormula W I.ambient.quantum).eval σ) :
    TotDerivable (I.ghostPre (guard N) (fun σ => (rank N σ : Int))).toSource
      ((heraldBody W).mapStore (StoreLens.fst (R := Int)))
      (I.ghostPost (fun σ => (rank N σ : Int))).toSource := by
  have hzero (σ : Store) (h : I.classical.eval σ ∧ guard N σ = true)
      (i : Fin 2) (hi : S σ i ≠ true) : I.toSource.quantum.op (incK (updM i σ)) = 0 := by
    rw [AssertionFormula.toSource_op_of_defined I _ (hI _)]
    exact hz σ h i hi
  have hstep (σ : Store) (h : I.classical.eval σ ∧ guard N σ = true) : I.toSource.quantum.op σ ≤ (bodyBackward W I.toSource.quantum).op σ := by
    rw [AssertionFormula.toSource_op_of_defined I σ (hI σ),
      ← bodyPreFormula_eval W I.ambient.quantum I.toSource.quantum
        (fun s => (AssertionFormula.toSource_op_of_defined I s (hI s)).symm)]
    exact hq σ h
  let x : SourceVariable (Store × Int) (Fin 2) :=
    { get := fun p => outcomeVariable.get p.1
      set := fun i p => (updM i p.1, p.2)
      get_set := fun i p => outcomeVariable.get_set i p.1
      set_get := fun p => by
        change (outcomeVariable.set (outcomeVariable.get p.1) p.1, p.2) = p
        rw [outcomeVariable.set_get]
      set_set := fun _ _ _ => rfl }
  let B := I.ghostPost (fun σ => (rank N σ : Int))
  have hB : ∀ p, B.ambient.quantum.Defined p := fun p =>
    (QuantumPredicate.defined_liftGhost I.quantum p).mpr (hI p.1)
  have hd := QuantumPredicate.retryBody B.ambient.quantum hB B.classical.eval regA
    (fun p => rAT p.1) (fun p => gateW W p.1)
    (fun p => rA p.1) (fun p => measA p.1) x
    (fun p => (incK p.1, p.2)) (fun p => S p.1) (fun i p => hS i p.1)
  change TotDerivable
    (((((B.ambient.toSource).subst (fun p => (incK p.1, p.2))).measureSelectedPreSource
      (fun p => rA p.1) (fun p => measA p.1) x.set (fun p => S p.1)).unitaryPreSource
      (fun p => rAT p.1) (fun p => gateW W p.1)).initPreSource (fun _ => regA.sig))
    _ B.ambient.toSource at hd
  rw [AssertionFormula.toSource_ambient B] at hd
  dsimp only [B] at hd
  rw [AssertionFormula.toSource_ghostPost] at hd
  rw [AssertionFormula.toSource_ghostPre, AssertionFormula.toSource_ghostPost]
  refine .conseq ?_ hd (CQAssertion.entails_refl _)
  constructor
  · intro p h i hi
    refine ⟨hc p.1 ⟨h.1, h.2.1⟩ i hi, ?_⟩
    have hk : p.1.2 < N := by
      by_contra hn
      have hg := h.2.1
      simp [guard, hn] at hg
    have hr : (↑(N - p.1.2) : Int) = p.2 := h.2.2
    change (↑(N - (p.1.2 + 1)) : Int) < p.2
    omega
  · intro p h
    refine ⟨⟨fun _ => ⟨distAT p.1, distA p.1, fun _ _ => hI _⟩,
      fun _ => hI _⟩, ?_⟩
    intro _
    refine (hstep p.1 ⟨h.1, h.2.1⟩).trans_eq ?_
    have he := bodySelectedPre_op W I.toSource.quantum (fun _ => True) S p.1
      (hzero p.1 ⟨h.1, h.2.1⟩)
    simpa only [bodySelectedPre, CQAssertion.ofAssn, CQAssertion.mergedGhostPost,
      CQAssertion.withGhost, CQAssertion.withClassical, CQAssertion.subst,
      CQAssertion.initPreSource, CQAssertion.unitaryPreSource,
      CQAssertion.measureSelectedPreSource, Assn.comp, Assn.initPre, Assn.unitaryPre,
      outcomeVariable, x] using he.symm

/-- Arbitrary supplied effects enter the canonical formula rule as mathematical leaves. -/
theorem bodyJointSource_ofAssn
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (A : Assn Store D) (N : ℕ) (φ : Store → Prop) (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (updM i σ) = S σ)
    (hc : ∀ σ, φ σ ∧ guard N σ = true → ∀ i, S σ i = true → φ (incK (updM i σ)))
    (hz : ∀ σ, φ σ ∧ guard N σ = true → ∀ i, S σ i ≠ true →
      A.op (incK (updM i σ)) = 0)
    (hq : ∀ σ, φ σ ∧ guard N σ = true → A.op σ ≤ (bodyBackward W A).op σ) :
    TotDerivable
      ((CQAssertion.ofAssn A φ).mergedGhostPre (guard N) (fun σ => (rank N σ : Int)))
      ((heraldBody W).mapStore (StoreLens.fst (R := Int)))
      ((CQAssertion.ofAssn A φ).mergedGhostPost (fun σ => (rank N σ : Int))) := by
  let I : AssertionFormula Store D :=
    ⟨.relation "condition" φ (.parameter "store" id), fun _ => univ,
      effectFamilyParameter univ A.op A.isEffect⟩
  have he : I.toSource = CQAssertion.ofAssn A φ :=
    QuantumPredicate.toSource_eq_of_eval _ (defined_effectFamilyParameter _ _ _) A
      (fun _ => rfl) φ
  have evalI (s : Store) : I.ambient.quantum.eval s = A.op s := by
    simp only [I, AssertionFormula.ambient, QuantumPredicate.eval_extend,
      eval_effectFamilyParameter, QuantumPredicate.liftF_self] <;> rfl
  have h := bodyJointFormula W I (defined_effectFamilyParameter _ _ _) N S hS hc
    (fun σ h i hi => by rw [evalI]; exact hz σ h i hi)
    (fun σ h => by rw [evalI, bodyPreFormula_eval W I.ambient.quantum A evalI]; exact hq σ h)
  simpa only [AssertionFormula.toSource_ghostPre, AssertionFormula.toSource_ghostPost, he] using h

/-- The independent identity-predicate rank premise uses every measurement outcome. -/
theorem bodyIdentityRankSource
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (N : ℕ)
    (φ : Store → Prop) (z : ℤ) :
    TotDerivable
      (CQAssertion.identity (D := D)
        (fun σ => φ σ ∧ guard N σ = true ∧ (rank N σ : ℤ) = z))
      (heraldBody W)
      (CQAssertion.identity (D := D) (fun σ => (rank N σ : ℤ) < z)) := by
  apply bodySource_ofAssn W Assn.one Assn.one _ _ (fun _ _ => true)
    (fun _ _ => rfl)
  · intro σ h i _
    have hk : σ.2 < N := by
      by_contra hn
      simp [guard, hn] at h
    change (↑(N - (σ.2 + 1)) : ℤ) < z
    have hr : (↑(N - σ.2) : ℤ) = z := h.2.2
    omega
  · intro σ _ i hi
    exact (hi rfl).elim
  · intro σ _
    rw [bodyBackward_one]

/-- The closed state invariant, with explicit outcome selection and tensor state. -/
noncomputable abbrev sourceInvariantSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢) :
    AssertionFormula Store D :=
  ⟨.truth, fun _ => univ, invariantFormula V ψ Prod.fst⟩

theorem sourceInvariantSyntax_ambient_eval (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (hψ : ‖ψ‖ = 1) (s : Store) :
    (sourceInvariantSyntax V ψ).ambient.quantum.eval s = (Jher V ψ hψ).op s := by
  rw [AssertionFormula.eval_ambient]
  simp only [sourceInvariantSyntax,
    QuantumPredicate.liftF_self, invariantFormula_eval, Jher_op]
  rfl

/-- Semantic export of the canonical closed invariant. -/
noncomputable def sourceInvariant (V : UnitaryOp 𝕢) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (sourceInvariantSyntax V ψ).toSource

theorem sourceInvariantSyntax_toSource (V : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1) :
    (sourceInvariantSyntax V ψ).toSource = CQAssertion.ofAssn (Jher V ψ hψ) (fun _ => True) :=
  QuantumPredicate.toSource_eq_of_eval _ (invariantFormula_defined V ψ hψ _)
    (Jher V ψ hψ) (fun s => by rw [invariantFormula_eval]; rfl) _

noncomputable abbrev preSyntax (ψ : 𝕢) : AssertionFormula Store D :=
  ⟨.truth, fun _ => univ, .dataState (fun _ => ψ)⟩

noncomputable abbrev preQSyntax (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1) (N : ℕ) :
    AssertionFormula Store D :=
  ⟨.truth, fun _ => univ, probabilityFormula ψ b hb (fun _ => N)⟩

noncomputable abbrev successSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢) : AssertionFormula Store D :=
  ⟨.relation "Bool.false" (· = false) (.parameter "outcome" Prod.fst),
    fun _ => univ, successFormula V ψ⟩

theorem preSyntax_toSource (ψ : 𝕢) (hψ : ‖ψ‖ = 1) :
    (preSyntax ψ).toSource = CQAssertion.ofAssn (heraldPre ψ hψ) (fun _ => True) :=
  QuantumPredicate.toSource_eq_of_eval _ (QuantumPredicate.defined_dataState _ (fun _ => hψ))
    _ (fun σ => QuantumPredicate.eval_dataState _ σ) _

theorem preQSyntax_toSource (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1) (hψ : ‖ψ‖ = 1) (N : ℕ) :
    (preQSyntax ψ b hb N).toSource = CQAssertion.ofAssn (heraldPreQ b hb N ψ hψ) (fun _ => True) :=
  QuantumPredicate.toSource_eq_of_eval _ (probabilityFormula_defined ψ hψ b hb _)
    _ (fun σ => probabilityFormula_eval ψ b hb _ σ) _

namespace ClassicalInput

/-- Drop only the rank mask in an existing mathematical body premise. -/
theorem backward_unmask (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (A : Assn HeraldedRUS.Store D) (N : ℕ) (σ : HeraldedRUS.Store)
    (hg : HeraldedRUS.guard N σ = true)
    (hp : ((A.mand (HeraldedRUS.guard N)).mask
      (fun τ => HeraldedRUS.rank N τ = HeraldedRUS.rank N σ)).op σ ≤
      (bodyBackward W (A.mask (fun τ => HeraldedRUS.rank N τ < HeraldedRUS.rank N σ))).op σ) :
    A.op σ ≤ (bodyBackward W A).op σ := by
  have hk : σ.2 < N := by
    by_contra hn
    simp [HeraldedRUS.guard, hn] at hg
  rw [Assn.mask_op_of_pos (φ := fun τ => HeraldedRUS.rank N τ = HeraldedRUS.rank N σ) rfl,
    Assn.mand_op_of_true hg] at hp
  apply hp.trans (le_of_eq ?_)
  apply bodyBackward_op_congr
  intro i
  apply Assn.mask_op_of_pos
  change N - (σ.2 + 1) < N - σ.2
  omega

end ClassicalInput

/-- The independent state premise without the old rule's guard and rank masks. -/
theorem premise_unmasked
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1) (hB : HeraldedBlock W V a b)
    (N : ℕ) (σ : Store) (hg : guard N σ = true) :
    (Jher V ψ₀ hψ₀).op σ ≤ (bodyBackward W (Jher V ψ₀ hψ₀)).op σ :=
  ClassicalInput.backward_unmask W _ N σ hg (premise W V hψ₀ hB N (rank N σ) σ)

/-- The quantitative premise uses the same mask elimination, retaining its effect. -/
theorem premiseQ_unmasked
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) (N : ℕ) (σ : Store) (hg : guard N σ = true) :
    (Jq V ψ₀ b hb hψ₀ N).op σ ≤ (bodyBackward W (Jq V ψ₀ b hb hψ₀ N)).op σ :=
  ClassicalInput.backward_unmask W _ N σ hg (premiseQ W V hb hψ₀ hB N (rank N σ) σ)

/-- Joint preservation and decrease use the all-outcomes source axiom. -/
theorem bodyInvariantSource
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1) (hB : HeraldedBlock W V a b) (N : ℕ) :
    TotDerivable ((sourceInvariantSyntax V ψ₀).ghostPre (guard N) (fun σ => (rank N σ : Int))).toSource
      ((heraldBody W).mapStore (StoreLens.fst (R := Int)))
      ((sourceInvariantSyntax V ψ₀).ghostPost (fun σ => (rank N σ : Int))).toSource := by
  apply bodyJointFormula W (sourceInvariantSyntax V ψ₀) (invariantFormula_defined V ψ₀ hψ₀ _) N (fun _ _ => true) (fun _ _ => rfl)
  · intro σ _ i _
    trivial
  · intro σ _ i hi
    exact (hi rfl).elim
  · intro σ h
    rw [sourceInvariantSyntax_ambient_eval V ψ₀ hψ₀,
      bodyPreFormula_eval W _ _ (sourceInvariantSyntax_ambient_eval V ψ₀ hψ₀)]
    exact premise_unmasked W V hψ₀ hB N σ h.2

/-- First RUS triple, now a genuine source-rule derivation. -/
theorem heraldedRusSourceDeriv
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1) (hB : HeraldedBlock W V a b) (N : ℕ) :
    TotDerivable (preSyntax ψ₀).toSource (heraldProg N W)
      ((sourceInvariantSyntax V ψ₀).loopExit (guard N)).toSource := by
  have hl := (sourceInvariantSyntax V ψ₀).whileLoop (guard N) (fun σ => (rank N σ : ℤ))
    (fun _ _ => Int.natCast_nonneg _) (bodyInvariantSource W V hψ₀ hB N)
  refine .conseqDomain ?_
    (.seq (.assign initM ((sourceInvariantSyntax V ψ₀).toSource.subst initK))
      (.seq (.assign initK _) hl)) (CQAssertion.domainEntails_refl _)
  rw [← AssertionFormula.toSource_subst, ← AssertionFormula.toSource_subst]
  apply AssertionFormula.domainEntails_of_eval
  · intro σ _
    exact ⟨trivial, (QuantumPredicate.defined_subst _ _ _).mpr
      ((QuantumPredicate.defined_subst _ _ _).mpr (invariantFormula_defined V ψ₀ hψ₀ _ _))⟩
  · intro σ _
    simpa only [preSyntax, sourceInvariantSyntax, AssertionFormula.subst,
      QuantumPredicate.eval_subst, QuantumPredicate.liftF_self,
      QuantumPredicate.eval_dataState, invariantFormula_eval, heraldPre,
      Assn.comp_op, Jher_op, Jop, initM, initK, if_true] using pre_le V hψ₀ σ

/-- Classical quantitative invariant: success, or another attempt remains. -/
def successClassical (N : ℕ) (σ : Store) : Prop := σ.1 = false ∨ σ.2 < N

/-- The selected outcomes before increment: success is always included. -/
def successSelector (N : ℕ) (σ : Store) (i : Fin 2) : Bool :=
  decide (σ.2 + 1 < N ∨ i = 0)

noncomputable abbrev sourceInvariantQSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (b : ℂ) (hb : ‖b‖ ≤ 1) (N : ℕ) : AssertionFormula Store D :=
  ⟨.or (.relation "Bool.false" (· = false) (.parameter "outcome" Prod.fst))
    (.relation "Nat.lt" (fun p : ℕ × ℕ => p.1 < p.2)
      (.pair (.parameter "counter" Prod.snd) (.literal N))), fun _ => univ,
    invariantQFormula V ψ b hb Prod.fst (fun s => N - s.2)⟩

theorem sourceInvariantQSyntax_ambient_eval (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (b : ℂ) (hb : ‖b‖ ≤ 1) (hψ : ‖ψ‖ = 1) (N : ℕ) (s : Store) :
    (sourceInvariantQSyntax V ψ b hb N).ambient.quantum.eval s =
      (Jq V ψ b hb hψ N).op s := by
  rw [AssertionFormula.eval_ambient]
  simp only [sourceInvariantQSyntax,
    QuantumPredicate.liftF_self, invariantQFormula_eval, Jq_op, JqOp, Nat.sub_zero]

noncomputable def sourceInvariantQ (V : UnitaryOp 𝕢) (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (_hψ : ‖ψ‖ = 1) (N : ℕ) := (sourceInvariantQSyntax V ψ b hb N).toSource

theorem sourceInvariantQSyntax_toSource (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (b : ℂ) (hb : ‖b‖ ≤ 1) (hψ : ‖ψ‖ = 1) (N : ℕ) :
    (sourceInvariantQSyntax V ψ b hb N).toSource = CQAssertion.ofAssn (Jq V ψ b hb hψ N) (successClassical N) :=
  QuantumPredicate.toSource_eq_of_eval _ (invariantQFormula_defined V ψ hψ b hb _ _)
    (Jq V ψ b hb hψ N)
    (fun s => by rw [invariantQFormula_eval]; simp only [Jq_op, JqOp, Nat.sub_zero]) _

/-- The selector omits only an exhausted failure branch, whose effect is zero. -/
theorem successSelector_zero (V : UnitaryOp 𝕢) (ψ₀ : 𝕢) (b : ℂ)
    (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1) (N : ℕ) (σ : Store) (i : Fin 2)
    (hi : successSelector N σ i ≠ true) :
    (Jq V ψ₀ b hb hψ₀ N).op (incK (updM i σ)) = 0 := by
  have hs : ¬ (σ.2 + 1 < N ∨ i = 0) := by simpa [successSelector] using hi
  have hi1 : i = 1 := by omega
  have hn : N - (σ.2 + 1) = 0 := by omega
  subst i
  rw [Jq_op, JqOp_true V (show (incK (updM 1 σ)).1 = true from rfl)]
  change (↑(succFloor b (N - (σ.2 + 1))) : ℂ) • _ = 0
  rw [hn, succFloor_zero, Complex.ofReal_zero, zero_smul]

/-- Joint quantitative preservation and decrease select success alone at the final attempt. -/
theorem bodyInvariantSourceQ
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) (N : ℕ) :
    TotDerivable ((sourceInvariantQSyntax V ψ₀ b hb N).ghostPre (guard N) (fun σ => (rank N σ : Int))).toSource
      ((heraldBody W).mapStore (StoreLens.fst (R := Int)))
      ((sourceInvariantQSyntax V ψ₀ b hb N).ghostPost (fun σ => (rank N σ : Int))).toSource := by
  apply bodyJointFormula W (sourceInvariantQSyntax V ψ₀ b hb N) (invariantQFormula_defined V ψ₀ hψ₀ b hb _ _) N (successSelector N) (fun _ _ => rfl)
  · intro σ _ i hi
    have hs : σ.2 + 1 < N ∨ i = 0 := by simpa [successSelector] using hi
    rcases hs with hk | rfl
    · exact Or.inr hk
    · exact Or.inl rfl
  · intro σ _ i hi
    rw [sourceInvariantQSyntax_ambient_eval V ψ₀ b hb hψ₀]
    exact successSelector_zero V ψ₀ b hb hψ₀ N σ i hi
  · intro σ h
    rw [sourceInvariantQSyntax_ambient_eval V ψ₀ b hb hψ₀,
      bodyPreFormula_eval W _ _ (sourceInvariantQSyntax_ambient_eval V ψ₀ b hb hψ₀ N)]
    exact premiseQ_unmasked W V hb hψ₀ hB N σ h.2

/-- Semantic export of the canonical success contract. -/
noncomputable def sourceSuccessPost (V : UnitaryOp 𝕢) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (successSyntax V ψ).toSource

theorem successSyntax_toSource (V : UnitaryOp 𝕢) (ψ : 𝕢) (hψ : ‖ψ‖ = 1) :
    (successSyntax V ψ).toSource = CQAssertion.ofAssn
      ⟨fun _ => outerLM (gv q0 ((V : 𝕢 →ₗ[ℂ] 𝕢) ψ))
          (gv q0 ((V : 𝕢 →ₗ[ℂ] 𝕢) ψ)),
        fun _ => isEffect_outerLM_self (norm_gv_w V hψ)⟩ (fun σ => σ.1 = false) :=
  QuantumPredicate.toSource_eq_of_eval _ (successFormula_defined V ψ hψ)
    _ (successFormula_eval V ψ) _

/-- Second RUS triple for a positive retry cap, using classical exit consequence. -/
theorem heraldedRusSuccessSourceDeriv
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
    {a b : ℂ} {ψ₀ : 𝕢} (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) (N : ℕ) (hN : 0 < N) :
    TotDerivable (preQSyntax ψ₀ b hb N).toSource
      (heraldProg N W) (successSyntax V ψ₀).toSource := by
  have hl := (sourceInvariantQSyntax V ψ₀ b hb N).whileLoop (guard N)
    (fun σ => (rank N σ : ℤ)) (fun _ _ => Int.natCast_nonneg _)
    (bodyInvariantSourceQ W V hb hψ₀ hB N)
  refine .conseqDomain ?_
    (.seq (.assign initM ((sourceInvariantQSyntax V ψ₀ b hb N).toSource.subst initK))
      (.seq (.assign initK _) hl)) ?_
  · rw [← AssertionFormula.toSource_subst, ← AssertionFormula.toSource_subst]
    apply AssertionFormula.domainEntails_of_eval
    · intro σ _
      exact ⟨Or.inr hN, (QuantumPredicate.defined_subst _ _ _).mpr
        ((QuantumPredicate.defined_subst _ _ _).mpr (invariantQFormula_defined V ψ₀ hψ₀ b hb _ _ _))⟩
    · intro σ _
      simpa only [preQSyntax, sourceInvariantQSyntax, AssertionFormula.subst,
        QuantumPredicate.eval_subst, QuantumPredicate.liftF_self,
        probabilityFormula_eval, invariantQFormula_eval, heraldPreQ_op,
        Assn.comp_op, Jq_op, JqOp, Nat.sub_zero, initM, initK, if_true] using preQ_le V hb hψ₀ N σ
  · apply AssertionFormula.domainEntails_of_eval
    · intro σ h
      refine ⟨?_, successFormula_defined V ψ₀ hψ₀ σ⟩
      change σ.1 = false
      have hh : (σ.1 = false ∨ σ.2 < N) ∧ ¬ guard N σ = true := h.1
      rcases hh.1 with hm | hk
      · exact hm
      · cases hm : σ.1 with
        | false => rfl
        | true => exact False.elim (hh.2 (by simp [guard, hm, hk]))
    · intro σ h
      have hm : σ.1 = false := by
        have hh : (σ.1 = false ∨ σ.2 < N) ∧ ¬ guard N σ = true := h.1
        rcases hh.1 with hm | hk
        · exact hm
        · cases hm : σ.1 with
          | false => rfl
          | true => exact False.elim (hh.2 (by simp [guard, hm, hk]))
      simp only [AssertionFormula.loopExit, AssertionFormula.andClassical,
        AssertionFormula.withClassical, sourceInvariantQSyntax, successSyntax,
        QuantumPredicate.liftF_self, invariantQFormula_eval, successFormula_eval,
        JqOp, hm, Bool.false_eq_true, if_false, le_refl]

/-! ## Read-only classical retry bound

The historical fixed-bound exports above remain available, including their zero
bound cases. Here the input bound is a cell of the store, and the rank is integer
subtraction; its nonnegativity follows from the explicit counter bound.
-/
namespace ClassicalInput

/-- `(N, m, k)`: retry bound, Boolean outcome, and natural counter. -/
abbrev Store := ℕ × HeraldedRUS.Store

def guard (σ : Store) : Bool := HeraldedRUS.guard σ.1 σ.2
def rank (σ : Store) : ℤ := (σ.1 : ℤ) - σ.2.2
def initM (σ : Store) : Store := (σ.1, HeraldedRUS.initM σ.2)
def initK (σ : Store) : Store := (σ.1, HeraldedRUS.initK σ.2)
def updM (i : Fin 2) (σ : Store) : Store := (σ.1, HeraldedRUS.updM i σ.2)
def incK (σ : Store) : Store := (σ.1, HeraldedRUS.incK σ.2)
abbrev rA : RegExpr Store L 1 := fun σ => HeraldedRUS.rA σ.2
abbrev rAT : RegExpr Store L 2 := fun σ => HeraldedRUS.rAT σ.2
noncomputable def measA := fun σ : Store => HeraldedRUS.measA σ.2
noncomputable def gateW (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) :=
  fun σ : Store => HeraldedRUS.gateW W σ.2

noncomputable def body (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) : Prog Store D :=
  .seq (.init fun _ => regA.sig) (.seq (.unitary 2 rAT (gateW W))
    (.seq (.measure 2 1 rA measA updM) (.assign incK)))

/-- The program reads N from its input store and never assigns to it. -/
noncomputable def prog (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) : Prog Store D :=
  .seq (.assign initM) (.seq (.assign initK) (.while guard (body W)))

theorem preserves_bound (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) :
    (prog W).PreservesParameters Prod.fst := by
  exact ⟨fun _ => rfl, fun _ => rfl, trivial, trivial, (fun _ _ => rfl), fun _ => rfl⟩

/-- Evaluate an existing effect family at the stored bound. -/
noncomputable def effect (A : ℕ → Assn HeraldedRUS.Store D) : Assn Store D where
  op σ := (A σ.1).op σ.2
  isEffect σ := (A σ.1).isEffect σ.2

def outcomeVariable : SourceVariable Store (Fin 2) where
  get σ := finTwoEquiv.symm σ.2.1
  set := updM
  get_set i σ := finTwoEquiv.symm_apply_apply i
  set_get σ := by simp [updM, HeraldedRUS.updM]
  set_set i j σ := rfl

noncomputable def selectedPre
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (B : CQAssertion Store D) (S : Store → Fin 2 → Bool) : CQAssertion Store D :=
  (((B.subst incK).measureSelectedPreSource rA measA outcomeVariable.set S).unitaryPreSource
    rAT (gateW W)).initPreSource (fun _ => regA.sig)

/-- Source body proof on the enlarged store. All operands are defined; selected
measurement is derived from all-outcome measurement and Rule-Mask. Only the
pointwise backward operator from the fixed-bound development is reused. -/
theorem bodySource
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (A B : ℕ → Assn HeraldedRUS.Store D) (φ ψ : Store → Prop)
    (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (updM i σ) = S σ)
    (hc : ∀ σ, φ σ → ∀ i, S σ i = true → ψ (incK (updM i σ)))
    (hz : ∀ σ, φ σ → ∀ i, S σ i ≠ true →
      (B σ.1).op (HeraldedRUS.incK (HeraldedRUS.updM i σ.2)) = 0)
    (hq : ∀ σ, φ σ → (A σ.1).op σ.2 ≤ (bodyBackward W (B σ.1)).op σ.2) :
    TotDerivable (CQAssertion.ofAssn (effect A) φ) (body W)
      (CQAssertion.ofAssn (effect B) ψ) := by
  have hd : TotDerivable (selectedPre W (CQAssertion.ofAssn (effect B) ψ) S)
      (body W) (CQAssertion.ofAssn (effect B) ψ) := by
    refine .seq (.initProg _ _) (.seq (.unitary _ _ _) (.seq ?_ (.assign incK _)))
    exact .conseq (CQAssertion.entails_refl _)
      (.measureSelected rA measA outcomeVariable S _ hS (fun _ _ _ _ => trivial))
      ⟨fun _ h => h.1, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩
  refine .conseq ?_ hd (CQAssertion.entails_refl _)
  refine ⟨hc, ?_⟩
  intro σ hφ
  refine ⟨⟨fun _ => ⟨distAT σ.2, distA σ.2, fun _ _ => trivial⟩,
    fun _ => trivial⟩, ?_⟩
  intro _
  have hm :
      (((CQAssertion.ofAssn (effect B) ψ).subst incK).measureSelectedPreSource
        rA measA outcomeVariable.set S).quantum.op σ =
      (((B σ.1).comp HeraldedRUS.incK).measurePre HeraldedRUS.rA
        HeraldedRUS.measA HeraldedRUS.updM).op σ.2 := by
    rw [Assn.measurePre_op_of_dist _ _ _ _ (distA σ.2)]
    dsimp only [CQAssertion.measureSelectedPreSource]
    rw [dif_pos (distA σ.2)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : S σ i = true
    · simp only [hi, if_true]
      rfl
    · rw [if_neg hi, Assn.comp_op, hz σ hφ i hi]
      rfl
  have he : (selectedPre W (CQAssertion.ofAssn (effect B) ψ) S).quantum.op σ =
      (bodyBackward W (B σ.1)).op σ.2 := by
    change (((((CQAssertion.ofAssn (effect B) ψ).subst incK).measureSelectedPreSource
      rA measA outcomeVariable.set S).quantum.unitaryPre rAT (gateW W)).initPre
        (fun _ => regA.sig)).op σ = _
    simp only [bodyBackward, Assn.initPre_op,
      Assn.unitaryPre_op_of_dist _ _ _ (show Function.Injective (rAT σ) from regAT.inj),
      Assn.unitaryPre_op_of_dist _ _ _ (distAT σ.2), hm]
    rfl
  rw [he]
  exact hq σ hφ

/-- Restrict the interpreted invariant to one immutable input bound. -/
noncomputable def atBound (I : AssertionFormula Store D) (N : ℕ) :
    Assn HeraldedRUS.Store D where
  op σ := I.toSource.quantum.op (N, σ)
  isEffect σ := I.toSource.quantum.isEffect (N, σ)

/-- Joint invariant preservation and rank decrease from one complete formula.
The formula determines both endpoints; all outcome domains remain required. -/
theorem bodyJointFormula
    (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (I : AssertionFormula Store D) (hI : ∀ s, I.quantum.Defined s) (S : Store → Fin 2 → Bool)
    (hS : ∀ i σ, S (updM i σ) = S σ)
    (hc : ∀ σ, I.classical.eval σ ∧ guard σ = true → ∀ i,
      S σ i = true → I.classical.eval (incK (updM i σ)))
    (hz : ∀ σ, I.classical.eval σ ∧ guard σ = true → ∀ i,
      S σ i ≠ true → I.ambient.quantum.eval (incK (updM i σ)) = 0)
    (hq : ∀ σ, I.classical.eval σ ∧ guard σ = true →
      I.ambient.quantum.eval σ ≤
        (bodyPreFormula W (I.ambient.quantum.pull (fun τ => (σ.1, τ)))).eval σ.2) :
    TotDerivable (I.ghostPre (guard) rank).toSource
      ((body W).mapStore (StoreLens.fst (R := Int)))
      (I.ghostPost rank).toSource := by
  have hzero (σ : Store) (h : I.classical.eval σ ∧ guard σ = true)
      (i : Fin 2) (hi : S σ i ≠ true) :
      I.toSource.quantum.op (incK (updM i σ)) = 0 := by
    rw [AssertionFormula.toSource_op_of_defined I _ (hI _)]
    exact hz σ h i hi
  have hstep (σ : Store) (h : I.classical.eval σ ∧ guard σ = true) :
      I.toSource.quantum.op σ ≤ (bodyBackward W (atBound I σ.1)).op σ.2 := by
    rw [AssertionFormula.toSource_op_of_defined I σ (hI σ),
      ← bodyPreFormula_eval W (I.ambient.quantum.pull (fun τ => (σ.1, τ)))
        (atBound I σ.1) (fun τ =>
          (QuantumPredicate.eval_pull I.ambient.quantum (fun τ => (σ.1, τ)) τ).trans
            (AssertionFormula.toSource_op_of_defined I _ (hI _)).symm)]
    exact hq σ h
  let x : SourceVariable (Store × Int) (Fin 2) :=
    { get := fun p => outcomeVariable.get p.1
      set := fun i p => (updM i p.1, p.2)
      get_set := fun i p => outcomeVariable.get_set i p.1
      set_get := fun p => by
        change (outcomeVariable.set (outcomeVariable.get p.1) p.1, p.2) = p
        rw [outcomeVariable.set_get]
      set_set := fun _ _ _ => rfl }
  let B := I.ghostPost rank
  have hB : ∀ p, B.ambient.quantum.Defined p := fun p =>
    (QuantumPredicate.defined_liftGhost I.quantum p).mpr (hI p.1)
  have hd := QuantumPredicate.retryBody B.ambient.quantum hB B.classical.eval regA
    (fun p => rAT p.1) (fun p => gateW W p.1)
    (fun p => rA p.1) (fun p => measA p.1) x
    (fun p => (incK p.1, p.2)) (fun p => S p.1) (fun i p => hS i p.1)
  change TotDerivable
    (((((B.ambient.toSource).subst (fun p => (incK p.1, p.2))).measureSelectedPreSource
      (fun p => rA p.1) (fun p => measA p.1) x.set (fun p => S p.1)).unitaryPreSource
      (fun p => rAT p.1) (fun p => gateW W p.1)).initPreSource (fun _ => regA.sig))
    _ B.ambient.toSource at hd
  rw [AssertionFormula.toSource_ambient B] at hd
  dsimp only [B] at hd
  rw [AssertionFormula.toSource_ghostPost] at hd
  rw [AssertionFormula.toSource_ghostPre, AssertionFormula.toSource_ghostPost]
  refine .conseq ?_ hd (CQAssertion.entails_refl _)
  constructor
  · intro p h i hi
    refine ⟨hc p.1 ⟨h.1, h.2.1⟩ i hi, ?_⟩
    have hr : (p.1.1 : Int) - p.1.2.2 = p.2 := h.2.2
    change (p.1.1 : Int) - ↑(p.1.2.2 + 1) < p.2
    omega
  · intro p h
    refine ⟨⟨fun _ => ⟨distAT p.1.2, distA p.1.2, fun _ _ => hI _⟩,
      fun _ => hI _⟩, ?_⟩
    intro _
    refine (hstep p.1 ⟨h.1, h.2.1⟩).trans_eq ?_
    have he := bodySelectedPre_op W (atBound I p.1.1) (fun _ => True)
      (fun σ => S (p.1.1, σ)) p.1.2 (hzero p.1 ⟨h.1, h.2.1⟩)
    simpa only [bodySelectedPre, CQAssertion.ofAssn, CQAssertion.mergedGhostPost,
      CQAssertion.withGhost, CQAssertion.withClassical, CQAssertion.subst,
      CQAssertion.initPreSource, CQAssertion.unitaryPreSource,
      CQAssertion.measureSelectedPreSource, Assn.comp, Assn.initPre, Assn.unitaryPre,
      HeraldedRUS.outcomeVariable, atBound, x, incK, updM, rA, rAT, gateW, measA] using he.symm

noncomputable abbrev invariantSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢) :
    AssertionFormula Store D :=
  ⟨.relation "Nat.le" (fun p : ℕ × ℕ => p.1 ≤ p.2)
      (.pair (.parameter "counter" (fun s => s.2.2)) (.parameter "bound" Prod.fst)),
    fun _ => univ, invariantFormula V ψ (fun s => s.2.1)⟩

noncomputable abbrev invariantQSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (b : ℂ) (hb : ‖b‖ ≤ 1) : AssertionFormula Store D :=
  ⟨.and (invariantSyntax V ψ).classical
    (.or (.relation "Bool.false" (· = false) (.parameter "outcome" (fun s => s.2.1)))
      (.relation "Nat.lt" (fun p : ℕ × ℕ => p.1 < p.2)
        (.pair (.parameter "counter" (fun s => s.2.2)) (.parameter "bound" Prod.fst)))),
    fun _ => univ,
    invariantQFormula V ψ b hb (fun s => s.2.1) (fun s => s.1 - s.2.2)⟩

theorem invariantSyntax_ambient_eval (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (hψ : ‖ψ‖ = 1) (s : Store) :
    (invariantSyntax V ψ).ambient.quantum.eval s = (Jher V ψ hψ).op s.2 := by
  rw [AssertionFormula.eval_ambient]
  simp only [invariantSyntax,
    QuantumPredicate.liftF_self, invariantFormula_eval, Jher_op, Jop]

theorem invariantQSyntax_ambient_eval (V : UnitaryOp 𝕢) (ψ : 𝕢)
    (b : ℂ) (hb : ‖b‖ ≤ 1) (hψ : ‖ψ‖ = 1) (s : Store) :
    (invariantQSyntax V ψ b hb).ambient.quantum.eval s =
      (Jq V ψ b hb hψ s.1).op s.2 := by
  rw [AssertionFormula.eval_ambient]
  simp only [invariantQSyntax,
    QuantumPredicate.liftF_self, invariantQFormula_eval, Jq_op, JqOp, Nat.sub_zero]

/-- Compatibility exports derive from the canonical stored-bound formulas. -/
noncomputable def invariant (V : UnitaryOp 𝕢) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (invariantSyntax V ψ).toSource
noncomputable def invariantQ (V : UnitaryOp 𝕢) (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (_hψ : ‖ψ‖ = 1) := (invariantQSyntax V ψ b hb).toSource

/-- Independent identity decrease includes all physical outcomes. -/
theorem identityRank (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (φ : Store → Prop) (z : ℤ) :
    TotDerivable (CQAssertion.identity (D := D)
      (fun σ => φ σ ∧ guard σ = true ∧ rank σ = z)) (body W)
      (CQAssertion.identity (D := D) (fun σ => rank σ < z)) := by
  apply bodySource W (fun _ => Assn.one) (fun _ => Assn.one) _ _ (fun _ _ => true)
    (fun _ _ => rfl)
  · intro σ h i _
    change (σ.1 : ℤ) - ↑(σ.2.2 + 1) < z
    have hr : (σ.1 : ℤ) - σ.2.2 = z := h.2.2
    omega
  · intro σ _ i hi
    exact (hi rfl).elim
  · intro σ _
    rw [bodyBackward_one]


theorem invariantBody (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (V : UnitaryOp 𝕢) {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) :
    TotDerivable ((invariantSyntax V ψ₀).ghostPre guard rank).toSource
      ((body W).mapStore (StoreLens.fst (R := Int)))
      ((invariantSyntax V ψ₀).ghostPost rank).toSource := by
  apply bodyJointFormula W (invariantSyntax V ψ₀)
    (invariantFormula_defined V ψ₀ hψ₀ _) (fun _ _ => true) (fun _ _ => rfl)
  · intro σ h i _
    have hk : σ.2.2 < σ.1 := by
      by_contra hn
      simp [guard, HeraldedRUS.guard, hn] at h
    change σ.2.2 + 1 ≤ σ.1
    omega
  · intro σ _ i hi
    exact (hi rfl).elim
  · intro σ h
    rw [invariantSyntax_ambient_eval V ψ₀ hψ₀,
      bodyPreFormula_eval W _ (Jher V ψ₀ hψ₀) (fun τ =>
        (QuantumPredicate.eval_pull (invariantSyntax V ψ₀).ambient.quantum
          (fun τ => (σ.1, τ)) τ).trans
          (invariantSyntax_ambient_eval V ψ₀ hψ₀ (σ.1, τ)))]
    exact premise_unmasked W V hψ₀ hB σ.1 σ.2 h.2

theorem invariantBodyQ (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (V : UnitaryOp 𝕢) {a b : ℂ} {ψ₀ : 𝕢} (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) :
    TotDerivable ((invariantQSyntax V ψ₀ b hb).ghostPre guard rank).toSource
      ((body W).mapStore (StoreLens.fst (R := Int)))
      ((invariantQSyntax V ψ₀ b hb).ghostPost rank).toSource := by
  apply bodyJointFormula W (invariantQSyntax V ψ₀ b hb)
    (invariantQFormula_defined V ψ₀ hψ₀ b hb _ _)
    (fun σ => successSelector σ.1 σ.2) (fun _ _ => rfl)
  · intro σ h i hi
    have hk : σ.2.2 < σ.1 := by
      by_contra hn
      simp [guard, HeraldedRUS.guard, hn] at h
    refine ⟨by change σ.2.2 + 1 ≤ σ.1; omega, ?_⟩
    have hs : σ.2.2 + 1 < σ.1 ∨ i = 0 := by simpa [successSelector] using hi
    rcases hs with hk | rfl
    · exact Or.inr hk
    · exact Or.inl rfl
  · intro σ _ i hi
    exact (invariantQSyntax_ambient_eval V ψ₀ b hb hψ₀ (incK (updM i σ))).trans
      (successSelector_zero V ψ₀ b hb hψ₀ σ.1 σ.2 i hi)
  · intro σ h
    rw [invariantQSyntax_ambient_eval V ψ₀ b hb hψ₀,
      bodyPreFormula_eval W _ (Jq V ψ₀ b hb hψ₀ σ.1) (fun τ =>
        (QuantumPredicate.eval_pull (invariantQSyntax V ψ₀ b hb).ambient.quantum
          (fun τ => (σ.1, τ)) τ).trans
          (invariantQSyntax_ambient_eval V ψ₀ b hb hψ₀ (σ.1, τ)))]
    exact premiseQ_unmasked W V hb hψ₀ hB σ.1 σ.2 h.2

/-- Public formula endpoints retain the original positive stored bound. -/
noncomputable abbrev preSyntax (ψ : 𝕢) : AssertionFormula Store D :=
  ⟨.relation "Nat.le" (1 ≤ ·) (.parameter "bound" Prod.fst), fun _ => univ,
    .dataState (fun _ => ψ)⟩

noncomputable abbrev postSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢) : AssertionFormula Store D :=
  ⟨.or (.relation "Bool.false" (· = false) (.parameter "outcome" (fun s => s.2.1)))
    (.relation "Nat.le" (fun p : ℕ × ℕ => p.1 ≤ p.2)
      (.pair (.parameter "bound" Prod.fst) (.parameter "counter" (fun s => s.2.2)))),
    fun _ => univ, invariantFormula V ψ (fun s => s.2.1)⟩

noncomputable abbrev preQSyntax (ψ : 𝕢) (b : ℂ) (hb : ‖b‖ ≤ 1) :
    AssertionFormula Store D :=
  ⟨(preSyntax ψ).classical, fun _ => univ, probabilityFormula ψ b hb Prod.fst⟩

noncomputable abbrev postQSyntax (V : UnitaryOp 𝕢) (ψ : 𝕢) : AssertionFormula Store D :=
  ⟨.relation "Bool.false" (· = false) (.parameter "outcome" (fun s => s.2.1)),
    fun _ => univ, successFormula V ψ⟩

/-- Semantic exports are views of the canonical formula contracts. -/
noncomputable def pre (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) := (preSyntax ψ).toSource
noncomputable def post (V : UnitaryOp 𝕢) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (postSyntax V ψ).toSource
noncomputable def preQ (b : ℂ) (hb : ‖b‖ ≤ 1) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (preQSyntax ψ b hb).toSource
noncomputable def postQ (V : UnitaryOp 𝕢) (ψ : 𝕢) (_hψ : ‖ψ‖ = 1) :=
  (postQSyntax V ψ).toSource

/-- Positive stored-bound first triple, with an explicit classical exit disjunction. -/
theorem formulaDeriv (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (V : UnitaryOp 𝕢) {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) :
    TotDerivable (preSyntax ψ₀).toSource (prog W) (postSyntax V ψ₀).toSource := by
  have hl := (invariantSyntax V ψ₀).whileLoop guard rank
    (fun σ h => by dsimp [rank]; exact sub_nonneg.mpr (Int.ofNat_le.mpr h))
    (invariantBody W V hψ₀ hB)
  refine .conseqDomain ?_ (.seq (.assign initM ((invariantSyntax V ψ₀).toSource.subst initK))
    (.seq (.assign initK _) hl)) ?_
  · rw [← AssertionFormula.toSource_subst, ← AssertionFormula.toSource_subst]
    apply AssertionFormula.domainEntails_of_eval
    · intro σ _
      exact ⟨Nat.zero_le _, (QuantumPredicate.defined_subst _ _ _).mpr
        ((QuantumPredicate.defined_subst _ _ _).mpr (invariantFormula_defined V ψ₀ hψ₀ _ _))⟩
    · intro σ _
      simp only [preSyntax, invariantSyntax, AssertionFormula.subst,
        QuantumPredicate.eval_subst, QuantumPredicate.liftF_self,
        QuantumPredicate.eval_dataState, invariantFormula_eval, Jop, initM, initK,
        HeraldedRUS.initM, HeraldedRUS.initK, if_true, le_refl]
  · apply AssertionFormula.domainEntails_of_eval
    · intro σ h
      have hg : ¬ guard σ = true := h.1.2
      refine ⟨?_, invariantFormula_defined V ψ₀ hψ₀ _ σ⟩
      by_cases hm : σ.2.1 = false
      · exact Or.inl hm
      · exact Or.inr (by
          change σ.1 ≤ σ.2.2
          by_contra hn
          have hk : σ.2.2 < σ.1 := by omega
          exact hg (by simp [guard, HeraldedRUS.guard, hk, Bool.eq_true_of_not_eq_false hm]))
    · intro σ _
      exact le_rfl

/-- Quantitative source derivation with stored-bound success coefficient. -/
theorem formulaDerivQ (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool)))
    (V : UnitaryOp 𝕢) {a b : ℂ} {ψ₀ : 𝕢} (hb : ‖b‖ ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hB : HeraldedBlock W V a b) :
    TotDerivable (preQSyntax ψ₀ b hb).toSource (prog W) (postQSyntax V ψ₀).toSource := by
  have hl := (invariantQSyntax V ψ₀ b hb).whileLoop guard rank
    (fun σ h => by dsimp [rank]; exact sub_nonneg.mpr (Int.ofNat_le.mpr h.1))
    (invariantBodyQ W V hb hψ₀ hB)
  have hexit (σ : Store)
      (h : (σ.2.2 ≤ σ.1 ∧ successClassical σ.1 σ.2) ∧ guard σ = false) :
      σ.2.1 = false := by
    rcases h.1.2 with hm | hk
    · exact hm
    · by_contra hm
      simp [guard, HeraldedRUS.guard, hk, Bool.eq_true_of_not_eq_false hm] at h
  refine .conseqDomain ?_ (.seq (.assign initM ((invariantQSyntax V ψ₀ b hb).toSource.subst initK))
    (.seq (.assign initK _) hl)) ?_
  · rw [← AssertionFormula.toSource_subst, ← AssertionFormula.toSource_subst]
    apply AssertionFormula.domainEntails_of_eval
    · intro σ h
      exact ⟨⟨Nat.zero_le _, Or.inr h.1⟩, (QuantumPredicate.defined_subst _ _ _).mpr
        ((QuantumPredicate.defined_subst _ _ _).mpr (invariantQFormula_defined V ψ₀ hψ₀ b hb _ _ _))⟩
    · intro σ _
      simp only [preQSyntax, invariantQSyntax, AssertionFormula.subst,
        QuantumPredicate.eval_subst, QuantumPredicate.liftF_self,
        probabilityFormula_eval, invariantQFormula_eval, JqOp, Nat.sub_zero,
        initM, initK, HeraldedRUS.initM, HeraldedRUS.initK, if_true, le_refl]
  · apply AssertionFormula.domainEntails_of_eval
    · intro σ h
      exact ⟨hexit σ ⟨h.1.1, Bool.eq_false_iff.mpr h.1.2⟩, successFormula_defined V ψ₀ hψ₀ σ⟩
    · intro σ h
      have hm := hexit σ ⟨h.1.1, Bool.eq_false_iff.mpr h.1.2⟩
      simp only [AssertionFormula.loopExit, AssertionFormula.andClassical,
        AssertionFormula.withClassical, invariantQSyntax, postQSyntax,
        QuantumPredicate.liftF_self, invariantQFormula_eval, successFormula_eval,
        JqOp, hm, Bool.false_eq_true, if_false, le_refl]

end ClassicalInput

/-! ## Original effect contracts, including the zero-retry case

The derivation exports now live in the source system. The semantic exports
retain their original effect predicates and quantify over the same inputs.
-/

section OriginalContracts

variable (W : UnitaryOp (EuclideanSpace ℂ (Bool × Bool))) (V : UnitaryOp 𝕢)
  {a b : ℂ} {ψ₀ : 𝕢} (hψ₀ : ‖ψ₀‖ = 1)

/-- Source soundness recovers the original semantic contract for every retry cap. -/
theorem heraldedRusValid (hB : HeraldedBlock W V a b) (N : ℕ) :
    validTot (heraldPre ψ₀ hψ₀) (heraldProg N W)
      ((Jher V ψ₀ hψ₀).mandNot (guard N)) := by
  have hp : ((sourceInvariant V ψ₀ hψ₀).withClassical
      (fun σ => (sourceInvariant V ψ₀ hψ₀).classical σ ∧ guard N σ = false)).toAssn =
      (Jher V ψ₀ hψ₀).mandNot (guard N) := by
    apply Assn.ext
    funext σ
    by_cases hg : guard N σ = false <;>
      simp [sourceInvariant, sourceInvariantSyntax_toSource V ψ₀ hψ₀, CQAssertion.ofAssn, CQAssertion.withClassical,
        CQAssertion.toAssn, Assn.mandNot, Assn.mask, hg] <;> rfl
  have h := heraldedRusSourceDeriv W V hψ₀ hB N
  rw [preSyntax_toSource ψ₀ hψ₀, AssertionFormula.toSource_loopExit,
    sourceInvariantSyntax_toSource V ψ₀ hψ₀] at h
  rw [sourceInvariant, sourceInvariantSyntax_toSource V ψ₀ hψ₀] at hp
  simpa only [CQAssertion.toAssn_ofAssn_true, hp] using h.sound

end OriginalContracts



end Qhl.HeraldedRUS
