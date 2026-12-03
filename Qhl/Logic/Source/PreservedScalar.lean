import Qhl.Logic.Source.TensorFrame
import Qhl.Logic.Source.BasicDerived
import Qhl.Logic.StateApproximation

/-! # Affine source contracts with a preserved scalar

The two scalar Kraus operators have empty quantum support. Syntactic
preservation of their coefficients supplies the genuine frame premise of
the existing Accum2 constructor. Both children are total quantum predicates,
including at coefficients zero and one.
-/

namespace Qhl
open Finset
open scoped ComplexOrder

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

namespace PreservedScalar

/-- The probability accumulated by one continuation step. -/
def gain (p q : ℝ) : ℝ := q + (1 - q) * p

theorem gain_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ gain p q :=
  add_nonneg hq0 (mul_nonneg (sub_nonneg.mpr hq1) hp)

theorem gain_le_one {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) :
    gain p q ≤ 1 := by
  calc
    q + (1 - q) * p ≤ q + (1 - q) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hq))
    _ = 1 := by ring

omit [∀ i, DecidableEq (D i)] [∀ i, Inhabited (D i)] in
private theorem scalar_sqrt_conj (c : ℝ) (hc : 0 ≤ c)
    (A : EndM D (univ : Finset L)) :
    LinearMap.adjoint ((Real.sqrt c : ℂ) • (1 : EndM D univ)) ∘ₗ A ∘ₗ
      ((Real.sqrt c : ℂ) • (1 : EndM D univ)) = (c : ℂ) • A := by
  rw [← LinearMap.star_eq_adjoint, star_smul, LinearMap.star_eq_adjoint]
  simp only [LinearMap.adjoint_id,
    Complex.star_def, Complex.conj_ofReal, LinearMap.smul_comp,
    LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.id_comp,
    LinearMap.comp_id, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

omit [∀ i, Inhabited (D i)] in
private theorem scalar_frame (P : Prog σT D) (c : σT → ℂ)
    (hp : P.PreservesParameters c) : P.KrausFrame (fun σ => c σ • 1) := by
  have hlocal (σ : σT) (T : Finset L) : DisjointOperator (D := D) (c σ • 1) T := by
    refine ⟨∅, c σ • 1, Finset.disjoint_empty_left _, ?_⟩
    rw [liftF_smul, liftF_one]
  induction P with
  | skip => trivial
  | assign f => intro σ; exact congrArg (fun a : ℂ => a • (1 : EndM D univ)) (hp σ)
  | init S => exact fun σ => hlocal σ _
  | unitary k r U => exact fun σ => hlocal σ _
  | measure m k r M upd =>
    exact ⟨fun σ => hlocal σ _,
      fun i σ => congrArg (fun a : ℂ => a • (1 : EndM D univ)) (hp i σ)⟩
  | seq P Q ihP ihQ | ite b P Q ihP ihQ => exact ⟨ihP hp.1, ihQ hp.2⟩
  | «while» b P ih => exact ih hp

end PreservedScalar

namespace Assn

/-- Add a preserved scalar continuation guarantee to an effect. -/
noncomputable def affineBy (A : Assn σT D) (q : σT → ℝ)
    (hq0 : ∀ σ, 0 ≤ q σ) (hq1 : ∀ σ, q σ ≤ 1) : Assn σT D where
  op σ := (q σ : ℂ) • 1 + ((1 - q σ : ℝ) : ℂ) • A.op σ
  isEffect σ := by
    constructor
    · have hI := real_smul_operator_mono
        (show (0 : EndM D univ) ≤ 1 from isEffect_one.1) (hq0 σ)
      have hA := real_smul_operator_mono (A.isEffect σ).1 (sub_nonneg.mpr (hq1 σ))
      simpa only [smul_zero, zero_add] using add_le_add hI hA
    · have hA : ((1 - q σ : ℝ) : ℂ) • A.op σ ≤
          ((1 - q σ : ℝ) : ℂ) • (1 : EndM D univ) :=
        real_smul_operator_mono (A.isEffect σ).2 (sub_nonneg.mpr (hq1 σ))
      calc
        _ ≤ (q σ : ℂ) • (1 : EndM D univ) +
            ((1 - q σ : ℝ) : ℂ) • (1 : EndM D univ) := add_le_add le_rfl hA
        _ = 1 := by
          rw [← add_smul, ← Complex.ofReal_add]
          simp

@[simp] theorem affineBy_op (A : Assn σT D) (q : σT → ℝ)
    (hq0 : ∀ σ, 0 ≤ q σ) (hq1 : ∀ σ, q σ ≤ 1) (σ : σT) :
    (A.affineBy q hq0 hq1).op σ =
      (q σ : ℂ) • 1 + ((1 - q σ : ℝ) : ℂ) • A.op σ := rfl

/-- For a scalar identity input, the affine effect is its elementary gain. -/
theorem affineBy_scaledBy_one (p q : σT → ℝ)
    (hp0 : ∀ σ, 0 ≤ p σ) (hp1 : ∀ σ, p σ ≤ 1)
    (hq0 : ∀ σ, 0 ≤ q σ) (hq1 : ∀ σ, q σ ≤ 1) :
    ((Assn.one : Assn σT D).scaledBy p hp0 hp1).affineBy q hq0 hq1 =
      Assn.one.scaledBy (fun σ => PreservedScalar.gain (p σ) (q σ))
        (fun σ => PreservedScalar.gain_nonneg (hp0 σ) (hq0 σ) (hq1 σ))
        (fun σ => PreservedScalar.gain_le_one (hp1 σ) (hq1 σ)) := by
  ext σ
  simp only [affineBy_op, scaledBy_op, one_op, PreservedScalar.gain,
    Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul]

end Assn

namespace TotDerivable
/-- Scaling by a read-only coefficient is one scalar filter, independent of the program. -/
theorem scaledBy {A B : Assn σT D} {P : Prog σT D} {φ ψ : σT → Prop}
    (h : TotDerivable (CQAssertion.ofAssn A φ) P (CQAssertion.ofAssn B ψ))
    (a : σT → ℝ) (h0 : ∀ s, 0 ≤ a s) (h1 : ∀ s, a s ≤ 1)
    (hp : P.PreservesParameters a) :
    TotDerivable (CQAssertion.ofAssn (A.scaledBy a h0 h1) φ) P
      (CQAssertion.ofAssn (B.scaledBy a h0 h1) ψ) := by
  let K : σT → EndM D univ := fun s => (Real.sqrt (a s) : ℂ) • 1
  have hK (s : σT) : LinearMap.adjoint (K s) ∘ₗ K s ≤ 1 := by
    have he := PreservedScalar.scalar_sqrt_conj (D := D) (a s) (h0 s) 1
    simp only [Module.End.one_eq_id, LinearMap.id_comp] at he
    exact he.trans_le ((Assn.one.scaledBy a h0 h1).isEffect s).2
  apply h.filterSource K hK
    (PreservedScalar.scalar_frame P _ (hp.comp fun x => ((Real.sqrt x : ℝ) : ℂ)))
    (CQAssertion.ofAssn (A.scaledBy a h0 h1) φ)
    (CQAssertion.ofAssn (B.scaledBy a h0 h1) ψ) (fun _ h => h) (fun _ h => h)
  · intro s _
    exact (PreservedScalar.scalar_sqrt_conj (a s) (h0 s) (A.op s)).symm
  · intro s _
    exact (PreservedScalar.scalar_sqrt_conj (a s) (h0 s) (B.op s)).symm



/-- Combine an actual source derivation and an independent identity derivation
with a store-dependent coefficient preserved by the program. The classical
conditions are shared by the two children and retained by the conclusion. -/
theorem affineBy {A B : Assn σT D} {P : Prog σT D} {φ ψ : σT → Prop}
    (h : TotDerivable (CQAssertion.ofAssn A φ) P (CQAssertion.ofAssn B ψ))
    (hI : TotDerivable (CQAssertion.ofAssn Assn.one φ) P
      (CQAssertion.ofAssn Assn.one ψ))
    (q : σT → ℝ) (hq0 : ∀ σ, 0 ≤ q σ) (hq1 : ∀ σ, q σ ≤ 1)
    (hp : P.PreservesParameters q) :
    TotDerivable (CQAssertion.ofAssn (A.affineBy q hq0 hq1) φ) P
      (CQAssertion.ofAssn (B.affineBy q hq0 hq1) ψ) := by
  let c : σT → Bool → ℝ := fun σ b => if b then q σ else 1 - q σ
  have hc : ∀ σ b, 0 ≤ c σ b := by
    intro σ b
    cases b
    · exact sub_nonneg.mpr (hq1 σ)
    · exact hq0 σ
  have hs (σ : σT) : c σ true + c σ false = 1 := by
    change q σ + (1 - q σ) = 1
    ring
  let K : σT → Bool → EndM D univ := fun σ b => (Real.sqrt (c σ b) : ℂ) • 1
  have hK : ∀ σ, ∑ b, LinearMap.adjoint (K σ b) ∘ₗ K σ b = 1 := by
    intro σ
    have he (b : Bool) : LinearMap.adjoint (K σ b) ∘ₗ K σ b =
        (c σ b : ℂ) • (1 : EndM D univ) := by
      simpa only [K, Module.End.one_eq_id, LinearMap.id_comp] using
        PreservedScalar.scalar_sqrt_conj (D := D) (c σ b) (hc σ b) 1
    simp only [Fintype.sum_bool, he, ← add_smul, ← Complex.ofReal_add, hs,
      Complex.ofReal_one, one_smul]
  have hf : ∀ b, P.KrausFrame (fun σ => K σ b) := by
    intro b
    exact PreservedScalar.scalar_frame P _
      (hp.comp fun x => ((Real.sqrt (if b then x else 1 - x) : ℝ) : ℂ))
  let As : Bool → CQAssertion σT D := fun b =>
    CQAssertion.ofAssn (if b then Assn.one else A) φ
  let Bs : Bool → CQAssertion σT D := fun b =>
    CQAssertion.ofAssn (if b then Assn.one else B) ψ
  have hd := TotDerivable.accum2 φ ψ As Bs K hK P hf
    (fun _ _ _ => True.intro) (fun b => by
      cases b
      · exact h
      · exact hI)
  refine .conseq ?_ hd ?_
  · constructor
    · exact fun _ hσ => hσ
    · intro σ _
      refine ⟨by simp [CQAssertion.ofAssn, CQAssertion.kraus, As], ?_⟩
      intro _
      apply le_of_eq
      change (A.affineBy q hq0 hq1).op σ =
        ∑ b, LinearMap.adjoint (K σ b) ∘ₗ (As b).quantum.op σ ∘ₗ K σ b
      simp only [K, PreservedScalar.scalar_sqrt_conj _ (hc σ _), Fintype.sum_bool]
      rfl
  · constructor
    · exact fun _ hσ => hσ
    · intro σ _
      refine ⟨by simp [CQAssertion.ofAssn, CQAssertion.kraus, Bs], ?_⟩
      intro _
      apply le_of_eq
      change (∑ b, LinearMap.adjoint (K σ b) ∘ₗ (Bs b).quantum.op σ ∘ₗ K σ b) =
        (B.affineBy q hq0 hq1).op σ
      simp only [K, PreservedScalar.scalar_sqrt_conj _ (hc σ _), Fintype.sum_bool]
      rfl

/-- From `p I → S` and independent `I → I`, derive
`[q + (1-q)p] I → q I + (1-q)S`. Only `q` must be preserved;
the input lower bound `p` may itself depend on the entry store. -/
theorem scalarContinuation {S : Assn σT D} {P : Prog σT D} {φ ψ : σT → Prop}
    (p : σT → ℝ) (hp0 : ∀ σ, 0 ≤ p σ) (hp1 : ∀ σ, p σ ≤ 1)
    (h : TotDerivable
      (CQAssertion.ofAssn (Assn.one.scaledBy p hp0 hp1) φ) P
      (CQAssertion.ofAssn S ψ))
    (hI : TotDerivable (CQAssertion.ofAssn Assn.one φ) P
      (CQAssertion.ofAssn Assn.one ψ))
    (q : σT → ℝ) (hq0 : ∀ σ, 0 ≤ q σ) (hq1 : ∀ σ, q σ ≤ 1)
    (hp : P.PreservesParameters q) :
    TotDerivable
      (CQAssertion.ofAssn
        (Assn.one.scaledBy (fun σ => PreservedScalar.gain (p σ) (q σ))
          (fun σ => PreservedScalar.gain_nonneg (hp0 σ) (hq0 σ) (hq1 σ))
          (fun σ => PreservedScalar.gain_le_one (hp1 σ) (hq1 σ))) φ) P
      (CQAssertion.ofAssn (S.affineBy q hq0 hq1) ψ) := by
  simpa only [Assn.affineBy_scaledBy_one] using h.affineBy hI q hq0 hq1 hp

end TotDerivable
end Qhl

#print axioms Qhl.TotDerivable.affineBy
#print axioms Qhl.TotDerivable.scalarContinuation
