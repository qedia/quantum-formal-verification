import Qhl.Logic.Assertion
import Qhl.History.KrausFrame

/-! # Finite positive-operator sums in history expectations -/

namespace Qhl

open Finset
open scoped NNReal ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

omit [∀ i, Inhabited (D i)] in
/-- Trace expectations distribute over an arbitrary finite operator family. -/
theorem expect_finset_sum {ι : Type*} (t : Finset ι)
    (A : ι → σT → EndM D (univ : Finset L)) (s : CQState σT D) :
    expect (fun σ => ∑ i ∈ t, A i σ) s = ∑ i ∈ t, expect (A i) s := by
  induction t using Finset.cons_induction with
  | empty => simp [expect]
  | cons i t hi ih =>
      simp only [Finset.sum_cons]
      simp only [expect, LinearMap.comp_add, map_add, Complex.add_re] at ih ⊢
      rw [ih]

/-- Nonnegative finite expectations distribute through the ENNReal embedding. -/
theorem expectE_finset_sum {ι : Type*} (t : Finset ι)
    (A : ι → σT → EndM D (univ : Finset L))
    (hA : ∀ i ∈ t, ∀ σ, (A i σ).IsPositive) (s : CQState σT D) :
    expectE (fun σ => ∑ i ∈ t, A i σ) s = ∑ i ∈ t, expectE (A i) s := by
  rw [expectE, expect_finset_sum, ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · intro i hi
    exact expect_nonneg (hA i hi) s

/-- The full post-expectation is additive in a finite positive family. -/
theorem PostH_fintype_sum {ι : Type*} [Fintype ι]
    (A : ι → σT → EndM D (univ : Finset L))
    (hA : ∀ i σ, (A i σ).IsPositive) (c : Config σT D) :
    PostH c (fun σ => ∑ i, A i σ) = ∑ i, PostH c (A i) := by
  have hsum : ∀ σ, (∑ i, A i σ).IsPositive :=
    fun σ => LinearMap.isPositive_sum _ (fun i _ => hA i σ)
  rw [PostH_eq_tsum hsum]
  simp_rw [PostH_eq_tsum (hA _)]
  have he : ∀ n, postAtE c n (fun σ => ∑ i, A i σ) = ∑ i, postAtE c n (A i) := by
    intro n
    unfold postAtE
    rw [show expectE (fun σ => ∑ i, A i σ) =
      (fun s => ∑ i, expectE (A i) s) from
        funext fun s => expectE_finset_sum univ A (fun i _ => hA i) s]
    exact dSum_finset_sum univ (fun i => expectE (A i)) c n
  simp_rw [he]
  simpa only [tsum_fintype] using
    (ENNReal.tsum_comm (f := fun n (i : ι) => postAtE c n (A i)))

/-- Finite Kraus expectation decomposition, for arbitrary positive child operators. -/
theorem expectE_kraus_sum {ι : Type*} [Fintype ι]
    (A : ι → σT → EndM D (univ : Finset L))
    (hA : ∀ i σ, (A i σ).IsPositive)
    (K : σT → ι → EndM D (univ : Finset L)) (s : CQState σT D) :
    expectE (fun σ => ∑ i, LinearMap.adjoint (K σ i) ∘ₗ A i σ ∘ₗ K σ i) s =
      ∑ i, expectE (A i) ⟨s.cls, s.q.conj (K s.cls i)⟩ := by
  rw [expectE_finset_sum univ _ (fun i _ σ => (hA i σ).adjoint_conj (K σ i))]
  apply Finset.sum_congr rfl
  intro i _
  unfold expectE
  rw [← expect_conj (A i) (K s.cls i) s.cls s]
  rfl

omit [∀ i, Inhabited (D i)] in
/-- Normalization conserves total mass across the finite family. -/
theorem sum_massE_conj {ι : Type*} [Fintype ι]
    (K : ι → EndM D (univ : Finset L)) (hK : IsQMeasure D K) (ρ : PDensity D) :
    ∑ i, ((ρ.conj (K i)).mass : ℝ≥0∞) = (ρ.mass : ℝ≥0∞) := by
  rw [← ENNReal.ofNNReal_finsetSum, PDensity.sum_mass_conj_of_isQMeasure hK]

/-- Normalized framed branches preserve the total terminating trace mass. -/
theorem sum_TermH_krausMap {ι : Type*} [Fintype ι]
    (K : σT → ι → EndM D (univ : Finset L))
    (hK : ∀ σ, IsQMeasure D (K σ)) (c : Config σT D)
    (hc : ∀ i, c.ctrl.KrausFrame (fun σ => K σ i)) :
    (∑ i, TermH (c.krausMap (fun σ => K σ i))) = TermH c := by
  simp_rw [TermH_eq_tsum]
  have hexchange : (∑ i, ∑' n, termMassE (c.krausMap (fun σ => K σ i)) n) =
      ∑' n, ∑ i, termMassE (c.krausMap (fun σ => K σ i)) n := by
    simpa only [tsum_fintype] using
      (ENNReal.tsum_comm (f := fun (i : ι) n => termMassE (c.krausMap (fun σ => K σ i)) n))
  rw [hexchange]
  apply tsum_congr
  intro n
  simp only [termMassE, (hc _).dSum_map]
  rw [← dSum_finset_sum]
  apply dSum_congr
  intro t
  exact sum_massE_conj (K t.cls) (hK t.cls) t.q

/-- Normalization sums the branch nontermination quantities to the original one.
The proof uses finite mass balance, so it covers infinite execution and stuck
configurations without treating an operator difference as a positive state. -/
theorem sum_NTH_krausMap {ι : Type*} [Fintype ι]
    (K : σT → ι → EndM D (univ : Finset L))
    (hK : ∀ σ, IsQMeasure D (K σ)) (c : Config σT D)
    (hc : ∀ i, c.ctrl.KrausFrame (fun σ => K σ i)) :
    (∑ i, NTH (c.krausMap (fun σ => K σ i))) = NTH c := by
  have hfinite : TermH c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (terminatingTraceMass_le c)
  apply (ENNReal.add_left_inj hfinite).mp
  calc
    (∑ i, NTH (c.krausMap (fun σ => K σ i))) + TermH c =
        (∑ i, NTH (c.krausMap (fun σ => K σ i))) +
          ∑ i, TermH (c.krausMap (fun σ => K σ i)) := by
      rw [sum_TermH_krausMap K hK c hc]
    _ = ∑ i, (NTH (c.krausMap (fun σ => K σ i)) +
        TermH (c.krausMap (fun σ => K σ i))) := (Finset.sum_add_distrib).symm
    _ = ∑ i, ((c.q.conj (K c.cls i)).mass : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [add_comm, TermH_add_NTH]
      rfl
    _ = (c.mass : ℝ≥0∞) := sum_massE_conj (K c.cls) (hK c.cls) c.q
    _ = NTH c + TermH c := by rw [add_comm, TermH_add_NTH]

/-- A subnormalized family can only decrease total trace mass. -/
theorem sum_massE_conj_le {ι : Type*} [Fintype ι]
    (K : ι → EndM D (univ : Finset L))
    (hK : (∑ i, LinearMap.adjoint (K i) ∘ₗ K i) ≤ 1) (ρ : PDensity D) :
    ∑ i, ((ρ.conj (K i)).mass : ℝ≥0∞) ≤ (ρ.mass : ℝ≥0∞) := by
  let s : CQState Unit D := ⟨(), ρ⟩
  have he := expectE_kraus_sum (fun _ : ι => (Assn.one : Assn Unit D).op)
    (fun _ σ => (Assn.one : Assn Unit D).isPositive σ) (fun _ => K) s
  simp only [expectE_one, Assn.one_op, Module.End.one_eq_id,
    LinearMap.id_comp] at he
  rw [← he, ← expectE_one s]
  exact expectE_mono (fun _ => hK) s

private theorem stepMass_eq_of_ne_nil (P : Prog σT D) (σ : σT) (ρ : PDensity D)
    (h : stepProg P σ ρ ≠ []) : stepMass P σ ρ = ρ.mass := by
  induction P generalizing σ ρ with
  | skip => simp
  | assign f => simp
  | init S => simp
  | unitary k r U =>
      by_cases hi : Function.Injective (r σ)
      · exact stepMass_unitary r U σ ρ hi
      · exact (h (stepProg_unitary_of_not_dist r U σ ρ hi)).elim
  | measure m k r M upd =>
      by_cases hi : Function.Injective (r σ)
      · exact stepMass_measure r M upd σ ρ hi
      · exact (h (stepProg_measure_of_not_dist r M upd σ ρ hi)).elim
  | seq P Q ih _ =>
      have hp : stepProg P σ ρ ≠ [] := by
        intro he
        apply h
        simp [stepProg_seq, he]
      change ((stepProg (.seq P Q) σ ρ).map Config.mass).sum = ρ.mass
      rw [stepProg_seq, List.map_map]
      change stepMass P σ ρ = ρ.mass
      exact ih σ ρ hp
  | ite b P Q _ _ => simp [stepMass, Config.mass]
  | «while» b P _ =>
      by_cases hb : b σ
      · simp [stepMass, stepProg_while_true b P σ ρ hb, Config.mass]
      · simp [stepMass, stepProg_while_false b P σ ρ (by simpa using hb), Config.mass]

private theorem cfgStepMass_eq_of_ne_nil (c : Config σT D) (h : next c ≠ []) :
    cfgStepMass c = c.mass := by
  obtain ⟨ctrl, σ, ρ⟩ := c
  cases ctrl with
  | done => exact (h rfl).elim
  | running P => exact stepMass_eq_of_ne_nil P σ ρ h

/-- Finite residual trace includes stuck executions, whose mass is retained. -/
private noncomputable def residualMass : ℕ → Config σT D → ℝ≥0∞
  | 0, c => c.mass
  | n + 1, c => if c.isDone then 0 else
      if next c = [] then c.mass else ((next c).map (residualMass n)).sum

private theorem TermUpTo_succ_next (c : Config σT D) (n : ℕ) :
    TermUpTo c (n + 1) = termMassE c 0 +
      ((next c).map fun d => TermUpTo d n).sum := by
  induction n with
  | zero => simp [TermUpTo]
  | succ n ih =>
      simp only [TermUpTo, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      simp only [termMassE, dSum_succ, List.sum_map_add]
      exact add_assoc _ _ _

private theorem residualMass_balance (n : ℕ) (c : Config σT D) :
    TermUpTo c n + residualMass n c = (c.mass : ℝ≥0∞) := by
  induction n generalizing c with
  | zero => simp [TermUpTo, residualMass]
  | succ n ih =>
      rw [TermUpTo_succ_next, residualMass]
      by_cases hd : c.isDone = true
      · rw [if_pos hd, next_eq_nil_of_isDone hd]
        simp [termMassE, dSum_zero, dVal_of_isDone hd, Config.st, Config.mass]
      · rw [if_neg hd]
        have hr : c.isDone = false := Bool.eq_false_of_not_eq_true hd
        rw [termMassE_zero_of_not_isDone hr, zero_add]
        split_ifs with hn
        · simp [hn]
        · rw [← List.sum_map_add]
          have he : (fun d : Config σT D => TermUpTo d n + residualMass n d) =
              (fun d => (d.mass : ℝ≥0∞)) := funext (ih ·)
          rw [he]
          have hcast : ∀ l : List (Config σT D),
              (l.map fun d => (d.mass : ℝ≥0∞)).sum =
                (((l.map Config.mass).sum : ℝ≥0) : ℝ≥0∞) := by
            intro l
            induction l with
            | nil => simp
            | cons d l ihl =>
                simp only [List.map_cons, List.sum_cons, ENNReal.coe_add, ihl]
          rw [hcast]
          exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
            (cfgStepMass_eq_of_ne_nil c hn)

private theorem residualMass_eq (n : ℕ) (c : Config σT D) :
    residualMass n c = (c.mass : ℝ≥0∞) - TermUpTo c n := by
  rw [← residualMass_balance n c]
  exact (ENNReal.add_sub_cancel_left (TermUpTo_ne_top c n)).symm

private theorem sum_residualMass_krausMap_le {ι : Type*} [Fintype ι]
    (K : σT → ι → EndM D (univ : Finset L))
    (hK : ∀ σ, (∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i) ≤ 1)
    (n : ℕ) (c : Config σT D)
    (hc : ∀ i, c.ctrl.KrausFrame (fun σ => K σ i)) :
    ∑ i, residualMass n (c.krausMap (fun σ => K σ i)) ≤ residualMass n c := by
  induction n generalizing c with
  | zero => exact sum_massE_conj_le (K c.cls) (hK c.cls) c.q
  | succ n ih =>
      simp only [residualMass, Config.krausMap_isDone, (hc _).next_map]
      by_cases hd : c.isDone = true
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff]
        by_cases hn : next c = []
        · simp only [hn, ↓reduceIte]
          exact sum_massE_conj_le (K c.cls) (hK c.cls) c.q
        · simp only [hn, ↓reduceIte, List.map_map, Function.comp_def]
          have hex : ∀ l : List (Config σT D),
              (∑ i, (l.map fun d => residualMass n
                (d.krausMap (fun σ => K σ i))).sum) =
              (l.map fun d => ∑ i, residualMass n
                (d.krausMap (fun σ => K σ i))).sum := by
            intro l
            induction l with
            | nil => simp
            | cons d l ihl => simp [Finset.sum_add_distrib, ihl]
          rw [hex]
          exact List.sum_le_sum fun d hd => ih d (fun i => (hc i).next_closed hd)

/-- Subnormalized framed branches cannot increase nontermination mass.
Finite residuals retain malformed-register losses; no positivity of a
subtracted output density is assumed. -/
theorem sum_NTH_krausMap_le {ι : Type*} [Fintype ι]
    (K : σT → ι → EndM D (univ : Finset L))
    (hK : ∀ σ, (∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i) ≤ 1)
    (c : Config σT D) (hc : ∀ i, c.ctrl.KrausFrame (fun σ => K σ i)) :
    (∑ i, NTH (c.krausMap (fun σ => K σ i))) ≤ NTH c := by
  have hbound : ∀ n, (∑ i, NTH (c.krausMap (fun σ => K σ i))) ≤
      residualMass n c := by
    intro n
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      (sum_residualMass_krausMap_le K hK n c hc)
    rw [residualMass_eq]
    change NT _ ≤ _
    exact tsub_le_tsub_left (by
      change TermUpTo _ n ≤ TermH _
      rw [TermH_eq_tsum]
      exact ENNReal.sum_le_tsum (Finset.range n)) _
  have hz : expectE (fun _ : σT => (0 : EndM D (univ : Finset L))) =
      (fun _ => 0) := by
    funext s
    simp [expectE, expect]
  have hp : PostH c (fun _ => (0 : EndM D (univ : Finset L))) = 0 := by
    rw [PostH_eq_tsum (fun _ => by simp)]
    simp [postAtE, hz]
  have h := le_PostH_add_NT_of_forall_le_Val
    (A := fun _ => (0 : EndM D (univ : Finset L))) (fun _ => by simp)
    (c := c) (fun n => by
      simpa [Val, PostUpTo, postAtE, hz, ← residualMass_eq] using hbound n)
  simpa [hp, NTH] using h

/-- The summed branch post-expectations are the post-expectation of the
Kraus-transformed finite family. -/
theorem sum_PostH_krausMap {ι : Type*} [Fintype ι]
    (K : σT → ι → EndM D (univ : Finset L)) (B : ι → Assn σT D)
    (c : Config σT D) (hc : ∀ i, c.ctrl.KrausFrame (fun σ => K σ i)) :
    (∑ i, PostH (c.krausMap (fun σ => K σ i)) (B i).op) =
      PostH c (fun σ => ∑ i, LinearMap.adjoint (K σ i) ∘ₗ (B i).op σ ∘ₗ K σ i) := by
  rw [PostH_fintype_sum _ (fun i σ => (B i).isPositive σ |>.adjoint_conj (K σ i))]
  apply Finset.sum_congr rfl
  intro i _
  exact (hc i).PostH_map (B i)

end Qhl
