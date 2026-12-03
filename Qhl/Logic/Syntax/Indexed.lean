import Qhl.Logic.Syntax.Conditional

/-! Finite indexed constructors. Interval tensors retain component domains and
pairwise signature disjointness. Finite superposition is coherent vector addition,
with normalization checked on the resulting vector, not on its coefficients. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*}

namespace FormalState
/-- Any finite family is reindexed by Fin; this is an actual syntax node. -/
noncomputable def indexedSum {ι : Type*} [Fintype ι] {S : Signature σT L}
    (coeff : ι → σT → ℂ) (children : ι → FormalState σT D S) : FormalState σT D S :=
  finiteSum (fun i => coeff ((Fintype.equivFin ι).symm i))
    (fun i => children ((Fintype.equivFin ι).symm i))

@[simp] theorem subst_indexedSum {ι : Type*} [Fintype ι] {S : Signature σT L}
    (coeff : ι → σT → ℂ) (children : ι → FormalState σT D S) (f : σT → σT) :
    (indexedSum coeff children).subst f =
      indexedSum (fun i => coeff i ∘ f) (fun i => (children i).subst f) := rfl

@[simp] theorem defined_finiteSum {S : Signature σT L} {n : ℕ}
    (coeff : Fin n → σT → ℂ) (children : Fin n → FormalState σT D S) (σ : σT) :
    (finiteSum coeff children).Defined σ ↔
      (∀ i, (children i).Exists σ) ∧ ‖∑ i, coeff i σ • (children i).eval σ‖ = 1 := Iff.rfl
end FormalState

namespace QuantumPredicate
/-- Signature of the interval [l,l+n), kept recursively to make peeling exact. -/
def intervalSignature (S : ℕ → Signature σT L) (l : ℕ) : ℕ → Signature σT L
  | 0 => fun _ => ∅
  | n + 1 => fun σ => intervalSignature S l n σ ∪ S (l + n) σ

/-- Tensor over [l,l+n). The empty tensor is the identity on the empty signature. -/
def indexedTensor {S : ℕ → Signature σT L} (A : ∀ k, QuantumPredicate σT D (S k))
    (l : ℕ) : (n : ℕ) → QuantumPredicate σT D (intervalSignature S l n)
  | 0 => .neg (.zero (fun _ => ∅))
  | n + 1 => .tensor (indexedTensor A l n) (A (l + n))

theorem indexedTensor_peel {S : ℕ → Signature σT L} (A : ∀ k, QuantumPredicate σT D (S k))
    (l n : ℕ) : indexedTensor A l (n + 1) = .tensor (indexedTensor A l n) (A (l + n)) := rfl

@[simp] theorem mem_intervalSignature {S : ℕ → Signature σT L} (l n : ℕ) (σ : σT) (q : L) :
    q ∈ intervalSignature S l n σ ↔ ∃ i < n, q ∈ S (l + i) σ := by
  induction n with
  | zero => simp [intervalSignature]
  | succ n ih =>
    simp only [intervalSignature, mem_union, ih]
    constructor
    · rintro (⟨i, hi, hq⟩ | hq)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hq⟩
      · exact ⟨n, Nat.lt_succ_self n, hq⟩
    · rintro ⟨i, hi, hq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, hq⟩
      · exact Or.inr hq

theorem disjoint_intervalSignature {S : ℕ → Signature σT L} (l n : ℕ) (σ : σT) (T : Finset L) :
    Disjoint (intervalSignature S l n σ) T ↔ ∀ i < n, Disjoint (S (l + i) σ) T := by
  simp only [Finset.disjoint_left, mem_intervalSignature]
  constructor
  · intro h i hi q hq ht
    exact h ⟨i, hi, hq⟩ ht
  · intro h q hq ht
    obtain ⟨i, hi, hq⟩ := hq
    exact h i hi hq ht

/-- The exact interval domain: every component, and every pair of distinct
positions, including components whose denotation happens to be zero. -/
theorem defined_indexedTensor {S : ℕ → Signature σT L} (A : ∀ k, QuantumPredicate σT D (S k))
    (l n : ℕ) (σ : σT) :
    (indexedTensor A l n).Defined σ ↔
      (∀ i < n, (A (l + i)).Defined σ) ∧
      (∀ i < n, ∀ j < n, i < j → Disjoint (S (l + i) σ) (S (l + j) σ)) := by
  induction n with
  | zero => simp [indexedTensor, Defined]
  | succ n ih =>
    simp only [indexedTensor, Defined, ih, disjoint_intervalSignature]
    constructor
    · rintro ⟨⟨hd, hp⟩, hn, hj⟩
      constructor
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hd i hi
        · exact hn
      · intro i hi j hjn hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
        · exact hp i (by omega) j hjn hij
        · exact hj i hij
    · rintro ⟨hd, hp⟩
      exact ⟨⟨fun i hi => hd i (by omega),
        fun i hi j hj hij => hp i (by omega) j (by omega) hij⟩,
        hd n (by omega), fun i hi => hp i (by omega) n (by omega) hi⟩

/-- Equivalent unordered formulation, matching the all-distinct-pairs domain. -/
theorem defined_indexedTensor_pairwise {S : ℕ → Signature σT L}
    (A : ∀ k, QuantumPredicate σT D (S k)) (l n : ℕ) (σ : σT) :
    (indexedTensor A l n).Defined σ ↔
      (∀ i < n, (A (l + i)).Defined σ) ∧
      (∀ i < n, ∀ j < n, i ≠ j → Disjoint (S (l + i) σ) (S (l + j) σ)) := by
  rw [defined_indexedTensor]
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨hd, fun i hi j hj hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp i hi j hj h
    · exact (hp j hj i hi h).symm
  · rintro ⟨hd, hp⟩
    exact ⟨hd, fun i hi j hj hij => hp i hi j hj (Nat.ne_of_lt hij)⟩


end QuantumPredicate
end Qhl.Syntax
