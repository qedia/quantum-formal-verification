import Qhl.Examples.HubbardLCUCoherentAssertions
import Qhl.Logic.CoherentEmbedding

/-! Coherent LCU cuts at injected quantum arguments. The effect ranges over
the whole ambient world, including arbitrary untouched quantum references. -/
namespace Qhl.HubbardLCUCoherent
open Qhl HubbardLCU HubbardLCUArray Finset
open scoped ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R L : Type*} [Fintype L] [DecidableEq L]
variable (emb : WL x ↪ L)

noncomputable def embeddedEffectAssertion
    (K : EndM (QubitCells L) univ) (hK : IsEffect K)
    (T : Parameters R → System x →ₗ[ℂ] World x)
    (hT : ∀ p, LinearMap.adjoint (T p) ∘ₗ T p ≤ 1)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells L) where
  op σ := coherentEffect K
    (QuantumInstantiation.squareLift (D := QubitCells L) emb (vacuumMap x) (T (parameters σ)))
    (δ σ.2) complemented
  isEffect σ := isEffect_coherentEffect hK _
    (QuantumInstantiation.squareLift_contractive (D := QubitCells L) emb _ _ (vacuum_isometry x) (hT _))
    _ (δ σ.2).coe_nonneg complemented

noncomputable def embeddedCoherentAssertion
    (K : EndM (QubitCells L) univ) (hK : IsEffect K)
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells L) :=
  embeddedEffectAssertion x emb K hK (fun p => coherentMap x hx p.1 (A p) (B p))
    (fun p => by rw [coherent_gram]; exact hAB p) δ complemented

/-- The ambient assertion specializes exactly to the rectangular assertion. -/
theorem embeddedEffectAssertion_refl
    (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (T : Parameters R → System x →ₗ[ℂ] World x)
    (hT : ∀ p, LinearMap.adjoint (T p) ∘ₗ T p ≤ 1)
    (δ : R → ℝ≥0) (complemented : Bool) :
    embeddedEffectAssertion x (Function.Embedding.refl (WL x))
      (vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x))
      (isEffect_rectangular_conj hK _ (vacuum_isometry x).le) T hT δ complemented =
      effectAssertion x K hK T hT δ complemented := by
  apply Assn.ext
  funext σ
  exact (congrArg (fun S => coherentEffect
    (vacuumMap x ∘ₗ K ∘ₗ LinearMap.adjoint (vacuumMap x)) S (δ σ.2) complemented)
    (QuantumInstantiation.squareLift_refl (vacuumMap x) (T (parameters σ)))).trans
      (coherentEffect_square _ _ (vacuum_isometry x) K _ complemented)

end Qhl.HubbardLCUCoherent
