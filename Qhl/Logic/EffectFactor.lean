import Qhl.HSpace.LiftF
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Every positive finite-dimensional operator has a local Kraus factor.
The factor stays on the same register; no assumption on outside quantum states
or factorisation of those states is involved. -/
namespace Qhl
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

theorem exists_adjoint_factor {S : Finset L} (C : EndM D S) (hC : 0 ≤ C) :
    ∃ K : EndM D S, LinearMap.adjoint K ∘ₗ K = C := by
  have hpos : 0 ≤ C.toContinuousLinearMap := by
    exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff C).mpr
        ((LinearMap.nonneg_iff_isPositive C).mp hC))
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos
  refine ⟨K.toLinearMap, ?_⟩
  have he := congrArg ContinuousLinearMap.toLinearMap hK.symm
  change (ContinuousLinearMap.adjoint K).toLinearMap ∘ₗ K.toLinearMap = C at he
  simpa only [ContinuousLinearMap.adjoint_toLinearMap] using he

noncomputable def effectFactor {S : Finset L} (C : EndM D S) (hC : 0 ≤ C) :
    EndM D S := Classical.choose (exists_adjoint_factor C hC)

theorem effectFactor_spec {S : Finset L} (C : EndM D S) (hC : 0 ≤ C) :
    LinearMap.adjoint (effectFactor C hC) ∘ₗ effectFactor C hC = C :=
  Classical.choose_spec (exists_adjoint_factor C hC)

variable [∀ i, Inhabited (D i)]

/-- Conjugating an identity extension by a local factor is the genuine tensor
with its positive square. The input may be part of an entangled ambient state. -/
theorem lifted_tensor_factor {S T : Finset L} (hd : Disjoint S T)
    (A : EndM D S) (K : EndM D T) :
    LinearMap.adjoint (liftF D (subset_univ T) K) ∘ₗ
      liftF D (subset_univ S) A ∘ₗ liftF D (subset_univ T) K =
      liftF D (subset_univ (S ∪ T))
        (tenf D A (LinearMap.adjoint K ∘ₗ K)) := by
  have hleft : liftF D (subset_univ (S ∪ T))
      (tenf D A (1 : EndM D T)) = liftF D (subset_univ S) A := by
    rw [← sdotf_ten D hd, liftF_sdot D _ (subset_univ S) (subset_univ T),
      liftF_one, Module.End.one_eq_id, LinearMap.comp_id]
  have hright : liftF D (subset_univ (S ∪ T))
      (tenf D (1 : EndM D S) K) = liftF D (subset_univ T) K := by
    rw [← sdotf_ten D hd, liftF_sdot D _ (subset_univ S) (subset_univ T),
      liftF_one, Module.End.one_eq_id, LinearMap.id_comp]
  rw [← hleft, ← hright, adjoint_liftF, ← liftF_comp, ← liftF_comp,
    adjoint_tenf, ← tenf_comp D hd, ← tenf_comp D hd]
  simp only [Module.End.one_eq_id, LinearMap.adjoint_id,
    LinearMap.id_comp, LinearMap.comp_id]
end Qhl
