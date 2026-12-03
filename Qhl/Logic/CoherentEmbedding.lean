import Qhl.HSpace.CoherentEffect
import Qhl.Logic.Source.QuantumInstantiation

/-! Square completion and quantum-variable embedding of coherent assertions.
The effect parameter in the larger world remains arbitrary, including joint
effects on the system and an untouched quantum reference. -/
namespace Qhl
open Finset
open scoped ComplexOrder ComplexInnerProductSpace

section SquareCompletion

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Completing a rectangular contraction through an isometric input is contractive. -/
theorem coherentSquare_contractive (E T : H →ₗ[ℂ] W)
    (hE : LinearMap.adjoint E ∘ₗ E = 1)
    (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) :
    LinearMap.adjoint (T ∘ₗ LinearMap.adjoint E) ∘ₗ
      (T ∘ₗ LinearMap.adjoint E) ≤ 1 := by
  rw [le_iff_inner_le]
  intro v
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    Module.End.one_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  have hn : ‖T (LinearMap.adjoint E v)‖ ≤ ‖v‖ :=
    (norm_le_of_gram_le_one T hT _).trans
      (norm_adjoint_le_of_gram_le_one E (le_of_eq hE) v)
  exact_mod_cast pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- Square completion preserves the original coherent predicate exactly. -/
theorem coherentEffect_square (E T : H →ₗ[ℂ] W)
    (hE : LinearMap.adjoint E ∘ₗ E = 1)
    (K : H →ₗ[ℂ] H) (δ : ℝ) (complemented : Bool) :
    coherentEffect (E ∘ₗ K ∘ₗ LinearMap.adjoint E)
        (T ∘ₗ LinearMap.adjoint E) δ complemented =
      coherentEffect K T δ complemented := by
  have hpoint (v : H) : LinearMap.adjoint E (E v) = v :=
    congrArg (fun f : H →ₗ[ℂ] H => f v) hE
  have hterm : (T ∘ₗ LinearMap.adjoint E) ∘ₗ
      (E ∘ₗ K ∘ₗ LinearMap.adjoint E) ∘ₗ
      LinearMap.adjoint (T ∘ₗ LinearMap.adjoint E) =
      T ∘ₗ K ∘ₗ LinearMap.adjoint T := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      LinearMap.comp_apply, hpoint]
  simp only [coherentEffect, hterm]

end SquareCompletion

section QuantumEmbedding

variable {L' L : Type*} [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]

namespace QuantumInstantiation

/-- Identity quantum instantiation is identity on operators. -/
@[simp] theorem operator_refl (K : EndM D (univ : Finset L)) :
    operator (Function.Embedding.refl L) K = K := by
  have hidx (m : QIdx D (univ : Finset L)) :
      (embIdxEquiv D (Function.Embedding.refl L) univ).symm
        (QIdx.res D (subset_univ _) m) = m := by
    apply (embIdxEquiv D (Function.Embedding.refl L) univ).injective
    rw [Equiv.apply_symm_apply]
    exact (embIdxEquiv_restrict (D := D) (Function.Embedding.refl L) univ
      (fun i => m ⟨i, mem_univ i⟩)).symm
  refine linM_ext D fun x => PiLp.ext fun y => ?_
  have hempty : QIdx.res D (sdiff_subset :
      (univ : Finset L) \ embRange (Function.Embedding.refl L) ⊆ univ) y =
      QIdx.res D sdiff_subset x := by
    funext z
    have hz := z.property
    simp only [embRange, Finset.map_refl, Finset.sdiff_self, Finset.notMem_empty] at hz
  simp only [operator, liftF_deltav_apply, hempty, if_true, mul_one]
  exact (embOp_deltav_apply (D := D) (Function.Embedding.refl L) univ K
    (QIdx.res D (subset_univ _) x) (QIdx.res D (subset_univ _) y)).trans
      (congrArg₂ (fun a b : QIdx D (univ : Finset L) => K (deltav D a) b)
        (hidx x) (hidx y))

/-- The local gate at embedded register arguments is the existing operator embedding. -/
theorem operator_regLift (emb : L' ↪ L) {k : ℕ}
    (r : Fin k → L') (hr : Function.Injective r)
    (hr' : Function.Injective fun j => emb (r j))
    (U : TSpace (fun i => D (emb i)) r →ₗ[ℂ] TSpace (fun i => D (emb i)) r) :
    regLift (D := D) ⟨fun j => emb (r j), hr'⟩ U =
      operator emb (regLift (D := fun i => D (emb i)) ⟨r, hr⟩ U) :=
  regLift_embRegister emb r hr hr' U

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Square-complete a rectangular cut, then instantiate its actual quantum arguments. -/
noncomputable def squareLift (emb : L' ↪ L)
    (E T : H →ₗ[ℂ] HS (fun i => D (emb i)) (univ : Finset L')) : EndM D univ :=
  operator emb (T ∘ₗ LinearMap.adjoint E)

@[simp] theorem squareLift_refl (E T : H →ₗ[ℂ] HS D (univ : Finset L)) :
    squareLift (Function.Embedding.refl L) E T = T ∘ₗ LinearMap.adjoint E :=
  operator_refl _

theorem squareLift_contractive (emb : L' ↪ L)
    (E T : H →ₗ[ℂ] HS (fun i => D (emb i)) (univ : Finset L'))
    (hE : LinearMap.adjoint E ∘ₗ E = 1)
    (hT : LinearMap.adjoint T ∘ₗ T ≤ 1) :
    LinearMap.adjoint (squareLift emb E T) ∘ₗ squareLift emb E T ≤ 1 :=
  operator_contractive emb _ (coherentSquare_contractive E T hE hT)

/-- A local coherent-map equation transports without any assumption on the effect. -/
theorem squareLift_step (emb : L' ↪ L)
    (E T T' : H →ₗ[ℂ] HS (fun i => D (emb i)) (univ : Finset L'))
    (U : EndM (fun i => D (emb i)) (univ : Finset L'))
    (hstep : U ∘ₗ T = T') :
    operator emb U ∘ₗ squareLift emb E T = squareLift emb E T' := by
  simp only [squareLift]
  rw [← operator_comp, ← LinearMap.comp_assoc, hstep]

/-- Register form of `squareLift_step`, for the physical gate in `Prog.onReg`. -/
theorem squareLift_regLift_step (emb : L' ↪ L) {k : ℕ}
    (r : Fin k → L') (hr : Function.Injective r)
    (hr' : Function.Injective fun j => emb (r j))
    (U : TSpace (fun i => D (emb i)) r →ₗ[ℂ] TSpace (fun i => D (emb i)) r)
    (E T T' : H →ₗ[ℂ] HS (fun i => D (emb i)) (univ : Finset L'))
    (hstep : regLift (D := fun i => D (emb i)) ⟨r, hr⟩ U ∘ₗ T = T') :
    regLift (D := D) ⟨fun j => emb (r j), hr'⟩ U ∘ₗ squareLift emb E T =
      squareLift emb E T' := by
  rw [operator_regLift emb r hr hr' U]
  exact squareLift_step emb E T T' _ hstep

/-- The embedded physical unitary pulls back both affine coherent-effect forms. -/
theorem regLift_coherentEffect_pull (emb : L' ↪ L) {k : ℕ}
    (r : Fin k → L') (hr : Function.Injective r)
    (U : UnitaryOp (TSpace (fun i => D (emb i)) r))
    (E T T' : H →ₗ[ℂ] HS (fun i => D (emb i)) (univ : Finset L'))
    (hstep : regLift (D := fun i => D (emb i)) ⟨r, hr⟩ U ∘ₗ T = T')
    (K : EndM D (univ : Finset L)) (δ : ℝ) (complemented : Bool) :
    LinearMap.adjoint
        (regLift (D := D) ⟨fun j => emb (r j), emb.injective.comp hr⟩ U) ∘ₗ
      coherentEffect K (squareLift (D := D) emb E T') δ complemented ∘ₗ
        regLift (D := D) ⟨fun j => emb (r j), emb.injective.comp hr⟩ U =
      coherentEffect K (squareLift (D := D) emb E T) δ complemented := by
  let r' : Reg L k := ⟨fun j => emb (r j), emb.injective.comp hr⟩
  let V : EndM D (univ : Finset L) := regLift (D := D) r' U
  have hV : IsUnitary V := isUnitary_regLift (D := D) r' U
  have hs : V ∘ₗ squareLift (D := D) emb E T = squareLift (D := D) emb E T' :=
    squareLift_regLift_step (D := D) emb r hr (emb.injective.comp hr)
      (U : TSpace (fun i => D (emb i)) r →ₗ[ℂ] TSpace (fun i => D (emb i)) r)
      E T T' hstep
  exact unitary_coherentEffect_pull (E := HS D (univ : Finset L))
    (F := HS D (univ : Finset L)) V hV
    (squareLift (D := D) emb E T) (squareLift (D := D) emb E T') hs K δ complemented

end QuantumInstantiation

/-- Identity instantiation preserves the program syntax, including initialization. -/
@[simp] theorem Prog.onReg_refl {σ : Type*} (P : Prog σ D) :
    P.onReg (Function.Embedding.refl L) = P := by
  induction P with
  | init S => simp only [Prog.onReg, Finset.map_refl]
  | seq P Q ihP ihQ => simp only [Prog.onReg, ihP, ihQ]
  | ite b P Q ihP ihQ => simp only [Prog.onReg, ihP, ihQ]
  | «while» b P ih => simp only [Prog.onReg, ih]
  | _ => rfl

end QuantumEmbedding

#print axioms coherentSquare_contractive
#print axioms coherentEffect_square
#print axioms QuantumInstantiation.squareLift_regLift_step
#print axioms QuantumInstantiation.regLift_coherentEffect_pull
#print axioms QuantumInstantiation.operator_refl
#print axioms Prog.onReg_refl

end Qhl
