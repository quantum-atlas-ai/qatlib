/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MarkSymmetry
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Evolved
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.AmplifyCore.Theorem4QuadraticSpeedupWithKnownAQuan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The evolution as a reversible preparation on Euclidean space

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_mulVec_adjoint hamiltonianEvolution_conjTranspose)
open scoped InnerProductSpace

/-- The same finite state space, with the Hilbert norm packaged for the
amplification interface. -/
abbrev SearchSpace (n d : ℕ) := EuclideanSpace ℂ (V n d)

theorem searchSpace_inner (x y : SearchSpace n d) :
    inner ℂ x y = Inner x.ofLp y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem searchSpace_norm {x : QState (V n d)} (hx : Normalized x) :
    ‖(WithLp.toLp 2 x : SearchSpace n d)‖ = 1 := by
  have h : ‖(WithLp.toLp 2 x : SearchSpace n d)‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hx
  have hu := norm_nonneg (WithLp.toLp 2 x : SearchSpace n d)
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith)

/-- Unitarity of the Hamiltonian preparation is used on the whole space,
so the reverse instruction is a genuine inverse. -/
def gateIsometry (U : Matrix (V n d) (V n d) ℂ) (h : U ∈ unitaryGroup (V n d) ℂ) :
    SearchSpace n d ≃ₗᵢ[ℂ] SearchSpace n d :=
  LinearIsometryEquiv.ofSurjective
    (U.toEuclideanLin.isometryOfInner (by
      intro x y
      rw [searchSpace_inner,searchSpace_inner]
      change Inner (U *ᵥ x.ofLp) (U *ᵥ y.ofLp) = _
      have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h
      rw [inner_mulVec_adjoint U,mulVec_mulVec,hu,one_mulVec])) (by
        intro y
        refine ⟨WithLp.toLp 2 (Uᴴ *ᵥ y.ofLp),?_⟩
        have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h
        change WithLp.toLp 2 (U *ᵥ (Uᴴ *ᵥ y.ofLp)) = y
        rw [mulVec_mulVec,hu,one_mulVec])

def prepareWalk (γ : ℝ) (w : V n d) (t : ℝ) : SearchSpace n d ≃ₗᵢ[ℂ] SearchSpace n d :=
  gateIsometry _ (hamiltonianEvolution_unitary (H_hermitian γ w) t)

def uniformSeed (n d : ℕ) [NeZero n] : SearchSpace n d :=
  WithLp.toLp 2 (Uniform (V n d))

theorem prepareWalk_apply (γ : ℝ) (w : V n d) (t : ℝ) (x : SearchSpace n d) :
    (prepareWalk γ w t x).ofLp = HamiltonianEvolution (H γ w) t *ᵥ x.ofLp := rfl

theorem prepareWalk_inverse (γ : ℝ) (w : V n d) (t : ℝ) (x : SearchSpace n d) :
    (prepareWalk γ w t).symm x = prepareWalk γ w (-t) x := by
  apply (prepareWalk γ w t).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective
  rw [prepareWalk_apply,prepareWalk_apply,
    ← hamiltonianEvolution_conjTranspose _ (H_hermitian γ w),mulVec_mulVec]
  have hu : HamiltonianEvolution (H γ w) t * (HamiltonianEvolution (H γ w) t)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (hamiltonianEvolution_unitary (H_hermitian γ w) t)
  rw [hu,one_mulVec]

theorem prepareWalk_normalized (γ : ℝ) (w : V n d) (t : ℝ) :
    ‖prepareWalk γ w t (uniformSeed n d)‖ = 1 :=
  searchSpace_norm (evolved_normalized γ w t)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
