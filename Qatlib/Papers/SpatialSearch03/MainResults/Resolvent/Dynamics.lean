/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marked-site evolution from the physical uniform state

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
  (rankOneProjector rankOneProjector_mulVec rankOneProjector_isHermitian)

/-- Periodic spatial search with energy penalty exactly one at the marked point. -/
def H (γ : ℝ) (w : V n d) :=
  (γ : ℂ) • periodicLap n d - rankOneProjector (Ket w)

/-- Amplitude of the marked position after one uninterrupted evolution. -/
def signal (γ : ℝ) (w : V n d) (t : ℝ) : ℂ :=
  Inner (Ket w) (HamiltonianEvolution (H γ w) t *ᵥ Uniform (V n d))

/-- One-run success probability. -/
def success (γ : ℝ) (w : V n d) (t : ℝ) := ‖signal γ w t‖ ^ 2

theorem H_hermitian (γ : ℝ) (w : V n d) : (H γ w).IsHermitian :=
  ((periodicLap_hermitian n d).smul
    (show IsSelfAdjoint (γ : ℂ) by simp [IsSelfAdjoint])).sub (rankOneProjector_isHermitian _)

theorem marked_inner (w : V n d) (ψ : V n d → ℂ) : Inner (Ket w) ψ = ψ w := by
  simp [Qatlib.Foundations.PureStateMath.Inner,Ket,dotProduct,ite_mul]

theorem H_apply (γ : ℝ) (w : V n d) (ψ : V n d → ℂ) :
    H γ w *ᵥ ψ = (γ : ℂ) • (periodicLap n d *ᵥ ψ) - ψ w • Ket w := by
  rw [H,Matrix.sub_mulVec,Matrix.smul_mulVec,rankOneProjector_mulVec,marked_inner]

theorem H_uniform (γ : ℝ) (w : V n d) :
    H γ w *ᵥ Uniform (V n d) = -(Real.sqrt ((n : ℝ)^d) : ℂ)⁻¹ • Ket w := by
  rw [H_apply,periodicLap_uniform,smul_zero,zero_sub,neg_smul]
  simp [Uniform]

theorem signal_at_zero (γ : ℝ) (w : V n d) :
    signal γ w 0 = (Real.sqrt ((n : ℝ)^d) : ℂ)⁻¹ := by
  rw [signal,hamiltonianEvolution_zero,Matrix.one_mulVec,marked_inner]
  simp [Uniform]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
