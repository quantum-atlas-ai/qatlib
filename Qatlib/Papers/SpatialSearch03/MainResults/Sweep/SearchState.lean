/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Tracking
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ground-state tracking for a walk started in the uniform state

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The single state produced by the actual ordered walk. There is no
projection or reset at the boundary between the two segments. -/
def searchState (w : V n d) (rate : ℝ → ℝ) (t : ℝ) :=
  walk w rate 0 t *ᵥ Uniform (V n d)

/-- The probability of obtaining the marked vertex in the final
computational basis measurement. -/
def hit (w : V n d) (rate : ℝ → ℝ) (t : ℝ) : ℝ := ‖searchState w rate t w‖^2

/-- The norm and spectral order in the tracking condition refer to the
actual instantaneous Hamiltonian, allowing an irrelevant global phase. -/
def TracksAt (w : V n d) (rate : ℝ → ℝ) (t ε : ℝ) : Prop :=
  ∃ (E : ℝ) (g : QState (V n d)) (z : ℂ),
    ‖toEuclidean_fromVec g‖ = 1 ∧
    H (rate t) w *ᵥ g = (E:ℂ) • g ∧ (∀ i, E ≤ level (rate t) w i) ∧
    ‖z‖ = 1 ∧ ‖toEuclidean_fromVec (searchState w rate t - z • g)‖ ≤ ε

/-- The initial register is exactly uniform even at finite starting rate. -/
theorem searchState_start (w : V n d) (rate : ℝ → ℝ) :
    searchState w rate 0 = Uniform (V n d) := by
  rw [searchState,walk_self,one_mulVec]

/-- Exact normalization at every time. -/
theorem searchState_normalized (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (t : ℝ) :
    Normalized (searchState w rate t) := by
  rw [normalized_iff_norm_toEuclidean_fromVec,searchState,walk_norm w h,
    ← normalized_iff_norm_toEuclidean_fromVec]
  exact normalized_uniform (by rw [volume];exact pow_pos (NeZero.pos n) _)

/-- Composition of the walk on the input state. -/
theorem searchState_continue (w : V n d) {rate : ℝ → ℝ} (h : Continuous rate) (a t : ℝ) :
    walk w rate a t *ᵥ searchState w rate a = searchState w rate t := by
  rw [searchState,searchState,mulVec_mulVec,walk_comp w h]

/-- A distance estimate for the explicit Fourier profile suffices for
the spectral formulation of adiabatic tracking. -/
theorem tracks_of_profile (w : V n d) {rate : ℝ → ℝ} {t ε y : ℝ} {z : ℂ}
    (hr : rate t = coupling n d y) (hz : ‖z‖ = 1)
    (he : ‖toEuclidean_fromVec (searchState w rate t - z • ground w y)‖ ≤ ε) :
    TracksAt w rate t ε := by
  refine ⟨-depth n d y,ground w y,z,ground_norm w _,?_,?_,hz,he⟩
  · rw [hr,ground_equation]
  · rw [hr]
    exact depth_bottom w y

/-- Error monotonicity of the full spectral guarantee. -/
theorem TracksAt.mono {w : V n d} {rate : ℝ → ℝ} {t ε ε' : ℝ}
    (ht : TracksAt w rate t ε) (h : ε ≤ ε') : TracksAt w rate t ε' := by
  obtain ⟨E,g,z,hn,he,hb,hz,hd⟩ := ht
  exact ⟨E,g,z,hn,he,hb,hz,hd.trans h⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
