/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RayProbability
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Restore
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact test of why the bounded calibration cannot be dropped

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- The held projector has exactly the spectral bound c=1/2 of
Lemma 1, with the prescribed top eigenvector. -/
theorem test_gap_half (hs : ‖s‖ = 1) : Gap (holding (target s)) s (1/2) := by
  have ht : op (target s) s = ((1:ℝ):ℂ) • s := by
    rw [apply_target,unit_inner hs,Complex.ofReal_one]
  refine ⟨holding_hermitian (target_hermitian _),hs,?_,by norm_num,by norm_num,?_⟩
  · rw [holding_level ht]
    norm_num
  intro x hx
  have hx' : op (target s) x = ((0:ℝ):ℂ) • x := by
    rw [apply_target,hx,Complex.ofReal_zero,zero_smul,zero_smul]
  rw [holding_level hx',scale_norm,add_zero,abs_of_pos (by norm_num : (0:ℝ)<1/2)]

omit [Fintype V] in
/-- Removing the scalar term in the held model. -/
theorem held_shift (s w : EuclideanSpace ℂ V) (a : ℝ) :
    shifted (plusOracle (holding (target s)) a w) (a/2) =
      plusOracle (target s) (a/2) w := by
  rw [shifted,plusOracle,plusOracle,holding,Complex.ofReal_div,Complex.ofReal_ofNat]
  module

/-- The sign of time restores the positive Hamiltonian of the lemma. -/
theorem held_read (s w : EuclideanSpace ℂ V) (a t : ℝ) :
    searchProb (holding (target s)) s w a t 1 = rankHit s w (a/2) (-t) := by
  rw [searchProb,Complex.ofReal_one,one_smul,phase_read _ _ _ _ (a/2),held_shift,
    rankHit,rankModel,reverse_clock,neg_neg]

/-- At multiplier one the transition stays small for every time,
even though the spectral hypothesis holds with a fixed c. -/
theorem held_untuned (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) (hu : ε ≤ 1) (t : ℝ) :
    searchProb (holding (target s)) s w 1 t 1 ≤ 9*ε^2/(1+8*ε^2) := by
  have ht := rank_loss hs hw he (show (0:ℝ) < 1/2 by norm_num) hp hu (-t)
  rw [rank_sq (by norm_num : (0:ℝ) ≤ 1/2)] at ht
  rw [held_read,le_div_iff₀ (by positivity)]
  linarith

/-- Taking r=1 instead gives exact success at π/(2ε). -/
theorem held_tuned (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (he : ⟪w,s⟫_ℂ = (ε:ℂ))
    (hp : 0 < ε) :
    searchProb (holding (target s)) s w 2 (Real.pi/2/ε) 1 = 1 := by
  rw [held_read,show (2:ℝ)/2=1 by norm_num,rank_resonance hs hw he hp,mul_neg,
    mul_div_cancel₀ _ hp.ne',Real.sin_neg,Real.sin_pi_div_two]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
