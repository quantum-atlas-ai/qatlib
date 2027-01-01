/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ChannelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact component errors of the infinite superposition
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- State error for a signed word acting on the fixed input.
A common output phase may be chosen freely. -/
def residual (xs : List (Gate Space)) (c : ℂ) :=
  c • evolution clock mixture - product xs mixture

/-- Each component of the state error is the corresponding
single-channel error multiplied by its actual amplitude. -/
theorem residual_at (xs : List (Gate Space)) (hw : ∀ G ∈ xs, Legal G)
    (c : ℂ) (n : ℕ) :
    ‖residual xs c n‖ = amplitude n *
      ‖c • evolution clock (state n) - product xs (state n)‖ := by
  obtain ⟨ys,_,_,hx,hy⟩ := restrict_word n xs hw
  change ‖c • target clock (mixture n) - product xs mixture n‖ = _
  rw [hx,mixture_eval,map_smul,map_smul,smul_comm c,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (amplitude_range n).1.le,state,evolution,action_one,
    hy,← map_smul (channel n),← map_sub,channel_norm]
  rfl

/-- Each occupied component contributes at most twice its
amplitude regardless of the chosen legal word. -/
theorem residual_le (xs : List (Gate Space)) (hw : ∀ G ∈ xs, Legal G)
    {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    ‖residual xs c n‖ ≤ 2/resolution n^6 := by
  rw [residual_at xs hw]
  have h := norm_sub_le (c • evolution clock (state n)) (product xs (state n))
  rw [norm_smul,hc,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,unit] at h
  exact (mul_le_mul (amplitude_range n).2 h (norm_nonneg _) (weight_pos n).le).trans_eq
    (by unfold weight; ring)

/-- The resolved schedule has no residual in the first
m components of the infinite superposition. -/
theorem residual_vanish (k : ℕ) (hn : n < m) :
    ‖residual (resolved k m) 1 n‖ = 0 := by
  rw [residual_at _ (resolved_legal k m),one_smul,resolved_exact k hn,
    sub_self,norm_zero,mul_zero]

/-- Below the cost needed for a channel, its contribution
to the global error is bounded below independently of all
signed durations and of any free common output phase. -/
theorem residual_ge (xs : List (Gate Space)) (hw : ∀ G ∈ xs, Legal G)
    {c : ℂ} (hc : ‖c‖ = 1) (hn : (xs.length:ℝ) < resolution n^4/8) :
    tolerance n ≤ ‖residual xs c n‖ := by
  rw [residual_at xs hw,tolerance,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_of_lt <| lt_of_not_ge
    (fun h => hn.not_ge (lower n _ hw hc h))) (amplitude_range n).1.le

/-- The sum of squared component errors equals the full
squared state error, without any finite truncation. -/
theorem squares (z : Space) : HasSum (fun n => ‖z n‖^2) (‖z‖^2) := by
  simpa only [show (2:ENNReal).toReal = 2 by norm_num,Real.rpow_two]
    using lp.hasSum_norm (by norm_num) z

/-- Any finite set of channels contributes a lower bound
to the total squared error. -/
theorem partial_squares (z : Space) (s : Finset ℕ) :
    ∑ n ∈ s, ‖z n‖^2 ≤ ‖z‖^2 := by
  simpa only [show (2:ENNReal).toReal = 2 by norm_num,Real.rpow_two]
    using lp.sum_rpow_le_norm_rpow (by norm_num) z s

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
