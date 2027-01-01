/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.MixedFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A concrete domain limitation of the fixed-input witness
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

/-- The zeroth-time image of the first generator in component
n has at least inverse-width size before rescaling. -/
theorem lower_image (n : ℕ) :
    speed/2 * resolution n^4 ≤ ‖initialImage 0 n‖ := by
  change _ ≤ ‖((Gauge.diff (initial (pos n) (small n)).val) : Ambient)‖
  rw [UniformSpace.Completion.norm_coe]
  refine le_trans ?_ (derivative_cost (pos n) (small n)).1
  have hp := zero_lt_one.trans_le (resolution_ge n)
  rw [width,spacing]
  exact le_of_eq (by field_simp)

/-- If the second strong derivative existed, skew symmetry
would force its norm to dominate a growing quadratic quantity
in every component. -/
theorem second_lower (h : Moves (physical 0) (response 0 0) w) (n : ℕ) :
    (speed/2)^2/‖raw‖ * resolution n^2 ≤ ‖w‖ := by
  have hf := at_component (U := fun k => groups (pos k) 0) h n
  have hg := ((adjoint (pos n) (basis_realized (pos n) 0)).2 _ _).mp hf
    _ _ ((basis_realized (pos n) 0).2.2.2 (initial (pos n) (small n)))
  change inner ℂ (initialImage 0 n) (response 0 0 n) + inner ℂ (peakState n) (w n) = 0 at hg
  rw [response_eval,orbit_zero] at hg
  change inner ℂ (initialImage 0 n) ((amplitude n:ℂ) • initialImage 0 n) +
    inner ℂ (peakState n) (w n) = 0 at hg
  have hx := (congrArg norm (eq_neg_of_add_eq_zero_left hg)).le
  rw [inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg (amplitude_range n).1.le,
    ← inner_self_re_eq_norm,inner_self_eq_norm_sq,norm_neg] at hx
  have hh := hx.trans (norm_inner_le_norm _ _)
  rw [peakState,state_norm,one_mul] at hh
  have hs := speed_pos
  have hp := zero_lt_one.trans_le (resolution_ge n)
  refine le_trans ?_ (hh.trans (lp.norm_apply_le_norm (by norm_num) w n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (lower_image n) 2) (amplitude_range n).1.le)
  have hr := zero_lt_one.trans_le raw_norm
  unfold amplitude weight
  exact le_of_eq (by field_simp)

/-- The fixed state has one strong derivative in this direction
and no second generator value. The unclosed product graph
cannot simply be identified with its closure. -/
theorem no_second : ¬ ∃ a b, Moves (physical 0) mixture a ∧ Moves (physical 0) a b := by
  rintro ⟨a,b,ha,hb⟩
  have he := mixture_moves 0 0
  rw [target_data.1.2.1] at he
  rw [HasDerivAt.unique ha he] at hb
  have hr := zero_lt_one.trans_le raw_norm
  have hs := speed_pos
  have hp : 0 < (speed/2)^2/‖raw‖ := by positivity
  obtain ⟨n,hn⟩ := (large_resolution.eventually
    (eventually_gt_atTop (‖b‖/((speed/2)^2/‖raw‖)))).exists
  have hl := (div_lt_iff₀ hp).mp hn
  have hq := mul_le_mul_of_nonneg_left
    (le_self_pow₀ (resolution_ge n) (by decide : 2 ≠ 0)) hp.le
  linarith only [hl,hq,second_lower hb n]

/-- The unclosed self-commutator does not act on the single
fixed state. This distinguishes it from the sequence of
finite common-domain witnesses. -/
theorem outside_product : ¬ ∃ z, (mixture,z) ∈ bracketGraph 0 0 := by
  rintro ⟨z,a,b,ab,ba,ha,_,_,hba,_⟩
  exact no_second ⟨a,ba,ha,hba⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
