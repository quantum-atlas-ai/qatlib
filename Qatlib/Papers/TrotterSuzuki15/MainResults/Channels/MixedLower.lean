/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Measured
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary cost for one fixed instance at all precisions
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

/-- Each channel gives a necessary number of pulses for
approximating this single fixed target vector at that resolution.
The bound allows a free phase and arbitrary signed times. -/
theorem mixed_lower (n : ℕ) (xs : List (Gate Space)) (h : ∀ G ∈ xs, Legal G)
    {c : ℂ} (hc : ‖c‖ = 1)
    (he : ‖c • evolution clock mixture - product xs mixture‖ ≤ tolerance n) :
    resolution n^4/8 ≤ (xs.length:ℝ) := by
  obtain ⟨ys,hl,hw,hx,_⟩ := restrict_word n xs h
  have hh := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (c • evolution clock mixture - product xs mixture) n).trans he
  change ‖c • target clock (mixture n) - product xs mixture n‖ ≤ _ at hh
  rw [hx,mixture_eval,map_smul,map_smul,smul_comm c,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (amplitude_range n).1.le,
    tolerance,div_eq_mul_one_div] at hh
  have hN := necessary (pos n) (small n) ys hw hc
    (le_of_mul_le_mul_left hh (amplitude_range n).1)
  have hp := zero_lt_one.trans_le (resolution_ge n)
  rw [hl,width,spacing,← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hN
  linarith only [hN]

/-- Every positive tolerance up to a given channel threshold
falls in a subsequent pair of adjacent precision bands. -/
theorem band (he : 0 < ε) (ht : ε ≤ tolerance n) :
    ∃ k ≥ n, tolerance (k+1) < ε ∧ ε ≤ tolerance k := by
  have hm : Antitone tolerance := by
    intro i j hij
    rw [tolerance_formula,tolerance_formula]
    have hp := zero_lt_one.trans_le raw_norm
    have hi := zero_lt_one.trans_le (resolution_ge i)
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hi.le (by unfold resolution; gcongr) 6) (by positivity))
  have hex := (tolerance_limit.eventually (gt_mem_nhds he)).exists
  have hh := Nat.find_spec hex
  have hn : n < Nat.find hex := by
    by_contra! h
    exact hh.not_ge (ht.trans (hm h))
  refine ⟨Nat.find hex - 1, by omega, ?_,?_⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]
  exact le_of_not_gt (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
