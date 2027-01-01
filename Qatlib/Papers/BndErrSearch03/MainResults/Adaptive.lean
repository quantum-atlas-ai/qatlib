/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Policy

@[expose] public section

/-!
# Searching without the number of marked addresses

For [HoyerMoscaDeWolf2003, p. 7] we restart with increasing caps on
the number of amplification steps. Each stage revisits all smaller
scales with tighter verification. The unknown count occurs only in the
proof. No exact search predicate is used by the controller.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

open Filter Topology

/-- At stage s run all scales up to s and stop at the first verified output. -/
def adaptive (V : Verifier X I W) (i₀ : I) : Policy V := ⟨stage V i₀⟩

variable (h : V.Reliable x f) (i₀ : I)

include h

/-- After the useful scale the probability of continuing decays geometrically. -/
theorem adaptive_tail (ht : 0 < count f) (j : ℕ) :
    (adaptive V i₀).reach x (j + target (Fintype.card I) (count f)) ≤
      (1 / 16) ^ j := by
  let m := target (Fintype.card I) (count f)
  let A := adaptive V i₀
  induction j with
  | zero => rw [pow_zero]; exact (A.reach_bounds x _).2
  | succ j ih =>
    rw [Nat.succ_add, Policy.reach_succ, pow_succ]
    have hm : (A.run (j+m)).miss x ≤ 1 / 16 :=
      stage_miss h i₀ (j+m) ht (Nat.le_add_left _ _)
    exact mul_le_mul ih hm (Experiment.nonneg _ _ Option.isNone) (by positivity)

/-- A positive count guarantees almost sure termination, with no stopping
cutoff chosen as a function of the count. -/
theorem adaptive_terminates (ht : 0 < count f) :
    HasSum ((adaptive V i₀).exits x) 1 := by
  let A := adaptive V i₀
  have hr : Tendsto (A.reach x) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat (target (Fintype.card I) (count f))).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num))
      (fun n => (A.reach_bounds x _).1) (adaptive_tail h i₀ ht)
  apply (hasSum_iff_tendsto_nat_of_nonneg (A.hit_nonneg x (fun _ => true)) _).mpr
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub hr
  simpa only [sub_zero, ← A.exits_sum x, Policy.exits] using he

/-- A false positive can be charged to its own stage. Summing those
risks yields an unconditional error bound independent of the horizon. -/
theorem adaptive_wrong :
    ∑' s, (adaptive V i₀).hit x (fun i => !(f i)) s ≤ 1 / 256 := by
  let A := adaptive V i₀
  have h₁ (s : ℕ) : A.hit x (fun i => !(f i)) s ≤ (1 / 512) * (1 / 2) ^ s := by
    refine le_trans ?_ (stage_wrong h i₀ s)
    exact mul_le_of_le_one_left (Experiment.nonneg _ _ _) (A.reach_bounds x s).2
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1 / 512)
  refine ((A.hit_summable _ _).tsum_le_tsum h₁ hg.summable).trans ?_
  rw [hg.tsum_eq]
  norm_num

/-- The returned index is marked with probability at least 255/256. -/
theorem adaptive_success (ht : 0 < count f) :
    255 / 256 ≤ ∑' s, (adaptive V i₀).hit x f s := by
  let A := adaptive V i₀
  have hs : (∑' s, A.hit x f s) + (∑' s, A.hit x (fun i => !(f i)) s) = 1 := by
    rw [← (A.hit_summable _ _).tsum_add (A.hit_summable _ _)]
    simp only [A.hit_split x]
    exact (adaptive_terminates h i₀ ht).tsum_eq
  linarith [adaptive_wrong h i₀]

end Qatlib.Papers.BndErrSearch03.MainResults.Search
