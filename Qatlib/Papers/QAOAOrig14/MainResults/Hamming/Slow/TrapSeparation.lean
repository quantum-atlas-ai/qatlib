/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapBorn
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation on the same finite objective with the two terminal Born laws
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology
variable {T : ℕ → ℝ}

private theorem far_side (n : ℕ) (T : ℝ) :
    1-outsideRight n T (1/4) ≤ high n T ∧ high n T ≤ 1 := by
  have h₁ : high n T ≤ 1 := by
    apply le_trans _ (mass_total n T 1).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  let p := fun z : Fin n → Bool => 3*n ≤ 4*hammingWeight z
  have h₂ : (∑ z : Fin n → Bool with ¬p z, mass n T 1 z) ≤ outsideRight n T (1/4) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro z hz
    have hp : 4*hammingWeight z < 3*n := lt_of_not_ge (mem_filter.mp hz).2
    have hn : 0 < n := by omega
    have hw : 4*(hammingWeight z:ℝ) < 3*n := by exact_mod_cast hp
    exact mem_filter.mpr ⟨Finset.mem_univ _,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have h₃ := sum_filter_add_sum_filter_not Finset.univ p (mass n T 1)
  rw [mass_total] at h₃
  exact ⟨by unfold high;unfold p at h₂ h₃;linarith only [h₂,h₃],h₁⟩

/-- The same upper quarter used in the short-time test now has
probability tending to one for every growing subexponential run. -/
theorem SlowDuration.high_one (hT : SlowDuration T) :
    Tendsto (fun n => high n (T n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (trapping hT.1 hT.2 (show (0:ℝ) < 1/4 by norm_num))
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (far_side n (T n)).1) (fun n => (far_side n (T n)).2)

/-- The lower quarter has vanishing mass on the same trajectories. -/
theorem SlowDuration.low_zero (hT : SlowDuration T) :
    Tendsto (fun n => low n (T n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
    (trapping hT.1 hT.2 (show (0:ℝ) < 1/2 by norm_num))
  intro n
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro z hz
  have hw : 4*(hammingWeight z:ℝ) ≤ n := by exact_mod_cast (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
    norm_num
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- In particular, the probability of measuring the unique optimum
tends to zero, even though no tracking guarantee is assumed. -/
theorem SlowDuration.optimum (hT : SlowDuration T) :
    Tendsto (fun n => mass n (T n) 1 (fun _ => false)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => sq_nonneg _) ?_ hT.low_zero
  intro n
  apply single_le_sum (f := mass n (T n) 1) (fun _ _ => sq_nonneg _)
  exact mem_filter.mpr ⟨Finset.mem_univ _,by rw [(weight_zero_iff _).mpr rfl];simp⟩

/-- The Section VI comparison for one and the same finite cubic.
The adiabatic output concentrates near the false endpoint for every
growing subexponential duration. The one-layer alternating circuit
concentrates near zero in relative weight at the established angles. -/
theorem separation (hT : Tendsto T atTop atTop)
    (hr : Tendsto (fun n => log (T n)/n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => outsideRight n (T n) ε) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => tail n (ε*n)) atTop (𝓝 0) ∧
    Tendsto (fun n => mass n (T n) 1 (fun _ => false)) atTop (𝓝 0) :=
  ⟨trapping hT hr he,near_minimum he,SlowDuration.optimum ⟨hT,hr⟩⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
