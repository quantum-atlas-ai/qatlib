/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High success probability at a polynomial duration

Both fixed and growing fields are treated with explicit time
budgets and an actual Born probability for the unique solution.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Finset Real Filter Set
open scoped Topology
variable {n m : ℕ} {d T : ℝ}

/-- The probability at weight zero lies in the probability interval. -/
theorem success_le (n : ℕ) (d : ℝ) (hT : 0 < T) : success n d T ≤ 1 := by
  have h := congrArg (fun x : ℝ => x^2) ((execution n d hT).2.2 T)
  rw [EuclideanSpace.norm_sq_eq,one_pow] at h
  exact (single_le_sum (f := fun i => ‖evolved n d T T i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ 0)).trans_eq h

/-- An explicit quartic duration gives failure probability at most
1/n for any fixed positive field. A longer run works as well. -/
theorem polynomial (hm : 0 < m) (hd : 0 < d)
    (hT : coefficient d*((4*m:ℕ):ℝ)^4 ≤ T) :
    1-1/((4*m:ℕ):ℝ) ≤ success (4*m) d T ∧ success (4*m) d T ≤ 1 := by
  let k : ℝ := ((4*m:ℕ):ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hc := coefficient_pos hd
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have he : coefficient d*k^3*√k ≤ (1/√k)*T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 1/√k))
    change coefficient d*k^3*√k ≤ 1/√k*(coefficient d*k^4)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    rw [mul_assoc,← sq,sq_sqrt hk.le]
    exact le_of_eq (by ring)
  have hh := succeeds hm hd ht he
  rw [div_pow,one_pow,sq_sqrt hk.le] at hh
  exact ⟨hh,success_le _ _ ht⟩

/-- The earlier convention with field (n−1)/2 also succeeds in
polynomial physical time. Here a sixth power absorbs its growth. -/
theorem legacy_polynomial (hm : 0 < m)
    (hT : coefficient 1*((4*m:ℕ):ℝ)^6 ≤ T) :
    let d := (((4*m:ℕ):ℝ)-1)/2
    1-1/((4*m:ℕ):ℝ) ≤ success (4*m) d T ∧ success (4*m) d T ≤ 1 := by
  intro d
  have hn : 4 ≤ 4*m := by omega
  have hd : 0 < d := by unfold d; linarith [show (4:ℝ) ≤ ((4*m:ℕ):ℝ) by exact_mod_cast hn]
  apply polynomial hm hd
  apply le_trans _ hT
  exact (mul_le_mul_of_nonneg_right (legacy_coefficient hn)
    (by positivity : 0 ≤ ((4*m:ℕ):ℝ)^4)).trans_eq (by ring)

private theorem squeeze (f : ℕ → ℝ)
    (h : ∀ m, 0 < m → 1-1/((4*m:ℕ):ℝ) ≤ f m ∧ f m ≤ 1) :
    Tendsto f atTop (𝓝 1) := by
  have he : Tendsto (fun m : ℕ => 1/((4*m:ℕ):ℝ)) atTop (𝓝 0) := by
    have hu : Tendsto (fun m : ℕ => ((4*m:ℕ):ℝ)) atTop atTop := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 4)
    exact tendsto_const_nhds.div_atTop hu
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (h m hm).1
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (h m hm).2

/-- The actual terminal probability tends to one at the indicated
quartic duration for fixed d. -/
theorem high_probability (hd : 0 < d) :
    Tendsto (fun m : ℕ => success (4*m) d (coefficient d*((4*m:ℕ):ℝ)^4))
      atTop (𝓝 1) := squeeze _ (fun _ hm => polynomial hm hd le_rfl)

/-- High probability of returning the optimum under the retained
field convention and the corresponding polynomial duration. -/
theorem legacy_probability :
    Tendsto (fun m : ℕ => success (4*m) ((((4*m:ℕ):ℝ)-1)/2)
      (coefficient 1*((4*m:ℕ):ℝ)^6)) atTop (𝓝 1) :=
  squeeze _ (fun _ hm => legacy_polynomial hm le_rfl)

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
