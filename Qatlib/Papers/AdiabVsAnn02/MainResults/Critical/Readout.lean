/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Tracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the unique all-true assignment at the physical endpoint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

/-- In the stored basis root index zero denotes a true distinguished bit. -/
def solution (n : ℕ) : FullSite n := (0,fun _ => true)

/-- The all-true leaf string has weight exactly n. -/
theorem all_index (n : ℕ) : WeightSector.index (fun _ : Fin n => true) = Fin.last n := by
  apply Fin.ext
  simp [WeightSector.index,hammingWeight,bitToNat]

/-- The all-true assignment satisfies the clauses. -/
theorem zero_cost (n : ℕ) :
    clause n (solution n).1 (hammingWeight (solution n).2) = 0 := by
  simp [solution,clause,hammingWeight,bitToNat,bushCost]

/-- The expansion amplitude on the complete assignment is the sector
amplitude, since the last layer contains a single string. -/
theorem solution_amplitude (x : Sector n) :
    expand n x (solution n) = x (target n) := by
  rw [solution,expand_apply,WeightSector.embed_apply,all_index]
  simp [target,slice]

/-- The full Born probability of reading out the all-true assignment
after physical duration T. -/
def success (n : ℕ) (T : ℝ) := ‖elapsed n 1 T T (solution n)‖^2

/-- Exact reduction of the measured probability to the physical sector. -/
theorem success_eq (n : ℕ) (hT : 0 < T) :
    success n T = ‖run n 1 T 1 (target n)‖^2 := by
  rw [success,elapsed,div_self hT.ne',evolution_full,solution_amplitude]

/-- A terminal sector ground vector vanishes off the unique satisfying layer. -/
theorem terminal_support {x : Site n → ℝ} (hx : Ground (bushHLam n 1 1) x)
    {i : Site n} (hi : i ≠ target n) : x i = 0 := by
  have he := hx.2 _ (finish_unit n)
  rw [finish_energy,drive,sub_self,zero_div,zero_mul,
    show bushHLam n 1 1 = bushHP n by simp [bushHLam],cost_mean] at he
  have hh := single_le_sum (s := univ) (f := fun z => x z^2*price z)
    (fun z _ => mul_nonneg (sq_nonneg _) (price_nonneg z)) (mem_univ i)
  exact sq_eq_zero_iff.mp ((le_mul_of_one_le_right (sq_nonneg _) (other_price hi)).trans
    (hh.trans he) |>.antisymm (sq_nonneg _))

/-- The spectral projector has no terminal component away from the target. -/
theorem projected_support (v : Sector n) {i : Site n} (hi : i ≠ target n) :
    (path n).P 1 v i = 0 := by
  obtain ⟨x,hx,c,hc⟩ := projected_line (Set.right_mem_Icc.mpr zero_le_one) v
  rw [hc]
  simp [ket,terminal_support hx hi]

/-- Leakage controls the failure probability quadratically in the amplitude error. -/
theorem readout (v : Sector n) (hv : ‖v‖ = 1) (he : ‖(path n).P 1 v-v‖ ≤ ε) :
    1-ε^2 ≤ ‖v (target n)‖^2 ∧ ‖v (target n)‖^2 ≤ 1 := by
  let w := (path n).P 1 v-v
  have hh := pow_le_pow_left₀ (norm_nonneg w) he 2
  have hu := congrArg (fun a : ℝ => a^2) hv
  rw [EuclideanSpace.norm_sq_eq,one_pow] at hu
  rw [EuclideanSpace.norm_sq_eq] at hh
  have ht : ∑ i, ‖v i‖^2 ≤ ‖v (target n)‖^2+∑ i, ‖w i‖^2 := by
    have ha : ∑ i, ‖v i‖^2 ≤ ∑ i, ((if i=target n then ‖v (target n)‖^2 else 0)+‖w i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i=target n
      · subst i;simp
      simp [w,hi,projected_support v hi]
    simpa [sum_add_distrib] using ha
  exact ⟨by linarith only [hh,hu,ht],(single_le_sum (f := fun i => ‖v i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)).trans_eq hu⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
