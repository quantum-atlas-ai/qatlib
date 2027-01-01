/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CycleRow
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CycleZero
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.DoublingGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact decomposition of the planar first moment into one-dimensional sums

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- Reindexing the finite cyclic Fourier grid by the integers 0 through n−1. -/
theorem cycle_sum_range (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    ∑ j : ZMod n, f j.val = ∑ j ∈ range n, f j := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (ZMod.finEquiv (k+1)).toEquiv _ _ fun _ => rfl).symm

theorem square_sum_rows (n : ℕ) [NeZero n] :
    (n:ℝ)^2 * latSum1 n 2 =
      ∑ i : ZMod n, ∑ j : ZMod n, (cycleEnergy i + cycleEnergy j)⁻¹ := by
  rw [← mean_sum_all,← Fintype.sum_prod_type
    (f:=fun p : ZMod n × ZMod n => (cycleEnergy p.1 + cycleEnergy p.2)⁻¹)]
  exact Fintype.sum_equiv (finTwoArrowEquiv (ZMod n)) _ _ fun v => by
    rw [spectrum_split,Fin.sum_univ_two]
    rfl

/-- The regular part of the row kernel, before the factor accounting
for winding around the other periodic axis. -/
def sliceWeight (x : ℝ) := rowWeight (sin (π*x))

def sliceTail (n : ℕ) (x : ℝ) := rowTail n (sin (π*x))

theorem sine_inside {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
      (mul_lt_of_lt_one_right pi_pos h1)

theorem row_sine_pos {k : ℕ} (hk : k ∈ Ico 1 n) :
    0 < sin (π*((k:ℝ)/n)) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact sine_inside (div_pos hp hn) ((div_lt_one hn).mpr (by exact_mod_cast hu))

theorem planar_rows_scaled (n : ℕ) [NeZero n] :
    (n:ℝ)^2 * latSum1 n 2 = ((n:ℝ)^2 - 1)/12 +
      ∑ k ∈ Ico 1 n, (n:ℝ) * sliceWeight ((k:ℝ)/n) * (1 + 2*sliceTail n ((k:ℝ)/n)) := by
  let f (k : ℕ) := ∑ j : ZMod n, (4*sin (π*((k:ℝ)/n))^2 + cycleEnergy j)⁻¹
  have hh : (n:ℝ)^2 * latSum1 n 2 = ∑ k ∈ range n, f k := by
    rw [square_sum_rows,← cycle_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [cycleEnergy_sin,mul_div_assoc]
  have h0 : f 0 = ((n:ℝ)^2-1)/12 := by simpa [f] using cycle_inverse_sum n
  rw [hh,← sum_range_add_sum_Ico f (NeZero.pos n),sum_range_one,h0]
  congr 1
  exact sum_congr rfl fun _ hk => cycle_row n (row_sine_pos hk)

/-- A one-dimensional formula for (42) at every positive side length. -/
theorem planar_rows (n : ℕ) [NeZero n] :
    latSum1 n 2 = (1 - ((n:ℝ)^2)⁻¹)/12 +
      (∑ k ∈ Ico 1 n, sliceWeight ((k:ℝ)/n)) / n +
      (∑ k ∈ Ico 1 n, 2 * sliceWeight ((k:ℝ)/n) * sliceTail n ((k:ℝ)/n)) / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  apply mul_left_cancel₀ (sq_pos_of_pos hn).ne'
  rw [planar_rows_scaled,add_assoc,mul_add]
  congr 1
  · field_simp
  · rw [← add_div,← sum_add_distrib,sum_div,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
