/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SegmentAlternate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence to a constant is equivalent to convergence of the simulated duration

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Filter Topology
variable {D m q n : ℕ} {t C a : ℝ}


namespace SegmentParameter

/-- A uniform finite lower bound preventing any zero subsequential limit. -/
theorem nonzero_bound (L : Lists D m q) (ht : 0 ≤ t) (hb : n*t ≤ C) :
    Real.exp (-(2*L.scale*C)) ≤ parameter L n t := by
  rw [←Real.log_le_log_iff (Real.exp_pos _) (positive L ht n),Real.log_exp]
  linarith only [(log_bound L ht n).1,mul_le_mul_of_nonneg_left hb
    (mul_nonneg zero_le_two L.scale_nonneg)]

/-- Under bounded total time and positive scale, convergence to any real number is
equivalent to one common limiting duration. The limit of the parameter is then positive. -/
theorem criterion (L : Lists D m q) (hs : 0 < L.scale)
    {δ : ℕ → ℝ} (ht : ∀ n, 0 ≤ δ n) (hb : ∀ᶠ n in atTop, n*δ n ≤ C) :
    (∃ a : ℝ, Tendsto (fun n => parameter L n (δ n)) atTop (𝓝 a)) ↔
      ∃ t : ℝ, Tendsto (fun n : ℕ => n*δ n) atTop (𝓝 t) := by
  constructor
  · rintro ⟨a,ha⟩
    have hp : Real.exp (-(2*L.scale*C)) ≤ a := by
      apply ge_of_tendsto ha
      filter_upwards [hb] with n hn
      exact nonzero_bound L (ht n) hn
    exact ⟨_,converse L hs ht hb ((Real.exp_pos _).trans_le hp) ha⟩
  · rintro ⟨s,hh⟩
    exact ⟨_,converges L ht hh⟩

/-- A one-qubit, width-one counterexample satisfying the advertised big-O hypothesis. -/
theorem failure :
    (alternating =O[atTop] fun n : ℕ => (1:ℝ)/n) ∧
    ¬ ∃ a : ℝ, Tendsto (fun n => parameter scalarLists n (alternating n)) atTop (𝓝 a) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [one_mul,Real.norm_of_nonneg (inverse n).1,Real.norm_of_nonneg (by positivity)]
    exact (inverse n).2
  · rintro ⟨a,ha⟩
    exact no_limit a ha

end SegmentParameter

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
