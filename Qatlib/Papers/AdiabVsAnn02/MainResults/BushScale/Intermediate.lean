/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit point in the equal-superposition regime
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- A time between the inverse square-root and inverse-size windows. -/
def midway (n : ℕ) := 1-√(√(N n))/N n

/-- The intermediate time remains on the physical side of the endpoint. -/
theorem midway_le (n : ℕ) : midway n ≤ 1 :=
  sub_le_self _ (div_nonneg (sqrt_nonneg _) (size_pos n).le)

/-- The scaled root field at this time is the fourth root of the size. -/
theorem midway_scale (n : ℕ) : driverScale n (midway n) = √(√(N n)) := by
  rw [driverScale,midway,sub_sub_cancel,div_mul_cancel₀ _ (size_pos n).ne']

/-- The width is the reciprocal fourth root, so ordinary-spin defects
are already suppressed. -/
theorem midway_residual (n : ℕ) : residual n (midway n) = 1/√(√(N n)) := by
  have hp := size_pos n
  have he : 0 < √(√(N n)) := by positivity
  rw [eq_div_iff he.ne',residual,midway,sub_sub_cancel,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_eq_iff hp.ne',mul_right_comm,← sq,sq_sqrt (sqrt_nonneg _),
    ← sq,sq_sqrt hp.le,one_mul]

/-- For every supercubic linear duration schedule there is a point on
the actual trajectory where the root is asymptotically in the equal
superposition with all ordinary spins true. -/
theorem uniform_root (hA : Tendsto (fun n => A n/N n^3) atTop atTop) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
      ‖elapsed n 1 (A n) (midway n*A n)-a n • finalState n 1‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => √(√(N n))) atTop atTop := tendsto_sqrt_atTop.comp size_sqrt_top
  refine before_turn hA (Eventually.of_forall midway_le) ?_ ?_
  · simp_rw [midway_residual]
    exact tendsto_const_nhds.div_atTop ht
  simp_rw [midway_scale]
  exact ht

/-- The balanced terminal state has equal positive root amplitudes. -/
theorem balanced_amplitudes (n : ℕ) (c : Fin 2) :
    finalState n 1 (c,fun _ => true) = ((1/√2:ℝ):ℂ) := by
  rw [final_amplitude]
  norm_num [rootNorm]

/-- At zero scaled field only the unique satisfying assignment remains. -/
theorem end_amplitude (n : ℕ) :
    finalState n (turnRatio 1 0) (solution n) = 1 := by
  rw [solution,final_amplitude]
  norm_num [turnRatio,rootNorm]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
