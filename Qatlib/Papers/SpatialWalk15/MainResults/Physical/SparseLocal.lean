/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Suppression of triangles and short paths in the sparse family

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε : ℝ}

/-- Expected number of candidate three-step paths between two given
sites. The same bound tests for a short return at a single site. -/
theorem rare_three (hm : 0 < m) :
    (order m:ℝ)^2*(density m:ℝ)^3 = small m^80 := by
  rw [order_real,density_eq hm,small_pow]
  field_simp

/-- At most a small fraction of possible marks belong to any triangle. -/
theorem few_triangles (ha : 0 < a) :
    Likely (fun m G => tally (fun i => ¬ TriangleFreeAt G i) < a*order m) := by
  have hu : Tendsto (fun m => small m^80/a) atTop (𝓝 0) := by
    simpa using (small_limit.pow 80).div_const a
  apply likely_of_bound hu
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hn : 0 < Fintype.card (Site m) := by simpa [Site] using order_pos hm
  have he := few_exceptions hn ha
    (fun (G : Sample m) i => ¬ TriangleFreeAt G i) (triangle_chance (density m))
  simpa only [Site,Fintype.card_fin,rare_three hm] using he

/-- Short connections are rare uniformly for any two predetermined
distinct labels. -/
theorem rare_path (hm : 0 < m) {i j : Site m} (h : i ≠ j) :
    chance (density m) {G : Sample m | ¬ Far G i j} ≤
      small m^112+small m^96+small m^80 := by
  refine (not_far (density m) h).trans_eq ?_
  rw [show Fintype.card (Site m) = order m from Fintype.card_fin _,rare_three hm,density_eq hm,small_pow m 112,small_pow m 96,
    order_real]
  congr 2
  field_simp

/-- A fixed site has no three-step return except with small probability. -/
theorem rare_triangle (hm : 0 < m) (i : Site m) :
    chance (density m) {G : Sample m | ¬ TriangleFreeAt G i} ≤ small m^80 := by
  simpa only [Site,Fintype.card_fin,rare_three hm] using triangle_chance (density m) i

/-- The short-path error tends to zero. -/
theorem path_limit :
    Tendsto (fun m => small m^112+small m^96+small m^80) atTop (𝓝 0) := by
  simpa using ((small_limit.pow 112).add (small_limit.pow 96)).add (small_limit.pow 80)

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
