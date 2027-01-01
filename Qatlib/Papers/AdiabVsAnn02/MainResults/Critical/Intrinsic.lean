/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Vanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Critical cutoff and the intrinsic distance scale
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Ratio of an intrinsic distance to its regularized scale. -/
def proportion (F : ℕ → ℝ) (n : ℕ) := F n/level n (F n)

/-- Width ratio at that same regularized scale. -/
def aspect (F : ℕ → ℝ) (n : ℕ) := relative n (level n (F n))

/-- The normalized intrinsic distance lies in the unit interval. -/
theorem proportion_range (hn : 0 ≤ F n) : proportion F n ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < level n (F n) := (core_pos n).trans_le (le_max_left _ _)
  exact ⟨div_nonneg hn hp.le,(div_le_one hp).mpr (le_max_right _ _)⟩

/-- Bounded intrinsic ratio for arbitrary nonnegative sequences. -/
theorem proportion_bound (h : ∀ᶠ n in U, 0 ≤ F n) : Limited U (proportion F) := by
  refine ⟨1,h.mono fun _ hh => ?_⟩
  have he := proportion_range hh
  exact (abs_of_nonneg he.1).trans_le he.2

/-- The width ratio is bounded without a lower bound on the intrinsic scale. -/
theorem aspect_bound (U : Ultrafilter ℕ) (F : ℕ → ℝ) : Limited U (aspect F) := by
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  have he := relative_bound (le_max_left (core n) (F n))
  exact (abs_of_nonneg he.1).trans_le he.2

/-- In the vanishing-width-ratio regime the intrinsic scale sets the cutoff exactly. -/
theorem aspect_zero (h : Tendsto (aspect F) U (𝓝 0)) :
    ∀ᶠ n in U, proportion F n = 1 := by
  have he := (h.pow 2).const_mul 5
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (transition n (F n)).resolve_right hn.ne

/-- The width ratio and intrinsic distance ratio cannot both vanish. -/
theorem scales_nonzero (h : Tendsto (aspect F) U (𝓝 0))
    (he : Tendsto (proportion F) U (𝓝 0)) : False := by
  have hh : Tendsto (proportion F) U (𝓝 1) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (aspect_zero h))
  exact zero_ne_one (tendsto_nhds_unique he hh)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
