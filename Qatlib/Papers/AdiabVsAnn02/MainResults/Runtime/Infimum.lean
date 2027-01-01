/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential order of the infimum of admissible tracking times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- Physical durations meeting the uniform projection tolerance.
No monotonicity in duration is assumed. -/
def durations (q n : ℕ) (ε : ℝ) := {T : ℝ | 0 < T ∧ Tracks q n T ε}

/-- Infimum of all durations meeting this tolerance. Statements about
this value below include a nonempty-set guarantee. -/
def leastTime (q n : ℕ) (ε : ℝ) := sInf (durations q n ε)

/-- Weaker tolerances preserve admissibility of a given run. -/
theorem Tracks.relax {δ : ℝ} (h : Tracks q n T ε) (he : ε ≤ δ) : Tracks q n T δ :=
  fun t ht => (h t ht).trans he

/-- Both exponential bounds hold for a whole range of accuracies,
from reciprocal error to a fixed positive constant. -/
theorem time_interval (hw : Wells q s θ φ) (hq : 3 ≤ q)
    {r : ℝ} (hr : 3*instantonAction q s θ φ < r) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ η ∧
      ∀ ε ∈ Set.Icc (1/(n:ℝ)) η, exp (n*r) ∈ durations q n ε ∧
        leastTime q n ε ∈ Set.Icc (exp ((n:ℝ)/16320204)) (exp (n*r)) := by
  obtain ⟨δ,hδ,hh⟩ := projection_time hq
  let η := min δ (1/2)
  have hη : η ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min hδ (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨η,hη,?_⟩
  filter_upwards [hh,exponential hw hq hr,
    (ActionRate.mesh (le_refl (atTop : Filter ℕ)) 1).eventually (gt_mem_nhds hη.1)]
    with n hl hu hn
  refine ⟨le_of_lt hn,?_⟩
  intro ε he
  have ht : exp (n*r) ∈ durations q n ε := ⟨exp_pos _,(hu _ le_rfl).1.relax he.1⟩
  have h₁ : ∀ T ∈ durations q n ε, exp ((n:ℝ)/16320204) ≤ T :=
    fun T h => hl T h.1 (h.2.relax (he.2.trans (min_le_left _ _)))
  exact ⟨ht,le_csInf ⟨_,ht⟩ h₁,csInf_le ⟨_,h₁⟩ ht⟩

/-- The logarithm of the best admissible time grows linearly in n.
This holds at every sufficiently small fixed positive tolerance. -/
theorem log_time (hq : 3 ≤ q) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Set.Ioc (0:ℝ) η,
      ∀ᶠ n : ℕ in atTop, (durations q n ε).Nonempty ∧
        log (leastTime q n ε) ∈ Set.Icc ((n:ℝ)/16320204) (n*r) := by
  obtain ⟨s,θ,φ,hw,hp⟩ := Triple.action hq
  have hr : 3*instantonAction q s θ φ < 3*instantonAction q s θ φ+1 := lt_add_one _
  obtain ⟨η,hη,hh⟩ := time_interval hw hq hr
  refine ⟨η,hη,3*instantonAction q s θ φ+1,by positivity,?_⟩
  intro ε he
  filter_upwards [hh,(ActionRate.mesh (le_refl (atTop : Filter ℕ)) 1).eventually
    (gt_mem_nhds he.1)] with n h hn
  obtain ⟨ht,hl,hu⟩ := h.2 ε ⟨le_of_lt hn,he.2⟩
  have h₁ := log_le_log (exp_pos _) hl
  have h₂ := log_le_log ((exp_pos _).trans_le hl) hu
  rw [log_exp] at h₁ h₂
  exact ⟨⟨_,ht⟩,h₁,h₂⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
