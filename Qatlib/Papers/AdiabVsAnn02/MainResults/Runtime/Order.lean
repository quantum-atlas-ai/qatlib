/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sufficient and necessary exponential schedules for one tracking criterion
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

/-- The same physical projection test has both an exponential lower
obstruction and an exponential upper guarantee. A terminal-only
success criterion is never used to prove the lower implication. -/
theorem time_bounds (hw : Wells q s θ φ) (hq : 3 ≤ q)
    {r : ℝ} (hr : 3*instantonAction q s θ φ < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      (Tracks q n T ε → exp ((n:ℝ)/16320204) ≤ T) ∧
      (exp (n*r) ≤ T → Tracks q n T ε ∧ success q n T ∈ Set.Icc (1-(1/(n:ℝ))^2) 1) := by
  obtain ⟨η,hη,hh⟩ := projection_time hq
  refine ⟨η,hη,?_⟩
  filter_upwards [hh,exponential hw hq hr,
    (ActionRate.mesh (le_refl (atTop : Filter ℕ)) 1).eventually (gt_mem_nhds hη)]
    with n hl hu hn
  intro T hT
  refine ⟨hl T hT,?_⟩
  intro h
  obtain ⟨ht,he⟩ := hu T h
  exact ⟨fun t hx => (ht t hx).trans (le_of_lt hn),he⟩

/-- The full statement has no supplied switching parameter, trial
eigenstate or numerical exponent. The physical run starts at the
uniform state and is tested against its own spectral projection. -/
theorem execution_bounds (hq : 3 ≤ q) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      (Tracks q n T ε → exp ((n:ℝ)/16320204) ≤ T) ∧
      (exp (n*r) ≤ T → Tracks q n T ε ∧ success q n T ∈ Set.Icc (1-(1/(n:ℝ))^2) 1) := by
  obtain ⟨s,θ,φ,hw,hp⟩ := Triple.action hq
  have hr : 3*instantonAction q s θ φ < 3*instantonAction q s θ φ+1 := lt_add_one _
  obtain ⟨η,hη,h⟩ := time_bounds hw hq hr
  exact ⟨η,_,hη,by positivity,h⟩

/-- A fixed action-dependent exponential runtime with any strictly
positive rate surplus drives the exact success probability to one. -/
theorem succeeds (hw : Wells q s θ φ) (hq : 3 ≤ q)
    {r : ℝ} (hr : 3*instantonAction q s θ φ < r)
    {D : ℕ → ℝ} (hD : ∀ᶠ n : ℕ in atTop, exp (n*r) ≤ D n) :
    Tendsto (fun n => success q n (D n)) atTop (𝓝 1) := by
  have he := (exponential hw hq hr).and hD
  have ht := he.mono fun n h => (h.1 (D n) h.2).2
  have hl := ((ActionRate.mesh (le_refl (atTop : Filter ℕ)) 1).pow 2).const_sub 1
  rw [zero_pow (by decide),sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
