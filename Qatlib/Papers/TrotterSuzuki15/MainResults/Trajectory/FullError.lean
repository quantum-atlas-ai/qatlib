/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Schedule
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accuracy of the untruncated oscillator simulation for the prescribed count
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- For a fixed pulse list the finite-dimensional residual disappears
along D=m+2n. The resulting estimate is on the actual infinite-space
unitary product, with no truncation in its intermediate states. -/
theorem full_error {m : ℕ} {v : State} (hv : Low m v) (hn : ‖v‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {r : ℕ} (hr : 0 < r)
    (hρ : ratio (blockLength k) (t/r) 2 ≤ 12/125) :
    ‖run (schedule k t r) v - target t v‖ ≤
      blockLength k * ((ratio (blockLength k) (t/r) 2)^(2*(k+1))*2*((m:ℝ)+2)) * t := by
  let f := fun n : ℕ => m+2*n
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono
    (f := fun n : ℕ => n) (fun n => by unfold f; omega) tendsto_id
  have hu := (((schedule_limit k t r v).comp hf).sub_const (target t v)).norm
  let C := (ratio (blockLength k) (t/r) 2)^(2*(k+1))*2*((m:ℝ)+2)
  have he := (((residual_limit m _ (by positivity) hρ).add_const C).const_mul
    (blockLength k:ℝ)).mul_const t
  rw [zero_add] at he
  refine le_of_tendsto_of_tendsto hu he ?_
  filter_upwards [eventually_ge_atTop (2*(k+1))] with n hn'
  have hd : m+1 ≤ f n := by unfold f; omega
  simp only [Function.comp_apply,lift_eq,← target_pad hv hd t,← map_sub,norm_pad]
  exact cutoff_error hv hn ht k hr (by linarith) hn' le_rfl

open SourceTermCount

/-- The infinite harmonic circuit with the source count at structure
bound 2 and height m+2 attains precision ε on every normalized state
in the first m levels. Its exact duration list is independent of v. -/
theorem oscillator_accuracy {m : ℕ} {v : State} (hv : Low m v) (hn : ‖v‖ ≤ 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hyt : ε ≤ ((m:ℝ)+2)*t)
    (k : ℕ) {r : ℕ} (hr : 0 < r)
    (h : sourceSegmentReal (k+1) 2 2 ((m:ℝ)+2) t ε ≤ r) :
    ‖target t v - run (schedule k t r) v‖ ≤ ε := by
  have hs : sourceSegmentReal (k+1) ((2:ℕ):ℝ) 2 ((m:ℝ)+2) t ε ≤ r := by simpa using h
  have hρ : ratio (blockLength k) (t/r) 2 ≤ 12/125 :=
    ratio_bound k (by decide) (by norm_num) (by positivity) ht hε hyt hr hs
  have hg := scaled_ratio k (by decide) (by positivity) ht hε hr hs
  let N := blockLength k
  let ρ := ratio N (t/r) 2
  have h0 : 0 ≤ ρ := by unfold ρ ratio; positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 0 < N by unfold N blockLength; positivity)
  have hu := absorb_macro k 2 h0 (by positivity : 0 ≤ (m:ℝ)+2) ht.le hε
    (hg.trans (by norm_num))
  rw [norm_sub_rev]
  refine (full_error hv hn ht.le k hr hρ).trans ?_
  calc
    _ = 2*N * ρ^(2*(k+1)) * (((m:ℝ)+2)*t) := by unfold ρ N; ring
    _ ≤ 4*(N:ℝ)^2 * ρ^(2*(k+1)) * (((m:ℝ)+2)*t) := by
      gcongr <;> nlinarith
    _ ≤ _ := hu

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
