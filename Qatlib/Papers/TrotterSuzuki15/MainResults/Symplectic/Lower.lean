/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Displacement
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Separation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Arrays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of uniformity when active direction coefficients are unrestricted
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- As the tilt tends to zero, every product of a bounded
number of permitted pulses approaches the identity on this input.
The convergence is uniform in all signed durations. -/
theorem little (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w : List (Gate (Hilbert 2)), w.length ≤ n →
      (∀ G ∈ w, Allowed (pair s) G) → dist (product w input) input < δ := by
  obtain ⟨g,hg⟩ := physical_groups 2 shear shear_mem
  let d := fun s => dist (inclusion 2 (g.act s state)) input
  have he (s) : d s = dist (g.act s state) state := by
    rw [show d s = dist (inclusion 2 (g.act s state)) (inclusion 2 state) from rfl,
      dist_eq_norm,← map_sub,← norm_wave,dist_eq_norm]
  have ht : Tendsto d (𝓝 0) (𝓝 0) := by
    rw [show d = (fun s => dist (g.act s state) state) from funext he]
    simpa only [g.zero,dist_self] using!
      ((g.velocity state 0).continuousAt.tendsto.dist (tendsto_const_nhds (x := state)))
  have hm := (ht.const_mul 2).const_mul (n:ℝ)
  rw [mul_zero,mul_zero] at hm
  have hs := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) hm).eventually
    (gt_mem_nhds hd)
  filter_upwards [hs,self_mem_nhdsWithin] with s hs hpos w hw h
  have h₁ := word_move w input (2*d s) fun G hG => one_move hg hpos (h G hG)
  have hd' : 0 ≤ d s := dist_nonneg
  exact (h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity))).trans_lt hs

/-- There is no common pulse budget over unrestricted quadratic
coefficient lists. Two modes, two active terms, a normalized
Schwartz input, the sum, positive time, precision and full-orbit
monomial height can all be fixed. The coefficients vary. -/
theorem no_uniform_budget :
    ∃ (U : ℝ → Gate (Hilbert 2)) (t ε m : ℝ), Solves cross U ∧
      0 < t ∧ 0 < ε ∧ 1 ≤ m ∧ ε ≤ m*t ∧ ‖input‖ = 1 ∧ input ∈ heightClass U t m ∧
      ∀ n : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ), (arrays s).length = 2 ∧
        (terms (arrays s)).sum = cross ∧
        ∀ w : List (Gate (Hilbert 2)), w.length ≤ n →
          (∀ G ∈ w, Allowed (terms (arrays s)) G) → ε < ‖U t input - product w input‖ := by
  obtain ⟨U,hu,_⟩ := target_exists
  obtain ⟨t,ht,hd⟩ := moves hu
  obtain ⟨m,hm,hv⟩ := fixed_height hu t
  let d := dist (U t input) input
  have hd' : 0 < d := hd
  have hm' := zero_lt_one.trans_le hm
  refine ⟨U,t,min (d/2) (m*t),m,hu,ht,by positivity,hm,min_le_right _ _,input_norm,hv,
    fun n => ?_⟩
  filter_upwards [little n (show 0 < d/2 by positivity)] with s hs
  rw [arrays_length,arrays_terms,sum_pair]
  refine ⟨rfl,rfl,fun w hw hh => ?_⟩
  rw [← dist_eq_norm]
  have h₁ : d ≤ dist (U t input) (product w input) + dist (product w input) input :=
    dist_triangle _ _ _
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [h₁,hs w hw hh])

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
