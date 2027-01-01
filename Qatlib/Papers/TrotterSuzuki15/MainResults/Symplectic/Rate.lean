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
# A reciprocal lower bound for all time choices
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

/-- Displacement of the tilted packet is at most linear in the
shear time by the actual strong derivative on the domain. -/
theorem tilt_dist {g : Flow (Wave 2)} (hg : g.gen = shear)
    {s : ℝ} (hs : 0 ≤ s) : dist (inclusion 2 (g.act s state)) input ≤ ‖shear state‖*s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (C := ‖shear state‖) (fun t _ => (g.velocity state t).hasDerivWithinAt)
    (fun t _ => by rw [LinearIsometryEquiv.norm_map,hg]) s (right_mem_Icc.mpr hs)
  rw [g.zero,sub_zero] at h
  rw [input,dist_eq_norm,← map_sub,← norm_wave]
  exact h

/-- A common lower bound on error valid for every signed
duration word of the two permitted generators. -/
theorem finite_bound {U : ℝ → Gate (Hilbert 2)} (t : ℝ)
    {s : ℝ} (hs : 0 < s) {w : List (Gate (Hilbert 2))}
    (hw : ∀ G ∈ w, Allowed (terms (arrays s)) G) :
    dist (U t input) input ≤ ‖U t input - product w input‖ +
      w.length * (2*‖shear state‖*s) := by
  obtain ⟨g,hg⟩ := physical_groups 2 shear shear_mem
  rw [arrays_terms] at hw
  rw [← dist_eq_norm]
  refine (dist_triangle _ (product w input) _).trans (add_le_add le_rfl ?_)
  apply word_move
  intro G hG
  rw [mul_assoc]
  exact (one_move hg hs (hw G hG)).trans
    (mul_le_mul_of_nonneg_left (tilt_dist hg hs.le) (by norm_num))

/-- At a fixed positive time and precision every successful
product must have at least c/s pulses, for one fixed c>0.
The input and the full-orbit unweighted height remain fixed. -/
theorem reciprocal :
    ∃ (U : ℝ → Gate (Hilbert 2)) (t ε m c : ℝ), Solves cross U ∧
      0 < t ∧ 0 < ε ∧ 1 ≤ m ∧ ε ≤ m*t ∧ 0 < c ∧
      ‖input‖ = 1 ∧ input ∈ heightClass U t m ∧
      ∀ s : ℝ, 0 < s → ∀ w : List (Gate (Hilbert 2)),
        (∀ G ∈ w, Allowed (terms (arrays s)) G) →
        ‖U t input - product w input‖ ≤ ε → c/s ≤ w.length := by
  obtain ⟨U,hu,_⟩ := target_exists
  obtain ⟨t,ht,hd⟩ := moves hu
  obtain ⟨m,hm,hv⟩ := fixed_height hu t
  let d := dist (U t input) input
  have hd' : 0 < d := hd
  have hm' := zero_lt_one.trans_le hm
  let K := 2*‖shear state‖+1
  have hk : 0 < K := by unfold K;positivity
  refine ⟨U,t,min (d/2) (m*t),m,(d/2)/K,hu,ht,by positivity,hm,min_le_right _ _,
    by positivity,input_norm,hv,fun s hs w hw he => ?_⟩
  rw [div_le_iff₀ hs,div_le_iff₀ hk]
  have hb := finite_bound (U := U) t hs hw
  have hz : ‖U t input - product w input‖ ≤ d/2 := he.trans (min_le_left _ _)
  unfold K d at ⊢
  unfold d at hz
  linarith only [hz,hb,show 0 ≤ (w.length:ℝ)*s by positivity]

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
