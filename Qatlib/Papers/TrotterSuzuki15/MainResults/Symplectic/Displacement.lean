/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A pulse-displacement bound independent of the signed durations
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

/-- The normalized state on full two-mode L². -/
def input : Hilbert 2 := inclusion 2 state

/-- Normalization holds in the physical space itself. -/
theorem input_norm : ‖input‖ = 1 := normalized

/-- A vector killed by an actual quadratic generator is fixed
by every pulse of its physical group, at arbitrary signed times. -/
theorem stationary {A : Operator (Wave 2)} (ha : A ∈ algebra 2)
    {v : Wave 2} (hv : A v = 0) {U : ℝ → Gate (Hilbert 2)} (hu : Solves A U)
    (t : ℝ) : U t (inclusion 2 v) = inclusion 2 v := by
  obtain ⟨g,rfl⟩ := physical_groups 2 _ ha
  have hd (s : ℝ) : HasDerivAt (fun u => g.act u v) 0 s := by
    simpa only [hv,map_zero] using g.velocity v s
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [orbit_agrees hu,he,g.zero]

/-- With a fixed point nearby, a unitary cannot move the
original vector more than twice the distance to that point. -/
theorem near_fixed (G : Gate (Hilbert 2)) (x y : Hilbert 2) (hy : G y = y) :
    dist (G x) x ≤ 2*dist y x := by
  have hd := dist_triangle (G x) (G y) x
  rw [LinearIsometryEquiv.dist_map,hy,dist_comm x y] at hd
  simpa only [two_mul] using hd

/-- A bound on single-pulse displacement propagates through
arbitrary finite products. All signs and repeated factors count. -/
theorem word_move (w : List (Gate (Hilbert 2))) (x : Hilbert 2) (r : ℝ)
    (h : ∀ G ∈ w, dist (G x) x ≤ r) : dist (product w x) x ≤ w.length*r := by
  induction w with
  | nil => simp [product]
  | cons G w ih =>
    have he := ih fun F hF => h F (List.mem_cons_of_mem _ hF)
    rw [product,LinearIsometryEquiv.trans_apply,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    refine (dist_triangle _ (G x) _).trans ?_
    rw [LinearIsometryEquiv.dist_map]
    exact add_le_add he (h G List.mem_cons_self)

/-- Uniform over the entire real duration parameter, any pulse
from the two directions moves the normalized input very little. -/
theorem one_move {g : Flow (Wave 2)} (hg : g.gen = shear)
    {s : ℝ} (hs : 0 < s) {G : Gate (Hilbert 2)} (h : Allowed (pair s) G) :
    dist (G input) input ≤ 2*dist (inclusion 2 (g.act s state)) input := by
  obtain ⟨A,ha,t,U,⟨hu,_,rfl⟩,_⟩ := h
  have ha' := pair_mem s A ha
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · have he : U t input = input :=
      stationary ha' (by rw [LinearMap.smul_apply,angular_state,smul_zero]) hu t
    rw [he,dist_self]
    positivity
  exact near_fixed _ _ _ (stationary ha' (tilted_zero hg hs) hu t)

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
