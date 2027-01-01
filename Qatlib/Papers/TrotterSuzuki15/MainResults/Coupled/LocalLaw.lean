/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local group law from strong solutions on the common invariant domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {Y : Operator D} {W : ℝ → Gate D}

/-- The generator of a local isometric path is skew at the
origin, without assuming an invariant exact group in advance. -/
theorem Short.skew (h : Short W Y) : Skew Y := by
  intro x y
  have hd := h.2 0 (by norm_num)
  have hp := (hd x).inner ℂ (hd y)
  simp only [h.1,LinearIsometryEquiv.coe_one,id_eq,LinearIsometryEquiv.inner_map_map] at hp
  exact eq_neg_of_add_eq_zero_left (hp.unique (hasDerivAt_const 0 _))

/-- Two strong trajectories of the same skew equation that start
at the same input have equal endpoints. The interval is traversed
at any real speed, including backwards. -/
theorem same_endpoint (hy : Skew Y) {a : ℝ} {f g : ℝ → D}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (a • Y (f x)) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (a • Y (g x)) x)
    (he : f 0 = g 0) : f 1 = g 1 := by
  let u := fun s => f s - g s
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt u (a • Y (u x)) x := by
    simpa only [u,map_sub,smul_sub] using! (hf x hx).sub (hg x hx)
  let p := fun s => inner ℂ (u s) (u s)
  have hz (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt p 0 x := by
    have hh := (hd x hx).inner ℂ (hd x hx)
    rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,hy (u x) (u x),smul_neg,neg_add_cancel] at hh
    exact hh
  have hp : p 1 = p 0 :=
    constant_of_has_deriv_right_zero (fun x hx => (hz x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hz x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      1 (right_mem_Icc.mpr zero_le_one)
  have h₀ : p 0 = 0 := by simp only [p,u,he,sub_self,inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hp.trans h₀))

/-- Along the line joining two allowed times all intermediate
times stay in the same short interval. -/
theorem interpolated {s t u : ℝ} (ht : |t| ≤ 1/2) (hst : |s+t| ≤ 1/2)
    (hu : u ∈ Icc (0:ℝ) 1) : |u*s+t| ≤ 1/2 := by
  rw [show u*s+t = u*(s+t)+(1-u)*t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hst hu.1)
    (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu.2))).trans_eq (by ring)

/-- The local solution obeys the group law whenever the two
summands and their sum are in the common short interval. -/
theorem Short.add (h : Short W Y) {s t : ℝ} (hs : |s| ≤ 1/2)
    (ht : |t| ≤ 1/2) (hst : |s+t| ≤ 1/2) : W (s+t) = W s * W t := by
  apply LinearIsometryEquiv.ext
  intro v
  let f := fun u => W (u*s+t) v
  let g := fun u => W (u*s) (W t v)
  have hf (u) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt f (s • Y (f u)) u := by
    have hm : HasDerivAt (fun x => x*s+t) s u := by
      simpa using ((hasDerivAt_id' u).mul_const s).add_const t
    exact (h.2 _ (interpolated ht hst hu) v).scomp u hm
  have hg (u) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt g (s • Y (g u)) u := by
    have hm : HasDerivAt (fun x => x*s) s u := by simpa using (hasDerivAt_id' u).mul_const s
    have hx : |u*s| ≤ 1/2 := by
      rw [abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hs
    exact (h.2 _ hx (W t v)).scomp u hm
  have he := same_endpoint h.skew hf hg (by simp [f,g,h.1])
  simpa only [f,g,one_mul] using! he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
