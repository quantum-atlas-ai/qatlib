/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicMode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Remainder bounds on compact parts of a real characteristic

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {S : Set ℝ} {F P Q R : ℝ → ℝ}

private theorem forward_mvt (ho : Set.OrdConnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (hf : ∀ z ∈ S, HasDerivAt F (P z) z) :
    ∃ z ∈ S, |z-x| ≤ |y-x| ∧ |z-y| ≤ |y-x| ∧ F y-F x = (y-x)*P z := by
  have hi := ho.1 hx hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F P hxy
    (fun _ hu => (hf _ (hi hu)).continuousAt.continuousWithinAt)
    (fun _ hu => hf _ (hi (Set.Ioo_subset_Icc_self hu)))
  rw [eq_div_iff (sub_pos.mpr hxy).ne',mul_comm] at he
  refine ⟨z,hi (Set.Ioo_subset_Icc_self hz),?_,?_,he.symm⟩ <;>
    rw [abs_of_pos (sub_pos.mpr hxy),abs_le] <;>
    constructor <;> linarith only [hz.1,hz.2]

/-- An intermediate sample controls the increment in either direction. -/
theorem mean_step (ho : Set.OrdConnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hf : ∀ z ∈ S, HasDerivAt F (P z) z) :
    ∃ z ∈ S, |z-x| ≤ |y-x| ∧ F y-F x = (y-x)*P z := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,hl,_,he⟩ := forward_mvt ho hx hy h hf
    exact ⟨z,hz,hl,he⟩
  · exact ⟨x,hx,le_rfl,by simp⟩
  obtain ⟨z,hz,_,hr,he⟩ := forward_mvt ho hy hx h hf
  refine ⟨z,hz,hr.trans_eq (abs_sub_comm _ _),?_⟩
  linarith only [he]

/-- First-order expansion with a uniform quadratic error. -/
theorem first_bound (ho : Set.OrdConnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hf : ∀ z ∈ S, HasDerivAt F (P z) z) (hp : ∀ z ∈ S, HasDerivAt P (Q z) z)
    (hb : ∀ z ∈ S, |Q z| ≤ C) :
    |F y-F x-(y-x)*P x| ≤ C*|y-x|^2 := by
  have hd : ∀ z ∈ S, HasDerivAt (fun u => F u-u*P x) (P z-P x) z := by
    intro z hz
    simpa only [one_mul] using! (hf z hz).sub ((hasDerivAt_id' z).mul_const (P x))
  obtain ⟨z,hz,hl,he⟩ := mean_step ho hx hy hd
  obtain ⟨w,hw,_,hw'⟩ := mean_step ho hx hz hp
  have he' : F y-F x-(y-x)*P x = (y-x)*(P z-P x) := by linarith only [he]
  rw [he',hw',abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hl (hb w hw) (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg (y-x))).trans_eq
  ring

/-- The action requires one more order because its exponent is divided by h. -/
theorem second_bound (ho : Set.OrdConnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hf : ∀ z ∈ S, HasDerivAt F (P z) z) (hp : ∀ z ∈ S, HasDerivAt P (Q z) z)
    (hq : ∀ z ∈ S, HasDerivAt Q (R z) z) (hc : 0 ≤ C) (hb : ∀ z ∈ S, |R z| ≤ C) :
    |F y-F x-(y-x)*P x-(y-x)^2*Q x/2| ≤ C*|y-x|^3 := by
  have hd : ∀ z ∈ S, HasDerivAt (fun u => F u-u*P x-(u-x)^2*Q x/2)
      (P z-P x-(z-x)*Q x) z := by
    intro z hz
    have hi := hasDerivAt_id' z
    convert ((hf z hz).sub (hi.mul_const (P x))).sub
      ((((hi.sub_const x).pow 2).mul_const (Q x)).div_const 2) using 1
    norm_num
    ring
  obtain ⟨z,hz,hl,he⟩ := mean_step ho hx hy hd
  have hb' := first_bound ho hx hz hp hq hb
  have he' : F y-F x-(y-x)*P x-(y-x)^2*Q x/2 =
      (y-x)*(P z-P x-(z-x)*Q x) := by linarith only [he]
  rw [he',abs_mul]
  have hu := hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl 2) hc)
  apply (mul_le_mul_of_nonneg_left hu (abs_nonneg (y-x))).trans_eq
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
