/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Transfer
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform transfer margin chosen before the lattice size
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- Maximum of the row error and the combined error in both bonds. -/
def budget (q : ℕ) (a b c L : ℝ) :=
  max (rowConstant q a b) (2*bondConstant q a b c)+transferConstant q a b c L

/-- This choice of H depends only on the fixed scalar parameters.
It gives a strict margin for both signs of the wave. -/
def Suitable (q : ℕ) (t a b c L H : ℝ) :=
  1 ≤ H ∧ 2*L*budget q a b c L < 2*(1-t)*c*H

/-- A single large constant suffices, since the left side of the
margin condition is independent of the smoothing scale. -/
theorem suitable (q : ℕ) (ht : t < 1) (a b : ℝ) (hc : 0 < c) (L : ℝ) :
    ∃ H, Suitable q t a b c L H := by
  have hp := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) (sub_pos.mpr ht)) hc
  obtain ⟨H,hH⟩ := exists_gt (max 1 (2*L*budget q a b c L/(2*(1-t)*c)))
  exact ⟨H,((le_max_left _ _).trans_lt hH).le,
    (div_lt_iff₀' hp).mp ((le_max_right _ _).trans_lt hH)⟩

/-- The positive gain beats the full error in a scaled row comparison. -/
theorem Suitable.gain (hh : Suitable q t a b c L H) (ht : t < 1)
    (hc : 0 < c) (hu : u ∈ band c) (hL : 0 < L)
    (h : Scale H n d) {z : ℝ} (hz : d^2 ≤ 4*L*z) :
    budget q a b c L/n < 2*bond t u*z := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.1;omega)
  have he := div_lt_div_of_pos_right hh.2 hn
  rw [mul_div_assoc,mul_div_assoc (2*(1-t)*c),← h.2.2.2.2.2] at he
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*L)
  refine he.trans_le ?_
  apply (mul_le_mul_of_nonneg_right (bond_lower ht hc hu) (sq_nonneg d)).trans
  apply (mul_le_mul_of_nonneg_left hz (bond_pos ht (interior hc hu)).le).trans_eq
  ring

/-- A common estimate for the upper and lower errors of the diagonal
and the upper error of the sum of the two kinetic terms. -/
theorem Frame.combined (hw : Wells q t θ φ) (hf : Frame q n s t (weight θ) (weight φ) x)
    (hc : 0 < c) (hu : position n i ∈ band c) :
    let B := bond t (position n i)
    let p := momentum q t (position n i)
    let M := max (rowConstant q (weight θ) (weight φ))
      (2*bondConstant q (weight θ) (weight φ) c)
    |excess q n i s x-2*B*cosh p| ≤ M/n ∧
      prevBond n i s+nextBond n i s ≤ 2*B*cosh p+M/n := by
  intro B p M
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := hf.1;omega)
  have hi := interior hc hu
  have hi' : i ≤ n := Nat.cast_le (α := ℝ) |>.mp ((div_le_one hn).mp hi.2.le)
  have he : 2*B*cosh p = ActionRate.onsite q t (position n i)-bottom q t :=
    (eikonal q hw.1.2 hi).symm
  constructor
  · rw [he]
    exact (hf.row hw hi').trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  have h₁ := (abs_le.mp (hf.left hc hu)).2
  have h₂ := (abs_le.mp (hf.right hc hu)).2
  have h₃ : 2*bondConstant q (weight θ) (weight φ) c/n ≤ M/n :=
    div_le_div_of_nonneg_right (le_max_right _ _) hn.le
  have h₄ := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (bond_pos hw.1.2 hi).le)
    (one_le_cosh p)
  rw [mul_div_assoc] at h₃
  unfold B
  linarith only [h₁,h₂,h₃,h₄]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
