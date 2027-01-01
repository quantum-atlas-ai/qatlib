/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Deficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact moments of a symmetric piecewise linear trial

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- The distance to the middle node in mesh units. -/
def offsetAt (m i : ℕ) := |(i:ℝ)-m|

/-- The trial vanishes at both endpoints of the grid of length 2m. -/
def roof (m i : ℕ) := (m:ℝ)-offsetAt m i

/-- Pair the grid points with the same distance from the center, with
only one copy of the center itself. -/
theorem paired (m : ℕ) (F : ℝ → ℝ) :
    ∑ i ∈ range (2*m+1), F (offsetAt m i) =
      2*(∑ j ∈ range (m+1), F j)-F 0 := by
  have ha : (∑ i ∈ range m, F (offsetAt m i)) =
      ∑ i ∈ range m, F ((i+1:ℕ):ℝ) := by
    rw [← sum_range_reflect (fun i => F (offsetAt m i)) m]
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_range.mp hi
    rw [offsetAt,show m-1-i = m-(i+1) by omega,Nat.cast_sub (by omega : i+1 ≤ m),
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  have hb (j : ℕ) : offsetAt m (m+j) = j := by
    simp [offsetAt,abs_of_nonneg]
  rw [show 2*m+1 = m+(m+1) by omega,sum_range_add,ha]
  simp only [hb]
  rw [sum_range_succ' (fun j => F j)]
  simp only [Nat.cast_zero]
  ring

private theorem squares (x : ℝ) (m : ℕ) :
    (∑ j ∈ range (m+1), (x-(j:ℝ))^2) =
      (m+1:ℝ)*x^2-x*m*(m+1)+m*(m+1)*(2*m+1)/6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih];push_cast;ring

private theorem fourth (x : ℝ) (m : ℕ) :
    (∑ j ∈ range m, ((j:ℝ)+1)^2*(x-((j:ℝ)+1))^2) =
      x^2*m*(m+1)*(2*m+1)/6-2*x*(m*(m+1)/2:ℝ)^2+
        m*(m+1)*(2*m+1)*(3*m^2+3*m-1:ℝ)/30 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih];push_cast;ring

/-- Exact mass, including the single central point. -/
theorem roof_mass (m : ℕ) : mass₁ (2*m) (roof m) = (2*(m:ℝ)^3+m)/3 := by
  unfold mass₁ roof
  rw [paired m (fun x => ((m:ℝ)-x)^2),squares]
  ring

/-- Exact moment with one extra mesh cell allowed in the potential
on both sides. The left endpoint of the distance sum is zero. -/
theorem roof_moment (m : ℕ) :
    (∑ i ∈ range (2*m+1), (offsetAt m i+1)^2*roof m i^2) =
      (((m:ℝ)+1)^5-((m:ℝ)+1))/15-(m:ℝ)^2 := by
  unfold roof
  rw [paired m (fun x => (x+1)^2*((m:ℝ)-x)^2)]
  have hs := fourth ((m:ℝ)+1) (m+1)
  simp only [add_sub_add_right_eq_sub] at hs
  rw [hs]
  push_cast
  ring

/-- Both ends are Dirichlet nodes. -/
theorem roof_end (m : ℕ) : Dirichlet (2*m) (roof m) := by
  constructor
  · simp [roof,offsetAt,abs_of_nonneg]
  simp only [roof,offsetAt,two_mul,Nat.cast_add,add_sub_cancel_right]
  rw [abs_of_nonneg (Nat.cast_nonneg _),sub_self]

/-- Every jump has squared size one. -/
theorem roof_jumps (m : ℕ) : jumps (2*m) (roof m) = 2*(m:ℝ) := by
  have hj (i : ℕ) : (roof m (i+1)-roof m i)^2 = 1 := by
    simp only [roof,offsetAt,Nat.cast_add,Nat.cast_one]
    rcases le_or_gt m i with h|h
    · have hp : (m:ℝ) ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+1-m),abs_of_nonneg (sub_nonneg.mpr hp)]
      ring
    have hp : (i:ℝ)+1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (by linarith : (i:ℝ)-m ≤ 0)]
    ring
  simp [jumps,hj]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
