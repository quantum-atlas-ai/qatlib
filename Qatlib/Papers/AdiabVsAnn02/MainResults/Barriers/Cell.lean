/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.RoofCost
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Dominating every neighboring cell of the compact trial

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- Local quadratic upper control around the selected center. -/
def LocalBound (a t r : ℝ) : Prop :=
  ∀ x, |x-t| ≤ 0.5 → quartic a x-quartic a t ≤ 1.6*r^2*(x-t)^2

/-- A mesh centered at t, with m intervals on each side. -/
def centered (t : ℝ) (m : ℕ) (hh : 0 < h) : Grid :=
  ⟨2*m, t-m*h,h,hh⟩

/-- Upper envelope including both intervals adjacent to node i. -/
def envelope (E r : ℝ) (m i : ℕ) :=
  E+1.6*r/(m:ℝ)^2*(offsetAt m i+1)^2

/-- A cell with index i and one extra mesh width still lies near the
center. The extra width is used by the variational definition itself. -/
theorem cell_radius (hh : 0 < h) (ht : ((m:ℝ)+1)*h ≤ 0.5)
    (hi : i ≤ 2*m) (hx : |x-(centered t m hh).atIndex i| ≤ h) :
    |x-t| ≤ (offsetAt m i+1)*h ∧ (offsetAt m i+1)*h ≤ 0.5 := by
  have hu : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
  have hv : offsetAt m i ≤ m := by
    rw [offsetAt,abs_le]
    constructor <;> linarith only [hu,(show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
  have he : |(centered t m hh).atIndex i-t| = offsetAt m i*h := by
    unfold offsetAt
    rw [show (centered t m hh).atIndex i-t = ((i:ℝ)-m)*h by
      simp only [centered,Grid.atIndex];ring,abs_mul,abs_of_pos hh]
  constructor
  · have hz := abs_sub_le x ((centered t m hh).atIndex i) t
    linarith only [hz,he,hx]
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hv 1) hh.le).trans ht

/-- The local bound suffices on this mesh without assuming a quadratic
comparison on the exterior of the trial support. -/
theorem LocalBound.covers (hb : LocalBound a t r) (hh : 0 < h)
    (hr : 0 < r) (hm : (0:ℝ) < m) (hs : h^2*((m:ℝ)^2*r) = 1)
    (ht : ((m:ℝ)+1)*h ≤ 0.5) :
    (centered t m hh).Covers (time a) (shiftBy (time a))
      (envelope (quartic a t+origin a) r m) := by
  intro i hi
  constructor
  · apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [potential_bound a t,sq_nonneg t]
  intro y hy
  obtain ⟨hu,hv⟩ := cell_radius hh ht hi hy
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2)
    (show 0 ≤ 1.6*r^2 by positivity)
  rw [sq_abs,mul_pow,mul_left_comm (1.6*r^2)] at he
  have hd : 1.6*r^2*h^2 = 1.6*r/(m:ℝ)^2 := by
    rw [eq_div_iff (by positivity)]
    linear_combination 1.6*r*hs
  rw [hd] at he
  rw [← shifted,envelope]
  linarith only [(hb y (hu.trans hv)).trans he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
