/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.FiniteWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Terminal intervals of diverging thickness
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- In a growing terminal interval the first and last candidate weight
layers are separated by a bounded multiple of its physical thickness. -/
theorem wide_span (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Tendsto (thickness S) U atTop) :
    Limited U (fun n => length (P n) (J n)/thickness S n) := by
  have hs : Limited U (fun n => √(N n)*(√(pos n (P n))-√(pos n (J n)))) := by
    apply ((end_confined g e.sites.1).sub (end_confined g e.sites.2.2)).le
    filter_upwards [e.ordered,g.pair] with n hh hv
    have he := pos_antitone n (hh.1.trans hh.2.1)
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (sqrt_le_sqrt he)))]
    exact (mul_le_mul_of_nonneg_left (dev_order hv.pos.le he) (sqrt_nonneg (N n))).trans_eq
      (mul_sub _ _ _)
  have hi := end_root_scale g ht (end_position g e.sites.1) (end_confined g e.sites.1)
  have hj := end_root_scale g ht (end_position g e.sites.2.2) (end_confined g e.sites.2.2)
  apply ((hs.mul (limited (hi.add hj))).add (limited ((fixed U 1).div_top ht))).congr
  filter_upwards [e.data,g.pair] with n hh hn
  have hp := sub_pos.mpr hn.stop
  have hr := sqrt_pos.mpr (size_pos n)
  rw [length,length_product hh.first.1 hh.last.1,thickness]
  field_simp

/-- Each position in the interval, even before checking physicality,
is asymptotic to the square of the transverse parameter. -/
theorem wide_relative (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) (hi : Soft U S (fun _ => 1) X I)
    (hk : Limited U (fun n => ((K n:ℝ)-I n)/thickness S n)) :
    Tendsto (fun n => pos n (K n)/(1-S n)^2) U (𝓝 1) := by
  have hx := end_root_scale g ht (end_position g hi) (end_confined g hi)
  have he := (hx.pow 2).sub (hk.div_top ht)
  rw [one_pow,sub_zero] at he
  apply he.congr'
  filter_upwards [hi.valid,g.pair] with n hn hh
  have hp := sub_pos.mpr hh.stop
  have hr := size_pos n
  rw [div_pow,sq_sqrt (pos_range hn).1.le,
    show ((K n:ℝ)-I n)/thickness S n/thickness S n =
      ((K n:ℝ)-I n)/thickness S n^2 by
        have hh' : 0 < thickness S n := mul_pos hp (sqrt_pos.mpr hr)
        field_simp,thickness_sq]
  field_simp
  linarith only [grid_difference n (I n) (K n)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
