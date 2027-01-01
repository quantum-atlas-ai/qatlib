/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The doubled interval remains inside the boundary region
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

/-- Kinematic limits at a layer of the extended terminal interval. -/
structure Outer (U : Ultrafilter ℕ) (S : ℕ → ℝ) (K : ℕ → ℕ) : Prop where
  /-- The layer is physical. -/
  valid : ∀ᶠ n in U, K n ≤ n
  /-- Its position goes to the all-true endpoint. -/
  position : Tendsto (fun n => pos n (K n)) U (𝓝 0)
  /-- Its square root is asymptotic to the transverse coefficient. -/
  root : Tendsto (fun n => √(pos n (K n))/(1-S n)) U (𝓝 1)

/-- A bounded displacement in units of thickness preserves all three properties. -/
theorem wide_outer (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) (hi : Soft U S (fun _ => 1) X I)
    (hk : Limited U (fun n => ((K n:ℝ)-I n)/thickness S n)) : Outer U S K := by
  have he := wide_relative g ht hi hk
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub g.time
  rw [sub_self] at hc
  have hf := he.mul (hc.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hf
  constructor
  · filter_upwards [he.eventually (lt_mem_nhds zero_lt_one),g.pair] with n hn hh
    have hp := (div_pos_iff_of_pos_right (sq_pos_of_pos (sub_pos.mpr hh.stop))).mp hn
    have hv : (0:ℝ) < n-K n+1/2 := (div_pos_iff_of_pos_right (size_pos n)).mp hp
    by_contra! hu
    have hl : (n:ℝ)+1 ≤ K n := by exact_mod_cast hu
    linarith only [hl,hv]
  · apply hf.congr'
    exact g.pair.mono fun _ hh => div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr hh.stop)).ne'
  · have hh := he.sqrt
    rw [sqrt_one] at hh
    apply hh.congr'
    filter_upwards [g.pair] with n hn
    rw [sqrt_div' _ (sq_nonneg _),sqrt_sq (sub_nonneg.mpr hn.stop.le)]

/-- The span and transverse parameter have the same leading scale. -/
theorem Outer.span (h : Outer U S K) :
    Tendsto (fun n => Critical.span (pos n (K n))/(1-S n)) U (𝓝 1) := by
  have hc := ((tendsto_const_nhds (x := 1)).sub h.position).sqrt
  have he := h.root.mul hc
  rw [sub_zero,sqrt_one,mul_one] at he
  apply he.congr'
  filter_upwards [h.valid] with n hn
  rw [Critical.span,sqrt_mul (pos_range hn).1.le,div_mul_eq_mul_div]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
