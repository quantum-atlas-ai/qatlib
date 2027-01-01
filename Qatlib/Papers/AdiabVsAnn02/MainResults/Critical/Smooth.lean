/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the local field, well coordinates and regular coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Continuity of the physical transverse span. -/
theorem span_limit (ha : Tendsto A U (𝓝 a)) : Tendsto (fun n => span (A n)) U (𝓝 (span a)) :=
  (ha.mul (tendsto_const_nhds.sub ha)).sqrt

/-- Continuity of the local splitting, including the terminal field. -/
theorem radial_limit (hs : Tendsto S U (𝓝 s)) (ha : Tendsto A U (𝓝 a)) :
    Tendsto (fun n => radial (S n) (A n)) U (𝓝 (radial s a)) :=
  (((tendsto_const_nhds.sub hs).pow 2).add ((hs.mul ha).pow 2)).sqrt

/-- Continuity of the leading energy. -/
theorem valley_limit (hs : Tendsto S U (𝓝 s)) (ha : Tendsto A U (𝓝 a)) :
    Tendsto (fun n => valley (S n) (A n)) U (𝓝 (valley s a)) :=
  ((tendsto_const_nhds.sub hs).add (((hs.mul ha).sub (radial_limit hs ha)).div_const 2)).sub
    ((tendsto_const_nhds.sub hs).mul (span_limit ha))

/-- Continuity of the finite shift wherever the limiting field is nonzero. -/
theorem shift_limit (hs : Tendsto S U (𝓝 s)) (ha : Tendsto A U (𝓝 a))
    (hh : 0 < radial s a) :
    Tendsto (fun n => shift (S n) (A n)) U (𝓝 (shift s a)) :=
  ((hs.div_const 4).sub ((tendsto_const_nhds.sub hs).div_const 2)).add
    (((hs.const_mul 3).div_const 4).mul ((hs.mul ha).div (radial_limit hs ha) hh.ne'))

/-- Continuity of a physical minimizing position. -/
theorem home_limit (hx : Tendsto X₀ U (𝓝 x)) :
    Tendsto (fun n => home (X₀ n)) U (𝓝 (home x)) :=
  (hx.pow 2).div (tendsto_const_nhds.add (hx.pow 2)) (by positivity)

/-- Continuity of the conjugate energy in all its parameters. -/
theorem conjugate_limit (hs : Tendsto S U (𝓝 s)) (ha : Tendsto A U (𝓝 a))
    (hr : Tendsto G U (𝓝 r)) :
    Tendsto (fun n => conjugate (S n) (A n) (G n)) U (𝓝 (conjugate s a r)) :=
  ((valley_limit hs ha).sub ((tendsto_const_nhds.sub hs).mul
    (tendsto_const_nhds.sub hr))).add (radial_limit hs ha)

/-- Canonical limit of a sequence of physical positions. -/
theorem grid_limit (h : ∀ᶠ n in U, I n ≤ n) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => pos n (I n)) U (𝓝 a) :=
  compact_limit (h.mono fun _ hh => Set.Ioo_subset_Icc_self (pos_range hh))

/-- The global grid error tends to zero even along a terminal sequence
outside every fixed terminal window. -/
theorem Setup.small (g : Setup U S X) :
    Tendsto (fun n => uniformError n (S n)) U (𝓝 0) := by
  have hh := tendsto_sqrt_atTop.comp (size_top g.large)
  have ht := (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hh).add
    (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop g.field)
  rw [zero_add] at ht
  exact ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
