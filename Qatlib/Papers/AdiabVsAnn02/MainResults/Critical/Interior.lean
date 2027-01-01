/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.LinkLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kinetic coefficients at moving interior locations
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

/-- In the interior the curvature is bounded at its original scale. -/
theorem interior_curve (hU : (U : Filter ℕ) ≤ atTop) (hs : Tendsto S U (𝓝 s))
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    Limited U (fun n => curvature n (S n) (A n)) := by
  have he : Scale U (fun _ => 1) :=
    ⟨hU,Eventually.of_forall core_le_one,fixed U 1⟩
  exact (limited (he.curve hs ha hu)).congr (Eventually.of_forall fun _ => div_one _)

/-- The total directed kinetic term has exactly the unscaled transverse-span limit. -/
theorem Setup.interior_sum (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hs : Tendsto S U (𝓝 s)) (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a))
    (hu : a ∈ Set.Ioo (0:ℝ) 1) (C : ℕ → Fin 2) :
    Tendsto (fun n => (leftHop n (I n) (S n) (C n)+rightHop n (I n) (S n) (C n))/N n)
      U (𝓝 ((1-s)*span a)) := by
  have hh := (g.link_sum hi (interior_curve g.large hs ha hu) C).div_top (size_top g.large)
  have he := hh.add (((tendsto_const_nhds (x := 1)).sub hs).mul (span_limit ha))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with n
  have hn := size_pos n
  unfold middle
  field_simp
  ring

/-- The difference of the two directed terms stays bounded. -/
theorem Setup.interior_diff (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hs : Tendsto S U (𝓝 s)) (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a))
    (hu : a ∈ Set.Ioo (0:ℝ) 1) (C : ℕ → Fin 2) :
    Limited U (fun n => leftHop n (I n) (S n) (C n)-rightHop n (I n) (S n) (C n)) :=
  g.link_diff hi ((limited ((tendsto_const_nhds (x := 1)).sub hs)).div (span_limit ha) (span_pos hu)) C

/-- Each directed left link divided by the size converges to half of the
limiting total kinetic coefficient. -/
theorem Setup.interior_left (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hs : Tendsto S U (𝓝 s)) (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a))
    (hu : a ∈ Set.Ioo (0:ℝ) 1) (C : ℕ → Fin 2) :
    Tendsto (fun n => leftHop n (I n) (S n) (C n)/N n) U (𝓝 ((1-s)*span a/2)) := by
  apply g.left_limit hi (interior_curve g.large hs ha hu)
    ((limited ((tendsto_const_nhds (x := 1)).sub hs)).div (span_limit ha) (span_pos hu)) C (size_top g.large)
  apply (((tendsto_const_nhds (x := 1)).sub hs).mul (span_limit ha)).congr'
  filter_upwards with n
  have hn := size_pos n
  unfold middle
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
