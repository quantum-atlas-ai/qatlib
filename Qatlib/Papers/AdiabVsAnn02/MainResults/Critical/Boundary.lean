/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.After
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parameters of the singular one-sided terminal limit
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
open Bifurcation

/-- Approach to the last time with diverging total transverse field.
The bounded-field case is already covered by a separate finite estimate. -/
structure Boundary (U : Ultrafilter ℕ) (S X₀ Y₀ : ℕ → ℝ) (X : ℕ → Shape) : Prop where
  /-- Physical large-size regime. -/
  setup : Setup U S X
  /-- Two exchanged minima for the preterminal parameters. -/
  pair : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)
  /-- Approach to zero transverse coefficient. -/
  time : Tendsto S U (𝓝 1)
  /-- The small well tends to the last layer. -/
  small : Tendsto X₀ U (𝓝 0)
  /-- The other well tends to the initial ordinary-spin position. -/
  large : Tendsto Y₀ U (𝓝 1)

/-- Square-root layer distance in units of a single boundary fluctuation. -/
def excursion (X₀ : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) := √(N n)*dev (pos n (I n)) (X₀ n)

/-- Typical width in integer layers near the endpoint. -/
def thickness (S : ℕ → ℝ) (n : ℕ) := (1-S n)*√(N n)

/-- Exact limiting ratio of the small cotangent to the transverse coefficient. -/
theorem Boundary.ratio (g : Boundary U S X₀ Y₀ X) :
    Tendsto (fun n => X₀ n/(1-S n)) U (𝓝 1) := by
  have he := (g.small.add g.large).div (g.time.mul g.large) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards [g.pair] with n hh
  have hs : 0 < S n := by linarith only [hh.time_lower]
  have hy := hh.pos.trans_le hh.order
  rw [Pi.div_apply,div_eq_div_iff (mul_pos hs hy).ne' (sub_pos.mpr hh.stop).ne']
  linarith only [hh.equation]

/-- All low layers converge to the selected boundary, despite degeneracy
of the unscaled limiting potential. -/
theorem Boundary.position (g : Boundary U S X₀ Y₀ X) (hi : Low U S X I) :
    Tendsto (fun n => pos n (I n)) U (𝓝 0) := by
  have he := (home_limit g.large).sub (home_limit g.small)
  have hd : (1:ℝ)/8 < home 1-home 0 := by norm_num [home]
  have ht := hi.selected g.setup g.pair (Or.inr ⟨rfl,rfl,rfl⟩) g.time g.small g.large
    ((he.eventually (lt_mem_nhds hd)).mono fun _ hn => hn.le)
  simpa [home] using ht

/-- The second factor in the potential decomposition approaches one half
after removing the small-cotangent displacement. -/
theorem Boundary.coefficient (g : Boundary U S X₀ Y₀ X)
    (hu : Tendsto (fun n => pos n (I n)) U (𝓝 0)) :
    Tendsto (fun n => splitK (S n) (X₀ n) (Y₀ n)*dev (pos n (I n)) (Y₀ n)^2)
      U (𝓝 (1/2)) := by
  have hh := (splitK_limit g.time g.small g.large (by norm_num)).mul
    ((dev_limit hu g.large).pow 2)
  norm_num [splitK,dev] at hh
  exact hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
