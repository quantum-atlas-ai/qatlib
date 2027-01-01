/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.DiagonalLimit
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compact limits of the two adjacent coefficients and localization of every local peak
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- The coefficient to the right of the row approaches the limiting bond. -/
theorem next_limit (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s))
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => nextBond n (I n) (S n)) l (𝓝 (bond s u)) := by
  have hh := (((hs.const_sub 1).const_mul 2).mul (factor_limit hl)).mul
    (((hu.add (mesh hl 1)).mul (hu.const_sub 1)).sqrt)
  rw [mul_one,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
  exact (next_position hn _ _).symm

/-- The coefficient to the left has the same limit including at the boundary. -/
theorem prev_limit (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s))
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => prevBond n (I n) (S n)) l (𝓝 (bond s u)) := by
  have hh := (((hs.const_sub 1).const_mul 2).mul (factor_limit hl)).mul
    ((hu.mul ((hu.const_sub 1).add (mesh hl 1))).sqrt)
  rw [mul_one,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
  exact (prev_position hn _ _).symm

/-- A weak local maximum, using only neighbors actually in the finite chain. -/
def Peak (n : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  i ≤ n ∧ x (i-1) ≤ x i ∧ (i < n → x (i+1) ≤ x i)

/-- Every limit of local maxima of the exact ground eigenvector is a global
minimum of the limiting scalar potential. No probability lower bound is required. -/
theorem peak_limit [l.NeBot] (hl : l ≤ atTop) (hs : Tendsto S l (𝓝 s))
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n)) (hp : ∀ᶠ n in l, Peak n (X n) (I n))
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) : Best q s u := by
  have hi := hp.mono fun _ h => h.1
  have hh := excess_limit hl hs hm hi hu
  have h₀ : onsite q s u-bottom q s ≤ bond s u+bond s u := by
    apply le_of_tendsto_of_tendsto hh ((prev_limit hl hs hu).add (next_limit hl hs hu))
    filter_upwards [hm,hp] with n h₁ h₂
    exact h₁.peak h₂.1 h₂.2.1 h₂.2.2
  constructor
  · apply isClosed_Icc.mem_of_tendsto hu
    filter_upwards [hi,(eventually_ge_atTop 1).filter_mono hl] with n hi hn
    exact Tracking.position_bounds hn hi
  intro v hv
  linarith only [dispersion q s u,h₀,bottom_le q s hv]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
