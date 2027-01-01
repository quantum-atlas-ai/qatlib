/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.MovingInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform strict inequalities for both signs of the test function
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

variable {δ : ℝ}

/-- Both directional tests give strict subsolutions, also after subtracting
a smaller constant to meet zero boundary conditions. -/
def LowerTest (q n : ℕ) (s : ℝ) (x f : ℕ → ℝ) (i : ℕ) :=
  ∀ d, d = 1 ∨ d = -1 →
    excess q n i s x < transfer n s i f d ∧
    prevBond n i s+nextBond n i s < transfer n s i f d

/-- The two directional tests are strict supersolutions of the eigenvalue equation. -/
def UpperTest (q n : ℕ) (s : ℝ) (x f : ℕ → ℝ) (i : ℕ) :=
  ∀ d, d = 1 ∨ d = -1 → transfer n s i f d < excess q n i s x

/-- Positive tilt gives the subsolution comparison uniformly, whether or not
the limiting band contains wells. -/
theorem lower_tests (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (ht : s < 1) (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (ha : Tendsto (fun n => position n (I n)) U (𝓝 a))
    (hb : Tendsto (fun n => position n (J n)) U (𝓝 b)) (ha' : 0 < a) (hb' : b < 1)
    (hδ : 0 < δ) :
    ∀ᶠ n in U, ∀ i, I n ≤ i ∧ i ≤ J n →
      LowerTest q n (S n) (X n) (profile q s δ n) i := by
  apply uniform_band hU ha hb hb'
  intro K hk u hu hw
  have hp : u ∈ Set.Ioo (0:ℝ) 1 := ⟨ha'.trans_le hu.1,hu.2.trans_lt hb'⟩
  have hd := excess_limit hU hs hm hk hw
  have hc := (prev_limit hU hs hw).add (next_limit hU hs hw)
  have hz := momentum_nonneg q ht hp
  have h₀ : cosh (momentum q s u) < cosh (momentum q s u+δ) := by
    rw [cosh_lt_cosh,abs_of_nonneg hz,abs_of_pos (add_pos_of_nonneg_of_pos hz hδ)]
    exact lt_add_of_pos_right _ hδ
  have h₁ := mul_lt_mul_of_pos_left h₀ (mul_pos (by norm_num : (0:ℝ) < 2) (bond_pos ht hp))
  rw [← eikonal q ht hp] at h₁
  have h₂ : bond s u+bond s u ≤ onsite q s u-bottom q s := by
    linarith only [dispersion q s u,bottom_le q s (Set.Ioo_subset_Icc_self hp)]
  unfold LowerTest
  apply directions
  intro d hd'
  have hw' := transfer_limit q δ hd' hU hs ht hp hw
  exact (hd.eventually_lt hw' h₁).and (hc.eventually_lt hw' (h₂.trans_lt h₁))

/-- Negative tilt gives the supersolution comparison away from the two wells. -/
theorem upper_tests (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (ht : s < 1) (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (ha : Tendsto (fun n => position n (I n)) U (𝓝 a))
    (hb : Tendsto (fun n => position n (J n)) U (𝓝 b)) (ha' : 0 < a) (hb' : b < 1)
    (hδ : 0 < δ) (hmin : ∀ u ∈ Set.Icc a b, δ ≤ momentum q s u) :
    ∀ᶠ n in U, ∀ i, I n ≤ i ∧ i ≤ J n →
      UpperTest q n (S n) (X n) (profile q s (-δ) n) i := by
  apply uniform_band hU ha hb hb'
  intro K hk u hu hw
  have hp : u ∈ Set.Ioo (0:ℝ) 1 := ⟨ha'.trans_le hu.1,hu.2.trans_lt hb'⟩
  have hd := excess_limit hU hs hm hk hw
  have h₀ : cosh (momentum q s u+ -δ) < cosh (momentum q s u) := by
    rw [cosh_lt_cosh,← sub_eq_add_neg,abs_of_nonneg (sub_nonneg.mpr (hmin u hu)),
      abs_of_nonneg (momentum_nonneg q ht hp)]
    exact sub_lt_self _ hδ
  have h₁ := mul_lt_mul_of_pos_left h₀ (mul_pos (by norm_num : (0:ℝ) < 2) (bond_pos ht hp))
  rw [← eikonal q ht hp] at h₁
  unfold UpperTest
  exact directions fun _ hd' => (transfer_limit q (-δ) hd' hU hs ht hp hw).eventually_lt hd h₁

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
