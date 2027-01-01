/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Bonds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A coherent upper comparison and a local lower comparison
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

/-- Coefficient of the error at a local maximum of the eigenvector. -/
def peakConstant (q : ℕ) (c : ℝ) := diagonalConstant q+2*edgeConstant c

/-- The peak bound has a positive coefficient for each interior interval. -/
theorem peakConstant_pos (q : ℕ) (hc : 0 < c) : 0 < peakConstant q c := by
  unfold peakConstant diagonalConstant edgeConstant
  positivity

/-- At a peak the exact eigenvalue equation bounds the ground energy
from below by the continuum potential up to an explicit reciprocal error. -/
theorem peak_lower (hn : 1000000 ≤ n) (h : Mode q n s x)
    (hi : Peak n x i) (hc : 0 < c) (hu : position n i ∈ band c) :
    V q s (position n i)-peakConstant q c/n ≤ level q n s x := by
  have h₁ := (diagonal h hn hi.1).1
  have h₂ := (abs_le.mp (next_error hn h.time hc hu)).2
  have h₃ := (abs_le.mp (prev_error hn h.time hc hu)).2
  have h₄ := h.peak hi.1 hi.2.1 hi.2.2
  rw [← dispersion,peakConstant,add_div,mul_div_assoc]
  linarith only [h₁,h₂,h₃,h₄]

/-- Any interior peak nearly minimizes the potential globally. -/
theorem peak_trial (hn : 1000000 ≤ n) (h : Mode q n s x)
    (hi : Peak n x i) (hc : 0 < c) (hu : position n i ∈ band c)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    V q s (position n i)-peakConstant q c/n ≤ V q s v :=
  (peak_lower hn h hi hc hu).trans (coherent_bound hn ⟨h.time.1,h.time.2.le⟩ h.ground hv)

/-- Slope of the potential as a function of interpolation time. -/
def drift (q : ℕ) (u : ℝ) := gSym q u-K u

/-- Exact affine dependence on the interpolation parameter. -/
theorem affine (q : ℕ) (s t u : ℝ) :
    V q s u = V q t u+(s-t)*drift q u := by
  unfold V drift
  ring

/-- The slope is continuous on the full interval. -/
theorem drift_continuous (q : ℕ) : Continuous (drift q) := by
  unfold drift K gSym
  fun_prop

/-- Comparison with any limiting minimizer controls the displacement
times the difference of the two slopes. -/
theorem peak_drift (hn : 1000000 ≤ n) (h : Mode q n s x)
    (hi : Peak n x i) (hc : 0 < c) (hu : position n i ∈ band c)
    (hv : Best q t v) :
    (s-t)*(drift q (position n i)-drift q v) ≤ peakConstant q c/n := by
  have he := peak_trial hn h hi hc hu hv.1
  have ht := hv.2 (position n i) (Set.Ioo_subset_Icc_self (interior hc hu))
  rw [affine q s t,affine q s t v] at he
  linarith only [he,ht]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
