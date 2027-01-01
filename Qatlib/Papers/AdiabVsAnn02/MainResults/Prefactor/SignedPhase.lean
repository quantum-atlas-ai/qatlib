/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Windows
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A smooth signed phase through the two turning points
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

open ActionValues

/-- A signed continuation of the hyperbolic sine of the forbidden-region phase. -/
def hyperbola (q : ℕ) (t a b u : ℝ) :=
  -pair a b u*(auxiliary q t).radius a b u/√(arc u)

/-- The square root in the momentum equation is the absolute value
of a smooth signed expression. -/
theorem hyperbolic (hw : Wells q t θ φ) (hq : 3 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    sinh (momentum q t u) = |hyperbola q t (weight θ) (weight φ) u| := by
  have ha : 0 < arc u := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hh := (one_le_div (sqrt_pos.mpr ha)).mpr
    (dominates q hw.1.2 (Set.Ioo_subset_Icc_self hu))
  have h₁ := contact hw.1 hw.2.2.2.1.scaled
  have h₂ := contact hw.1 hw.2.2.2.2.scaled
  change 1 ≤ (auxiliary q t).ratio u at hh
  rw [physical_phase q hw.1.2 hu,sinh_arcosh hh,
    Cubic.ratio_sq (locations hw).2.2 h₁ h₂ (leading hq hw.1) (secant_pos hq hw) ha,
    sqrt_sq_eq_abs,hyperbola]

private theorem abs_inverse (u : ℝ) : arsinh |u| = |arsinh u| := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (arsinh_nonneg_iff.mpr h)]
  rw [abs_of_nonpos h,arsinh_neg,abs_of_nonpos (arsinh_nonpos_iff.mpr h)]

/-- The unsigned physical phase is the absolute value of a regular expression. -/
theorem signed_phase (hw : Wells q t θ φ) (hq : 3 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    momentum q t u = |arsinh (hyperbola q t (weight θ) (weight φ) u)| := by
  rw [← abs_inverse,← hyperbolic hw hq hu,arsinh_sinh]

/-- The signed expression is continuously differentiable on the open
physical interval, including at both wells. -/
theorem regular (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ContDiffOn ℝ 1 (fun u => arsinh (hyperbola q t (weight θ) (weight φ) u))
      (Set.Ioo (0:ℝ) 1) := by
  have hc : ∀ u ∈ Set.Ioo (0:ℝ) 1, 0 < arc u := fun u hu =>
    mul_pos hu.1 (sub_pos.mpr hu.2)
  have hr := Cubic.residual_pos (leading hq hw.1) (secant_pos hq hw)
  apply ContDiffOn.arsinh
  unfold hyperbola
  refine ContDiffOn.div ?_ ?_ (fun u hu => (sqrt_pos.mpr (hc u hu)).ne')
  · apply ContDiffOn.mul
    · unfold pair
      fun_prop
    apply ContDiffOn.sqrt _ (fun u _ => (hr u).ne')
    unfold Cubic.residual Cubic.axis
    fun_prop
  apply ContDiffOn.sqrt _ (fun u hu => (hc u hu).ne')
  unfold arc
  fun_prop

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
