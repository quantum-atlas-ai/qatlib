/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushYoung
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The perturbation cost on an arbitrary vector at fixed spin size

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- The signed bond estimate summed through the final edge. -/
theorem links_young (n : ℕ) (W f g : ℕ → ℝ) (c d : ℝ) :
    |d*((∑ i ∈ range n, W i*bondCost n f i)-
      c^2*(∑ i ∈ range n, W i*bondCost n g i))| ≤
    Hermite.kinetic n width (f-c • g)/12+
      6*d^2*((∑ i ∈ range n, W i^2*bondCost n f i)+
        c^2*(∑ i ∈ range n, W i^2*bondCost n g i)) := by
  change _ ≤ (∑ i ∈ range n, bondCost n (f-c • g) i)/12+_
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib,sum_div]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
    bond_young (mem_range.mp hi) W f g c d)

/-- A signed perturbation vanishing on a reference state can be absorbed
by a twelfth of the perpendicular form norm plus a quadratic error. -/
theorem effect_bound (n : ℕ) (X W f g : ℕ → ℝ) (d : ℝ) (hz : effect n X W g = 0) :
    |d*effect n X W f| ≤ graphSize n (away n g f)/12+
      6*d^2*(expense n X W f+dot n g f^2*expense n X W g) := by
  let c := dot n g f
  have ht := add_le_add (site_young n X f g c d) (links_young n W f g c d)
  have he := (abs_add_le _ _).trans ht
  have hh : d*effect n X W f = d*(weighted n X f-c^2*weighted n X g) +
      d*((∑ i ∈ range n, W i*bondCost n f i)-c^2*(∑ i ∈ range n, W i*bondCost n g i)) := by
    unfold effect at hz ⊢
    linear_combination d*c^2*hz
  rw [hh]
  refine he.trans_eq ?_
  unfold expense effect graphSize away c
  ring

/-- The signed kinetic multiplier on each bond. -/
def kick (m i : ℕ) := kineticSlope*site m i

/-- The diagonal is centered by the full first correction of the reference
state. This also covers the small normalization defect of the candidate. -/
def centeredField (m : ℕ) (α : ℝ) (g : ℕ → ℝ) (i : ℕ) :=
  adjust α (site m i)-Correction.correction m α g

/-- Exact interpretation of the centered perturbation. -/
theorem effect_eq (m : ℕ) (α : ℝ) (f g : ℕ → ℝ) :
    effect m (centeredField m α g) (kick m) f =
      Correction.correction m α f-Correction.correction m α g*mass₁ m f := by
  have ht : weighted m (centeredField m α g) f =
      weighted m (fun i => adjust α (site m i)) f-Correction.correction m α g*mass₁ m f := by
    simp only [weighted,centeredField,sub_mul,sum_sub_distrib,mass₁,mul_sum]
  have he : (∑ i ∈ range m, kick m i*bondCost m f i) = kineticSlope*flux m f := by
    simp only [kick,flux,mul_sum,mul_assoc]
  rw [effect,ht,he]
  unfold Correction.correction
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
