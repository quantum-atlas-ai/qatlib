/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LayerGrowth

@[expose] public section

/-!
# Choosing a local QITE radius from the Hamiltonian data

This choice uses n rounds of terms with cardinality at most k,
diameter at most D and multiplicity at most r per site. It requires
no proposed layer schedule. Both the number of colors and the spread
of each layer are evaluated at the chosen radius.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.DensityRadius

open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth

/-- A scale used to absorb the growth of the circuit into half the decay. -/
def length (C : ℝ) (d : ℕ) : ℝ := 8 * C * (↑((d+1)^2 : ℕ) : ℝ)

/-- Prefactor independent of the number of terms and sites. -/
def scale (C : ℝ) (n k r d D s : ℕ) : ℝ :=
  let a := length C d
  8 * s * mass C d * (side a n k r d D ^ d * layers a n k r d)

/-- A closed choice of radius to achieve accuracy ε on every region
of size at most s, in the order supplied by the coloring theorem. -/
def radius (C : ℝ) (n k r d D s : ℕ) (ε : ℝ) : ℝ :=
  8 * C * Real.log (max 1 (scale C n k r d D s / ε))

variable {C v ε : ℝ} {n k r d D s : ℕ}

theorem nonneg (hC : 0 < C) : 0 ≤ radius C n k r d D s ε :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))

theorem decay (hC : 0 < C) (hv : 0 ≤ v) (n k r d D s : ℕ) :
    let b := n * colors k r d v
    factor C v * (↑(s * width v b D ^ d : ℕ) * (b * mass C d)) ≤
      scale C n k r d D s * Real.exp (-(v / (8 * C))) := by
  intro b
  let a := length C d
  let z := Real.exp (v / a)
  have ha : 0 < a := by unfold a length; positivity
  have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (by positivity)
  have hav : v ≤ a * z := by
    have he : v / a ≤ z := by unfold z; linarith [Real.add_one_le_exp (v / a)]
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp he
  have hex : z ^ ((d+1)^2) = Real.exp (v / (8 * C)) := by
    unfold z
    rw [← Real.exp_nat_mul]
    congr 1
    unfold a length
    field_simp
  have hh := combined hv hz hav n k r d D
  dsimp only at hh
  rw [hex] at hh
  have hm := mass_pos d hC
  let f := factor C v * (s * mass C d)
  have hf : 0 ≤ f := mul_nonneg (factor_pos _ _).le (by positivity)
  calc
    _ = f * (↑(width v b D ^ d : ℕ) * b) := by unfold f; rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hf
    _ = _ := by
      rw [show -(v / (8 * C)) = -v / (4 * C) + v / (8 * C) by ring, Real.exp_add]
      unfold f factor scale a
      ring

/-- Accuracy budget for the actual depth of the repeated coloring. -/
theorem budget (hC : 0 < C) (hε : 0 < ε) (n k r d D s : ℕ) :
    let v := radius C n k r d D s ε
    let b := n * colors k r d v
    factor C v * (↑(s * width v b D ^ d : ℕ) * (b * mass C d)) ≤ ε := by
  intro v b
  refine (decay hC (show 0 ≤ v from nonneg hC) n k r d D s).trans ?_
  let K := scale C n k r d D s
  have h : v / (8 * C) = Real.log (max 1 (K / ε)) :=
    mul_div_cancel_left₀ _ (by positivity : (8 : ℝ) * C ≠ 0)
  have hp : 0 < max 1 (K / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [h, Real.exp_neg, Real.exp_log hp, ← div_eq_mul_inv, div_le_iff₀ hp, mul_comm ε]
  exact (div_le_iff₀ hε).mp (le_max_right _ _)

end Qatlib.Papers.QImagTime19.MainResults.DensityRadius
