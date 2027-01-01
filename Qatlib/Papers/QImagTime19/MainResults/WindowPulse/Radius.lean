/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowPulse.Precision

@[expose] public section

/-!
# Choose a local pulse radius with room for a finite readout tolerance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowPulse

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

/-- Spatial tolerance allocated to a finite readout on each pulse domain. -/
def reach (C : ℝ) (n k r d w s : ℕ) (ε : ℝ) : ℝ :=
  max (4*C) (DensityRadius.radius (2*C) n k r d w s ε)

theorem reach_le (hC : 0 < C) (hε : 0 < ε) (n k r d w s : ℕ) :
    let v := reach C n k r d w s ε
    let b := n * colors k r d v
    factor (2*C) v * (↑(s * width v b w ^ d : ℕ) * (b * mass (2*C) d)) ≤ ε := by
  intro v b
  have hc : 0 < 2*C := by positivity
  have hv : 0 ≤ v := (show 0 ≤ 4*C by positivity).trans (le_max_left _ _)
  refine (DensityRadius.decay hc hv n k r d w s).trans ?_
  let K := DensityRadius.scale (2*C) n k r d w s
  have hp : 0 < max 1 (K / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : Real.log (max 1 (K / ε)) ≤ v / (8 * (2*C)) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_max_right _ _
  have h := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hp] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ hε).mp ((le_max_right 1 (K / ε)).trans h)

end Qatlib.Papers.QImagTime19.MainResults.WindowPulse
