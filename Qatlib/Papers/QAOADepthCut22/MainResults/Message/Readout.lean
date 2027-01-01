/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Moment
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The limit in Eq. (3.11) from the corrected finite-degree expression

The sine contributes the reciprocal square-root scale of Eq. (4.18).
The remaining two path sums factor into copies of a single entry of
the limiting moment matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


open Filter Topology

/-- Extract the two copies of the central moment in Eq. (4.27). -/
theorem contract (γ : Fin p → ℝ) (w : Bits p → ℂ) :
    ∑ a, ∑ b, zz (a (middle p)) (b (middle p)) * w a * w b *
        (dot (Gamma γ) a b : ℂ) =
      ∑ j, (Gamma γ j : ℂ) * (moment w (middle p) j)^2 := by
  simp only [dot_complex,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [moment,pow_two,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = w a * w b * (Gamma γ j : ℂ) *
        (zz (a (middle p)) (b (middle p)) * zz (a j) (b j)) := by ring
    _ = _ := by rw [zz_cross];ring

variable (β γ : Fin p → ℝ)

/-- Eq. (4.18), with √D moved inside both finite sums. -/
theorem finite_readout (D : ℕ) :
    nuPF β γ D = (Complex.I / 2) *
      ∑ a, ∑ b, zz (a (middle p)) (b (middle p)) * (f β a * HD β γ D p a) *
        (f β b * HD β γ D p b) * ((Real.sqrt D : ℂ) *
        (Real.sin (dot (Gamma γ) a b / Real.sqrt D) : ℂ)) := by
  simp only [nuPF,Finset.mul_sum,zz,middle]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Eq. (4.25) reduces to the existing expression (3.11). -/
theorem infinite_readout :
    nuPInf β γ = (Complex.I/2) * ∑ a, ∑ b, zz (a (middle p)) (b (middle p)) *
      weight β γ p a * weight β γ p b * (dot (Gamma γ) a b : ℂ) := by
  rw [contract,nuPInf,G_moment]
  rfl

/-- The actual finite-degree message expression converges to the
matrix formula for all fixed depths and real mixer angles. -/
theorem degree_limit :
    Tendsto (nuPF β γ) atTop (𝓝 (nuPInf β γ)) := by
  rw [infinite_readout]
  change Tendsto (fun D => nuPF β γ D) _ _
  simp_rw [finite_readout]
  apply Filter.Tendsto.const_mul
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact (((hd_limit β γ p a).const_mul (f β a)).const_mul
    (zz (a (middle p)) (b (middle p))) |>.mul
    ((hd_limit β γ p b).const_mul (f β b))).mul
    (sine_kernel_limit_complex (dot (Gamma γ) a b))

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
