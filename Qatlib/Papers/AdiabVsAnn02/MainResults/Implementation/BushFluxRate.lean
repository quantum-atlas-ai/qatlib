/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact discrete corrections to the kinetic moment are of mesh order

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

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The comparison spacing is at most the physical mesh in scale estimates. -/
theorem spacing_rate : Rate 2 (fun n => spacing (long n) width) := by
  refine (power_rate 2).le ?_
  exact Eventually.of_forall fun n =>
    (abs_of_pos (spacing_pos _ width_pos)).trans_le ((matched_le n).trans (le_abs_self _))

/-- The unweighted expectation against the comparison kinetic energy is bounded. -/
theorem SmoothSpin.kinetic (h : SmoothSpin long V) :
    Rate 0 (fun n => Hermite.kinetic (long n) width (V n)) := h.edges.sum

/-- The potential part of the finite error tested against position is of fourth order. -/
theorem SmoothSpin.field_moment (h : SmoothSpin long V) :
    Rate 4 (fun n => weighted (long n)
      (fun i => Hermite.error (long n) i*site (long n) i) (V n)) := by
  have hh := h.mass.total_bound (fun _ => le_rfl) (error_growth.mul coord_growth)
  refine (long_rate.mul hh).congr ?_
  filter_upwards with n
  rw [mul_sum,weighted]
  refine sum_congr rfl fun i _ => ?_
  rw [coord]
  have hp := size_pos (long n)
  field_simp

/-- All finite terms left over from summation by parts are harmless at
mesh order. -/
theorem SmoothSpin.flux_error (h : SmoothSpin long V) :
    Rate 2 (fun n => fluxError (long n) (V n)) := by
  have hv := h.mass.total_bound (fun _ => le_rfl) imbalance_growth
  have ht := ((h.field_moment.lower (by decide : 2 ≤ 4)).left (Hermite.slope width))
  have hs := (spacing_rate.right (2:ℝ)⁻¹).mul (h.kinetic.add hv)
  simpa only [div_eq_mul_inv,Nat.add_zero,fluxError,weighted] using! ht.add hs

/-- The explicit potential correction is determined by four raw moments. -/
theorem adjust_moment (n : ℕ) (α : ℝ) (f : ℕ → ℝ) :
    weighted n (fun i => adjust α (site n i)) f = fifthTerm*moment n 5 f+
      thirdTerm*α*moment n 3 f+secondTerm*moment n 2 f+linearTerm*α^2*moment n 1 f := by
  simp only [weighted,moment,dot,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [times,adjust]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
