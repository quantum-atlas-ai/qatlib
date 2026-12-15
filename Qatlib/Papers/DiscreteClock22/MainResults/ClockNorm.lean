/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockDifference
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The discrete clock commutator bound

The squared Euclidean norm of the joint state is the sum of the squared norms
of its clock sectors. Shifting the sectors leaves that sum unchanged. These
two facts give the dimension-independent estimate of [DiscreteClock22], Lemma 4.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean joint clock-system state, grouped by orthogonal clock sectors. -/
noncomputable def clockState (ψ : ZMod N → ι → ℂ) : PiLp 2 (fun _ : ZMod N => EuclideanSpace ℂ ι) :=
  WithLp.toLp 2 (fun j => WithLp.toLp 2 (ψ j))

/-- A family of system matrices with norm at most `C` preserves that bound when
applied blockwise after a permutation of the orthogonal clock sectors. -/
private theorem shifted_bound (D : ZMod N → Matrix ι ι ℂ) (e : ZMod N ≃ ZMod N)
    (ψ : ZMod N → ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hD : ∀ j, ‖D j‖ ≤ C) :
    ‖clockState (fun j => D j *ᵥ ψ (e j))‖ ≤ C * ‖clockState ψ‖ := by
  have hsq : ‖clockState (fun j => D j *ᵥ ψ (e j))‖ ^ 2 ≤
      (C * ‖clockState ψ‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    calc
      (∑ j, ‖(clockState (fun j => D j *ᵥ ψ (e j))) j‖ ^ 2) ≤
          ∑ j, C ^ 2 * ‖(clockState ψ) (e j)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_pow]
        have hvec : ‖WithLp.toLp 2 (D j *ᵥ ψ (e j))‖ ≤
            C * ‖WithLp.toLp 2 (ψ (e j))‖ :=
          (l2_norm_mulVec_fromVec_le (D j) (ψ (e j))).trans
            (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg _))
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact hvec)
      _ = _ := e.sum_comp (fun j => C ^ 2 * ‖(clockState ψ) j‖ ^ 2)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))

/-- The commutator on every joint state is bounded by the maximum cyclic
step quotient. This is the norm estimate in [DiscreteClock22], Lemma 4,
with the grid difference bound as input. -/
theorem clock_norm (H : ZMod N → Matrix ι ι ℂ) (ψ : ZMod N → ι → ℂ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hH : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) :
    ‖clockState (fun j => clockDiff δ (clockControl H ψ) j -
      clockControl H (clockDiff δ ψ) j)‖ ≤ C * ‖clockState ψ‖ := by
  let left : ZMod N → ι → ℂ := fun j => (H j - H (j - 1)) *ᵥ ψ (j - 1)
  let right : ZMod N → ι → ℂ := fun j => (H (j + 1) - H j) *ᵥ ψ (j + 1)
  have hl : ‖clockState left‖ ≤ (C * δ) * ‖clockState ψ‖ := by
    apply shifted_bound (fun j => H j - H (j - 1)) (Equiv.subRight 1) ψ (mul_nonneg hC hδ.le)
    intro j
    simpa only [sub_add_cancel] using hH (j - 1)
  have hr : ‖clockState right‖ ≤ (C * δ) * ‖clockState ψ‖ :=
    shifted_bound (fun j => H (j + 1) - H j) (Equiv.addRight 1) ψ (mul_nonneg hC hδ.le) hH
  have hcomm : clockState (fun j => clockDiff δ (clockControl H ψ) j -
      clockControl H (clockDiff δ ψ) j) =
      (Complex.I / (2 * (δ : ℂ))) • (clockState left + clockState right) := by
    apply WithLp.ofLp_injective
    funext j
    apply WithLp.ofLp_injective
    exact clock_comm H δ ψ j
  have hcoeff : ‖Complex.I / (2 * (δ : ℂ))‖ = 1 / (2 * δ) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
  rw [hcomm, norm_smul, hcoeff]
  calc
    1 / (2 * δ) * ‖clockState left + clockState right‖ ≤
        1 / (2 * δ) * ((C * δ) * ‖clockState ψ‖ + (C * δ) * ‖clockState ψ‖) := by
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hl hr))
        (div_nonneg zero_le_one (mul_nonneg (by norm_num) hδ.le))
    _ = _ := by field_simp; ring

/-- If a continuous Hamiltonian realizes each clock step, including the periodic
seam, and its one-sided derivative is uniformly bounded on each step, the
commutator obeys the derivative bound in [DiscreteClock22], Lemma 4, Eq. (46). -/
theorem clock_deriv {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (H : ZMod N → Matrix ι ι ℂ) (F F' : ZMod N → ℝ → Matrix ι ι ℂ)
    (hs : ∀ j, F j 0 = H j) (ht : ∀ j, F j δ = H (j + 1))
    (hcont : ∀ j, ContinuousOn (F j) (Set.Icc 0 δ))
    (hderiv : ∀ j, ∀ x ∈ Set.Ico 0 δ, HasDerivWithinAt (F j) (F' j x) (Set.Ici x) x)
    (hbound : ∀ j, ∀ x ∈ Set.Ico 0 δ, ‖F' j x‖ ≤ C)
    (ψ : ZMod N → ι → ℂ) :
    ‖clockState (fun j => clockDiff δ (clockControl H ψ) j -
      clockControl H (clockDiff δ ψ) j)‖ ≤ C * ‖clockState ψ‖ := by
  refine clock_norm H ψ hδ hC fun j => ?_
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (hcont j)
    (hderiv j) (hbound j) δ (Set.right_mem_Icc.mpr hδ.le)
  simpa only [hs, ht, sub_zero] using h

end Qatlib.Papers.DiscreteClock22.MainResults
