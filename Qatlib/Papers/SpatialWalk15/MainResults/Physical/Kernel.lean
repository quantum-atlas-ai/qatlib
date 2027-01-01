/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DegreeDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonnegative finite kernel for small intervals

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- A finite sum of harmonics, without a normalization factor. -/
def harmonics (m : ℕ) (t x : ℝ) :=
  ∑ j ∈ Finset.range m, unitExp (j*t*x)

/-- Squared modulus of the harmonic sum. -/
def kernel (m : ℕ) (t x : ℝ) := ‖harmonics m t x‖^2

/-- The kernel is uniformly nonnegative. -/
theorem kernel_nonneg (m : ℕ) (t x : ℝ) : 0 ≤ kernel m t x := sq_nonneg _

/-- The finite double sum used to take the expectation. -/
theorem kernel_sum (m : ℕ) (t x : ℝ) :
    kernel m t x = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
      Real.cos (((j:ℝ)-k)*t*x) := by
  have he : ∀ y : ℂ, ‖y‖^2 = (y * star y).re := by
    intro y
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [kernel,he,harmonics,star_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← unitExp_sub,unitExp_re,sub_mul,sub_mul]

/-- All harmonics in the selected interval have real part at least
one half; hence their sum has large squared norm there. -/
theorem kernel_large (m : ℕ) (ht : 0 ≤ t) (hw : |x| ≤ b)
    (hm : (m:ℝ)*t*b ≤ 1/2) : (m:ℝ)^2/4 ≤ kernel m t x := by
  have hu : ∀ j ∈ Finset.range m, 1/2 ≤ (unitExp (j*t*x)).re := by
    intro j hj
    have hs : (j:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
    have he : |(j:ℝ)*t*x| ≤ 1/2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*t)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hs ht) hw (abs_nonneg _)
        (by positivity)).trans hm
    have hv := Real.abs_cos_sub_cos_le ((j:ℝ)*t*x) 0
    rw [Real.cos_zero,sub_zero] at hv
    rw [unitExp_re]
    linarith [(abs_le.mp (hv.trans he)).1]
  have hl : (m:ℝ)/2 ≤ ‖harmonics m t x‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [harmonics,Complex.re_sum]
    refine le_trans ?_ (Finset.sum_le_sum hu)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [kernel]
  nlinarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
