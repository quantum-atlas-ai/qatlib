/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The threshold of Lemma 2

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
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- The paper's range, using the literal exponent 3/2. -/
def PaperRange (f : ℕ → unitInterval) :=
  ∀ᶠ n : ℕ in atTop, (Real.log n)^(3/2:ℝ)/n ≤ (f n:ℝ)

/-- The moment argument applies whenever np dominates the logarithmic
cutoff. -/
def HighDegree (f : ℕ → unitInterval) :=
  (∀ᶠ n in atTop, 0 < scale n (f n)) ∧
    Tendsto (fun n => (depth n:ℝ)/scale n (f n)) atTop (𝓝 0)

/-- Along the natural graph orders the logarithm diverges. -/
theorem log_order : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- At the printed threshold the degree scale eventually dominates the
product of log n with its square root. -/
theorem PaperRange.scale_lower (h : PaperRange f) :
    ∀ᶠ n : ℕ in atTop, Real.log n * Real.sqrt (Real.log n) ≤ scale n (f n) := by
  filter_upwards [h,eventually_gt_atTop 0,log_order.eventually (eventually_gt_atTop 0)]
    with n hn hp hl
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n),show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow,mul_comm (f n:ℝ)] at hn
  exact hn

/-- The high-degree estimates are unconditional in the entire p range
of the paper, even at its lower endpoint. -/
theorem PaperRange.high (h : PaperRange f) : HighDegree f := by
  have hl := log_order.eventually (eventually_gt_atTop 0)
  have hd : ∀ᶠ n in atTop, 0 < scale n (f n) := by
    filter_upwards [h.scale_lower,hl] with n hn hu
    exact (mul_pos hu (Real.sqrt_pos.mpr hu)).trans_le hn
  refine ⟨hd,squeeze_zero' ?_ ?_
    ((Real.tendsto_sqrt_atTop.comp log_order).const_div_atTop 2)⟩
  · filter_upwards [hd] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  filter_upwards [h.scale_lower,hl,hd,depth_upper] with n hn ht hp hu
  change (depth n:ℝ)/scale n (f n) ≤ 2/Real.sqrt (Real.log n)
  rw [div_le_div_iff₀ hp (Real.sqrt_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans
    (by linarith)

/-- Enough room to take moments through twice the cutoff. -/
theorem HighDegree.room (h : HighDegree f) :
    ∀ᶠ n in atTop, 4*(depth n:ℝ) ≤ scale n (f n) := by
  filter_upwards [h.1,h.2.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n hd hn
  rw [div_le_iff₀ hd] at hn
  linarith

/-- Threshold in the units of A/(np). -/
def spread (n : ℕ) (p : unitInterval) := width (depth n) (scale n p)/scale n p

/-- Nonnegative operator error for the normalized adjacency. -/
theorem spread_nonneg (n : ℕ) (p : unitInterval) : 0 ≤ spread n p :=
  div_nonneg (by unfold width; positivity) (mul_nonneg (Nat.cast_nonneg _) p.2.1)

/-- The common threshold tends to zero. -/
theorem HighDegree.vanish (h : HighDegree f) :
    Tendsto (fun n => spread n (f n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => 8*Real.sqrt ((depth n:ℝ)/scale n (f n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using h.2.sqrt.const_mul 8
  refine he.congr' ?_
  filter_upwards [h.1] with n hn
  rw [spread,width,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _),
    ← mul_div_assoc,← mul_assoc, mul_div_assoc (8*_),Real.sqrt_div_self,div_eq_mul_inv]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
