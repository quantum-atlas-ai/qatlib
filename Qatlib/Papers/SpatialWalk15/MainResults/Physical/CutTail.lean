/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutWeight
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A summable bound on the number of sparse cuts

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- Price of one size and crossing count, after including the number of
ways to choose the set of that size. -/
def price (s : ℕ) := ((trials s+1:ℕ):ℝ)^2 * s * allowance s

/-- Sum over a sufficient range of crossing counts. -/
def charge (s : ℕ) := ((s+1:ℕ):ℝ)*price s

/-- Nonnegativity of each term. -/
theorem price_nonneg (s : ℕ) : 0 ≤ price s :=
  mul_nonneg (by positivity) (allowance_nonneg _)

/-- Nonnegativity after multiplying by the number of cases. -/
theorem charge_nonneg (s : ℕ) : 0 ≤ charge s :=
  mul_nonneg (by positivity) (price_nonneg _)

/-- Polynomial multiplicities still leave a summable tail. -/
theorem charge_summable : Summable charge := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 4
    (show ‖(9/10:ℝ)‖ < 1 by norm_num)).mul_left 18
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_ge_atTop 1000] with s h
  rw [Real.norm_eq_abs,abs_of_nonneg (charge_nonneg _),charge,price,allowance,
    ite_eq_right (not_lt.mpr h)]
  have hu : ((s+1:ℕ):ℝ) ≤ 2*s := by exact_mod_cast (show s+1 ≤ 2*s by omega)
  have hv : ((trials s+1:ℕ):ℝ) ≤ 3*s := by
    exact_mod_cast (show trials s+1 ≤ 3*s by unfold trials; omega)
  have hi := mul_le_mul hu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 2)
      (Nat.cast_nonneg (α := ℝ) s)) (show 0 ≤ (9/10:ℝ)^s by positivity))
      (by positivity) (by positivity)
  exact hi.trans_eq (by ring)

/-- The explicit numerator bound, independent of the order or degree. -/
def priceSum := ∑' s, charge s

/-- Finite sums are bounded by the single total. -/
theorem priceSum_le (n : ℕ) : ∑ s ∈ Finset.range (n+1), charge s ≤ priceSum :=
  charge_summable.sum_le_tsum _ (fun _ _ => charge_nonneg _)

/-- The upper bound constant is nonnegative. -/
theorem priceSum_nonneg : 0 ≤ priceSum := tsum_nonneg charge_nonneg

/-- After multiplying by the number of all s-subsets, only a
summable coefficient divided by the graph order remains. -/
theorem count_one (S : Finset V) (h : CutData (Fintype.card V) k S.card)
    (hs : 3 ≤ S.card) (hj : 10000*j ≤ S.card) :
    (Fintype.card V:ℝ) * ((Fintype.card V).choose S.card:ℝ) * (stratum k S j).card ≤
      (family V k).card * price S.card := by
  have hw := h.weighted hs hj
  have he := h.binomial S (small_stage hs hj)
  have hr := h.ratio_one
  have hp : 0 < (1+ratio (Fintype.card V) S.card)^(2*trials S.card) :=
    pow_pos (by linarith) _
  apply le_of_mul_le_mul_right _ hp
  have ha := mul_le_mul_of_nonneg_left he (show
    0 ≤ (Fintype.card V:ℝ)*((Fintype.card V).choose S.card:ℝ) by positivity)
  have hb := mul_le_mul_of_nonneg_left hw (show
    0 ≤ ((family V k).card:ℝ)*((trials S.card+1:ℕ):ℝ)^2 by positivity)
  unfold price
  linarith

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
