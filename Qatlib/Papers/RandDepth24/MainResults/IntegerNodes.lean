/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevCondition

@[expose] public section

/-!
# A conditioned family of integer qDRIFT depths

[RandDepth24], Lemma 4, requires distinct reciprocal-integer nodes
with controlled absolute Richardson weights. A rounded Chebyshev
construction from the library supplies these properties when the
physical depths are squares of its rounded integers. This particular
construction has a quartic worst-depth bound in the number of nodes.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevNodes
open Qatlib.Papers.CommutLCHS26.MainResults.ChebyshevCondition
open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

/-- A common integer rescaling keeps all depths integral and allows
all steps to be placed inside a prescribed analytic disk. -/
noncomputable def conditionedDepth (scale m : ℕ) (j : Fin m) : ℕ := scale * node m j ^ 2

/-- The conditioned design has positive actual depths. -/
theorem conditioned_depth_pos (scale m : ℕ) (hs : 0 < scale) (hm : 0 < m) (j : Fin m) :
    0 < conditionedDepth scale m j := Nat.mul_pos hs (pow_pos (node_pos m hm j) _)

/-- Positive common rescaling preserves distinctness of the integer depths. -/
theorem conditioned_depth_injective (scale m : ℕ) (hs : 0 < scale) (hm : 0 < m) :
    Function.Injective (conditionedDepth scale m) := by
  intro i j h
  apply (node_strictAnti m hm).injective
  have hh : node m i ^ 2 = node m j ^ 2 := Nat.eq_of_mul_eq_mul_left hs h
  have hi : (0 : ℝ) ≤ (node m i : ℝ) := by positivity
  have hj : (0 : ℝ) ≤ (node m j : ℝ) := by positivity
  exact_mod_cast ((sq_eq_sq₀ hi hj).mp (by exact_mod_cast hh))

/-- The same Chebyshev weights cancel every lower-order qDRIFT
moment after a common rescaling of all integer depths. -/
theorem conditioned_depth_moments (scale m : ℕ) (hm : 0 < m) (k : ℕ) (hk : k < m) :
    (∑ j : Fin m, weight m j * ((conditionedDepth scale m j : ℝ)⁻¹)^k) = (0 : ℝ)^k := by
  have h := weight_moments m hm k hk
  calc
    _ = (∑ j : Fin m, weight m j / (node m j : ℝ) ^ (2 * k)) / (scale : ℝ)^k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [conditionedDepth, Nat.cast_mul, Nat.cast_pow, inv_pow, mul_pow, pow_mul]
      rw [← pow_mul]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [h]; cases k <;> simp

/-- The maximum physical depth is at most `scale (16 m² + 1)²`. -/
theorem conditioned_depth_bound (scale m : ℕ) (hm : 0 < m) (j : Fin m) :
    conditionedDepth scale m j ≤ scale * (16 * m^2 + 1)^2 := by
  have hb := node_bound m hm j
  have hd : (1 : ℝ) ≤ 2 * (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h := (div_le_self (by positivity : 0 ≤ 16 * (m : ℝ)^2) hd)
  have hn : (node m j : ℝ) ≤ 16 * (m : ℝ)^2 + 1 :=
    hb.trans (_root_.add_le_add h le_rfl)
  have hn' : node m j ≤ 16 * m^2 + 1 := by exact_mod_cast hn
  unfold conditionedDepth
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _)

/-- The absolute weights of this integer-depth design grow logarithmically. -/
theorem conditioned_depth_mass (m : ℕ) (hm : 0 < m) :
    (∑ j : Fin m, |weight m j|) ≤
      (2 + 2 / Real.log 2) * Real.log ((m : ℝ) + 1) := weight_mass_bound m hm

end Qatlib.Papers.RandDepth24.MainResults
