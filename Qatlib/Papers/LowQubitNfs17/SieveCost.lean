/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Smooth relations and the low-resource number field sieve

We formalize the relation predicate in Algorithm 2 and the leading exponent calculation in
[BernsteinBiasseMosca2017], Sections 3.1 and 4.3
([locked manuscript](https://cr.yp.to/papers/grovernfs-20170419.pdf)).
The smoothness density assumption is represented by an explicit inequality on the parameters.
The quantum search, classical linear algebra, and workspace bounds are charged separately.
The reversible smoothness test, number-field arithmetic implementation, and actual success
probability are external to the model.
-/

namespace Qatlib.Papers.LowQubitNfs17

open scoped BigOperators

/-- A positive integer is smooth when all its prime divisors are within the bound. -/
def Smooth (bound n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ bound

/-- The product is smooth precisely when both positive factors are smooth. -/
theorem smooth_mul_iff (bound a b : ℕ) :
    Smooth bound (a * b) ↔ Smooth bound a ∧ Smooth bound b := by
  constructor
  · rintro ⟨hprod, hprime⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hprod)
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hprod)
    exact ⟨⟨ha, fun p hp hd => hprime p hp (dvd_mul_of_dvd_left hd b)⟩,
      ⟨hb, fun p hp hd => hprime p hp (dvd_mul_of_dvd_right hd a)⟩⟩
  · rintro ⟨⟨ha, hpa⟩, ⟨hb, hpb⟩⟩
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    intro p hp hpab
    rcases hp.dvd_mul.mp hpab with h | h
    · exact hpa p hp h
    · exact hpb p hp h

/-- Homogenize the polynomial for the integer norm `(-b)^d f(-a/b)`. -/
def homogeneousValue {d : ℕ} (coeff : Fin (d + 1) → ℤ) (a b : ℤ) : ℤ :=
  ∑ i, coeff i * a ^ i.val * (-b) ^ (d - i.val)

/-- Algorithm 2's smoothness predicate on a primitive relation. -/
def SmoothRelation {d : ℕ} (coeff : Fin (d + 1) → ℤ)
    (bound : ℕ) (m a b : ℤ) : Prop :=
  a.natAbs.Coprime b.natAbs ∧
    Smooth bound ((a + b * m).natAbs * (homogeneousValue coeff a b).natAbs)

/-- The marked product test and the two separate norm tests have the same meaning. -/
theorem smooth_relation_iff {d : ℕ} (coeff : Fin (d + 1) → ℤ)
    (bound : ℕ) (m a b : ℤ) :
    SmoothRelation coeff bound m a b ↔ a.natAbs.Coprime b.natAbs ∧
      Smooth bound (a + b * m).natAbs ∧ Smooth bound (homogeneousValue coeff a b).natAbs := by
  simp only [SmoothRelation, smooth_mul_iff]

/-- The smoothness heuristic must leave at least the factor-base exponent of relations. -/
def EnoughRelations (β δ ε : ℝ) : Prop :=
  (2 / δ + δ * ε) ≤ 3 * β * (2 * ε - β)

/-- The relation supply condition is the feasibility inequality of Section 3.1. -/
theorem enough_relations_iff (β δ ε : ℝ) (hβ : 0 < β) :
    EnoughRelations β δ ε ↔ β ≤ 2 * ε - (2 / δ + δ * ε) / (3 * β) := by
  rw [EnoughRelations, le_sub_comm, div_le_iff₀ (by positivity : 0 < 3 * β)]
  rw [mul_comm (2 * ε - β)]

/-- The time exponent takes the larger of quantum relation search and classical linear algebra. -/
def timeExponent (β ε : ℝ) : ℝ := max (ε + β / 2) (2 * β)

/-- There are `L^β` blocks, each with the square-root search exponent `ε - β/2`.
Their product is the quantum relation-search budget in the paper. -/
theorem search_exponent_composition (L β ε : ℝ) (hL : 0 < L) :
    L ^ β * L ^ (ε - β / 2) = L ^ (ε + β / 2) := by
  rw [← Real.rpow_add hL, show β + (ε - β / 2) = ε + β / 2 by ring]

/-- Summing the quantum search and classical post-processing costs preserves the larger
leading exponent. The separate component bounds are explicit inputs. -/
theorem total_time_le (L β ε quantumSearch classicalAlgebra : ℝ) (hL : 1 ≤ L)
    (hquantum : quantumSearch ≤ L ^ (ε + β / 2)) (hclassical : classicalAlgebra ≤ L ^ (2 * β)) :
    quantumSearch + classicalAlgebra ≤ 2 * L ^ timeExponent β ε := by
  have hq := Real.rpow_le_rpow_of_exponent_le hL (le_max_left (ε + β / 2) (2 * β))
  have hc := Real.rpow_le_rpow_of_exponent_le hL (le_max_right (ε + β / 2) (2 * β))
  simpa only [timeExponent, two_mul] using
    add_le_add (hquantum.trans hq) (hclassical.trans hc)

/-- The normalized search and linear-algebra exponents obey the same cubic bound
on either side of their balancing point. -/
private theorem normalized_time_bound (ratio : ℝ) (h : 1 / 2 < ratio) :
    3 * (2 * ratio - 1) ^ 2 ≤ ratio * max (ratio + 1 / 2) 2 ^ 3 := by
  by_cases hsmall : ratio ≤ 3 / 2
  · rw [max_eq_right (by linarith)]
    have hprod := mul_nonneg (show 0 ≤ 3 - 2 * ratio by linarith)
      (show 0 ≤ 6 * ratio - 1 by linarith)
    nlinarith only [hprod]
  · rw [max_eq_left (by linarith)]
    let offset := ratio - 3 / 2
    have hoffset : 0 ≤ offset := sub_nonneg.mpr (le_of_not_ge hsmall)
    calc
      _ ≤ 3 * (2 * ratio - 1) ^ 2 +
        (2 * offset + 9 * offset ^ 2 + (15 / 2) * offset ^ 3 + offset ^ 4) :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [offset]; ring

/-- Every feasible positive parameter choice has a cubed time exponent at least
`8 / 3`. This lower bound is for the leading-expression optimization model. -/
theorem time_exponent_cube_ge (β δ ε : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hfeasible : EnoughRelations β δ ε) :
    8 / 3 ≤ timeExponent β ε ^ 3 := by
  change 2 / δ + δ * ε ≤ 3 * β * (2 * ε - β) at hfeasible
  have hsum : 0 < 2 / δ + δ * ε := by positivity
  have hgap : 0 < 2 * ε - β :=
    pos_of_mul_pos_right (hsum.trans_le hfeasible) (by positivity : 0 ≤ 3 * β)
  have hprod : (2 / δ) * (δ * ε) = 2 * ε := by field_simp
  have hAM : 8 * ε ≤ (2 / δ + δ * ε) ^ 2 := by
    nlinarith only [sq_nonneg (2 / δ - δ * ε), hprod]
  have hsquare := hAM.trans (pow_le_pow_left₀ hsum.le hfeasible 2)
  let ratio := ε / β
  let normalized := max (ratio + 1 / 2) 2
  have hεeq : ε = β * ratio := by dsimp [ratio]; field_simp
  have hratio : 1 / 2 < ratio := (lt_div_iff₀ hβ).mpr (by linarith only [hgap])
  have hnormalized : 0 ≤ normalized := le_trans (by norm_num) (le_max_right _ _)
  have htime : timeExponent β ε = β * normalized := by
    unfold timeExponent normalized
    rw [mul_max_of_nonneg _ _ hβ.le, hεeq]
    congr 1 <;> ring
  have hratioCost : 8 * ratio ≤ (9 * (2 * ratio - 1) ^ 2) * β ^ 3 := by
    apply (mul_le_mul_iff_right₀ hβ).mp
    calc
      _ = 8 * ε := by rw [hεeq]; ring
      _ ≤ (3 * β * (2 * ε - β)) ^ 2 := hsquare
      _ = _ := by rw [hεeq]; ring
  have hfactor : 0 < 9 * (2 * ratio - 1) ^ 2 := by
    have hpos : 0 < 2 * ratio - 1 := by linarith
    positivity
  apply (mul_le_mul_iff_right₀ hfactor).mp
  calc
    _ = 8 * (3 * (2 * ratio - 1) ^ 2) := by ring
    _ ≤ 8 * (ratio * normalized ^ 3) :=
      mul_le_mul_of_nonneg_left (normalized_time_bound ratio hratio) (by norm_num)
    _ = (8 * ratio) * normalized ^ 3 := by ring
    _ ≤ ((9 * (2 * ratio - 1) ^ 2) * β ^ 3) * normalized ^ 3 :=
      mul_le_mul_of_nonneg_right hratioCost (pow_nonneg hnormalized _)
    _ = _ := by rw [htime]; ring

/-- The paper's balanced parameter choice attains the cubed exponent `8 / 3`. -/
theorem balanced_parameters_attain (β : ℝ) (hβ : 0 < β) (hcube : β ^ 3 = 1 / 3) :
    EnoughRelations β (2 * β) (3 * β / 2) ∧ timeExponent β (3 * β / 2) ^ 3 = 8 / 3 := by
  have hquot : 2 / (2 * β) = 3 * β ^ 2 :=
    (div_eq_iff (by positivity : 2 * β ≠ 0)).mpr (by nlinarith only [hcube])
  constructor
  · unfold EnoughRelations
    rw [hquot]
    ring_nf
    exact le_rfl
  · have ht : 3 * β / 2 + β / 2 = 2 * β := by ring
    rw [timeExponent, ht, max_self, mul_pow, hcube]
    norm_num

/-- The feasible positive parameters attain the minimum from Section 3.1. -/
theorem exists_balanced_parameters :
    ∃ β : ℝ, 0 < β ∧ EnoughRelations β (2 * β) (3 * β / 2) ∧
      timeExponent β (3 * β / 2) ^ 3 = 8 / 3 := by
  let β : ℝ := (1 / 3 : ℝ) ^ (1 / 3 : ℝ)
  have hβ : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hc : β ^ 3 = 1 / 3 := by
    change ((1 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 3
    rw [← Real.rpow_mul_natCast (by norm_num)]
    rw [show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact ⟨β, hβ, balanced_parameters_attain β hβ hc⟩

/-- The logical width comparison is separate from both time components. It assumes
the reversible workspace bound in the bit length of the norm and the norm size bound. -/
theorem logical_width_le (workspace normBits logN circuitFactor sizeFactor : ℝ)
    (hcircuit : 0 ≤ circuitFactor) (hspace : workspace ≤ circuitFactor * normBits)
    (hsize : normBits ≤ sizeFactor * logN ^ (2 / 3 : ℝ)) :
    workspace ≤ circuitFactor * sizeFactor * logN ^ (2 / 3 : ℝ) := by
  simpa only [mul_assoc] using hspace.trans (mul_le_mul_of_nonneg_left hsize hcircuit)

end Qatlib.Papers.LowQubitNfs17
