/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite coefficients for the true low eigenstates

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s q : ℝ}

/-- Reciprocal of the nonzero population of unmarked vertices. -/
def small (n : ℕ) := 1/((n:ℝ)-1)

/-- Product of the inverse degree separation and inverse hopping rate. -/
def gain (n k m : ℕ) := offset n k m / gammaC2 k n m

/-- Squared norm of the neighbor correction. -/
def weight (n k m : ℕ) := (k:ℝ) * (offset n k m)^2

/-- The exact finite correction used to center the low-energy polynomial. -/
theorem shift_identity (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) :
    gain n k m * gammaC2 k n m = offset n k m ∧
    gain n k m * (gammaC2 k n m*k-1) = weight n k m := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hg : 0 < gammaC2 k n m := by unfold gammaC2; positivity
  have ht := total_pos hn hk m
  have hd : 0 < ((n:ℝ)-1)*m := by positivity
  refine ⟨div_mul_cancel₀ _ hg.ne',?_⟩
  rw [gain,weight]
  field_simp
  have he : gammaC2 k n m * ((k:ℝ)-k*offset n k m) = 1 := by
    rw [gammaC2,offset]
    field_simp
    unfold total
    ring
  linear_combination offset n k m * he

/-- Bounds controlling the location of the low pair. -/
theorem gain_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    0 ≤ gain n k m ∧ gain n k m ≤ 2 ∧
      0 ≤ weight n k m ∧ weight n k m ≤ 8*ρ n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hg : 0 < gammaC2 k n m := by unfold gammaC2; positivity
  obtain ⟨ha,ha',_⟩ := offset_bound h hk hb hm
  have hp : (0:ℝ) < k := by positivity
  refine ⟨div_nonneg ha hg.le,?_,by unfold weight; positivity,?_⟩
  · rw [gain,div_le_iff₀ hg]
    have he : 0 < 1 / (((n:ℝ)-1)*m) := by positivity
    rw [gammaC2]
    simp only [div_eq_mul_inv] at ha' he ⊢
    linarith only [he,ha']
  · have he : weight n k m ≤ 4/(k:ℝ) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 2) hp.le).trans_eq ?_
      field_simp
      ring
    refine he.trans ?_
    rw [ρ,← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
    linarith only [large_degree h hk hb hm]

/-- Converting a contribution to the uniform direction. -/
theorem small_eq (hn : 1 < n) : (1+small n)*(ρ n)^2 = small n := by
  have he : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  rw [rho_sq,small]
  field_simp
  ring

/-- Bounds in the large-order range used for the root brackets. -/
theorem small_bounds (hn : 65536 ≤ n) :
    0 < ρ n ∧ ρ n ≤ 1/256 ∧ 0 < small n ∧ small n ≤ ρ n := by
  have he : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hh : 256 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have h₀ : 0 < n := by omega
  refine ⟨rho_pos h₀,?_,by unfold small; positivity,?_⟩
  · rw [ρ,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  rw [small,ρ,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)])

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
