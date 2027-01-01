/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Correction
public import Qatlib.Papers.NoGlobalSym14.PerturbBounds.CaseTwoCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact condition behind the expansion of equation (9)

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open ScalarModels
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The quantity D of the second perturbation block. -/
def separation (k l m : ℕ) : ℝ := (k:ℝ)-l+m

/-- The normalization C in the paper, before any approximation. -/
def coefficient (k l m : ℕ) := 1/Real.sqrt (1+(separation k l m)^2/k)

/-- The overlap in the displayed effective evolution. -/
def overlap (n k l m : ℕ) := case2Overlap (coefficient k l m) n k m

/-- The ratio in (8). -/
def factor (n k l m : ℕ) := separation k l m / ((m:ℝ)*n/k)

/-- Dimensionless inverse squared scale entering (9). -/
def small (n k m : ℕ) := (k:ℝ)^3 / ((m:ℝ)*n)^2

omit [DecidableEq V] in
/-- The exact count gives the numerator with no truncation. -/
theorem separation_eq (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) : separation k l m = total n k m / k :=
  (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (numerator h hb hm))

/-- The scaled term that compares (7) with the first rate is at most
twice the inverse degree. -/
theorem correction_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    0 ≤ gammaC2 k n m * k - 1 ∧ gammaC2 k n m * k - 1 ≤ 2/(k:ℝ) := by
  have h₀ : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hp : 0 < ((n:ℝ)-1)*m := by positivity
  rw [gammaC2,add_mul,one_div_mul_cancel (by positivity : (k:ℝ) ≠ 0)]
  have e : 1 + 1/(((n:ℝ)-1)*m)*k - 1 = (k:ℝ)/(((n:ℝ)-1)*m) := by ring
  rw [e]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [square_bound h hb hm]

/-- A relative inequality for (8) valid even without a sparseness
assumption. -/
theorem factor_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    0 ≤ factor n k l m - 1 ∧ factor n k l m - 1 ≤ 2/(k:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : (m:ℝ) ≤ k := by exact_mod_cast multiplicity h hb hm
  have hx : factor n k l m - 1 = ((k:ℝ)-m)/(m*n) := by
    rw [factor,separation_eq h hk hb hm,total]
    field_simp
    ring
  rw [hx]
  refine ⟨div_nonneg (sub_nonneg.mpr he) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [square_bound h hb hm,Nat.cast_nonneg (α:=ℝ) m,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) m)]

/-- Normalizing the two terms in the square root by the same scale
keeps the small summand which cannot be dropped purely algebraically. -/
theorem overlap_eq (hn : 0 < n) (hk : 0 < k) (hm : 0 < m) (l : ℕ) :
    overlap n k l m = 1/Real.sqrt (small n k m + (factor n k l m)^2) := by
  have hx : 0 < 1+(separation k l m)^2/k := by positivity
  have hy : 0 < small n k m + (factor n k l m)^2 := by unfold small; positivity
  unfold overlap case2Overlap coefficient
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,mul_pow (k:ℝ),Real.sq_sqrt hy.le,Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)]
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt hx.le,one_pow]
  field_simp
  unfold small factor
  field_simp

/-- Ratio to the *first* scalar approximation of C, before dropping
the one in the square root of (9). -/
theorem intermediate_eq (hn : 0 < n) (hk : 0 < k) (hm : 0 < m) (l : ℕ) :
    coefficient k l m / (1 / Real.sqrt (1+((m:ℝ)*n)^2/(k:ℝ)^3)) =
      overlap n k l m * Real.sqrt (1+small n k m) := by
  unfold overlap case2Overlap
  have hc : 0 < coefficient k l m := by unfold coefficient; positivity
  apply (sq_eq_sq₀ (by positivity) (by unfold small; positivity)).mp
  have hs : 0 ≤ 1+small n k m := by unfold small; positivity
  have ht : 0 ≤ 1+((m:ℝ)*n)^2/(k:ℝ)^3 := by positivity
  rw [div_pow,div_pow,one_pow,Real.sq_sqrt ht,mul_pow _ (Real.sqrt _),
    Real.sq_sqrt hs,div_pow,mul_pow (k:ℝ),Real.sq_sqrt (by positivity)]
  unfold small
  field_simp
  ring

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
