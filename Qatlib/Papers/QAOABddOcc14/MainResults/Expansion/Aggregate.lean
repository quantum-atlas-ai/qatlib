/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Clause
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Equations (26)–(37) with the linear term kept separate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

open Readout
open Real (pi)
variable {p : Triple n} {A : E3Instance n}

/-- Coefficients after removing the linear part and truncating at k. -/
def higher (A : E3Instance n) (k : ℕ) (p : Triple n) (j : ℕ) : ℝ :=
  if j = 1 ∨ k < j then 0 else 1/2 * coeff A p j

/-- The nonzero higher-order terms are all odd and start at order three. -/
theorem higher_support (A : E3Instance n) (k : ℕ) (p : Triple n) (j : ℕ)
    (h : higher A k p j ≠ 0) : Odd j ∧ 3 ≤ j ∧ j ≤ k := by
  unfold higher at h
  split at h
  · contradiction
  next he =>
    have ho : Odd j := by
      rcases Nat.even_or_odd j with e|e
      · exact (h (by rw [coeff_even _ _ e,mul_zero])).elim
      · exact e
    exact ⟨ho,by rw [Nat.odd_iff] at ho;omega,by omega⟩

/-- The finite correction to the linear approximation in (26). -/
def highPart (A : E3Instance n) (k : ℕ) (p : Triple n) (γ : ℝ) :=
  ∑ j ∈ Finset.range (k+1), higher A k p j * γ^j

/-- Extract the physical linear contribution of one marked triple. -/
theorem split_linear (hp : p ∈ presentTriples A) (hk : Odd k) (γ : ℝ) :
    1/2 * truncated A p k γ = 1/2 * γ + highPart A k p γ := by
  have hk' : 1 ∈ Finset.range (k+1) := Finset.mem_range.mpr (by
    obtain ⟨m,rfl⟩ := hk; omega)
  rw [truncated,Finset.mul_sum,highPart,← sub_eq_iff_eq_add,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem 1 hk']
  · simp [higher,coeff_one hp]
  · intro j hj hn
    have hle : ¬ k < j := by rw [Finset.mem_range] at hj;omega
    rw [higher,ite_eq_right (not_or.mpr ⟨hn,hle⟩)]
    ring

/-- The polynomial of (35) evaluated using the existing coefficient API. -/
theorem high_sum (A : E3Instance n) (k : ℕ) (γ : ℝ) :
    aggPoly A (highPart A k) γ =
      ∑ j ∈ Finset.range (k+1), aggCoeff A (higher A k) j * γ^j :=
  polySum A _ _ k (fun _ _ => rfl) γ

/-- The summed correction has no constant, linear or even power. -/
theorem supported (A : E3Instance n) (k j : ℕ)
    (h : aggCoeff A (higher A k) j ≠ 0) : Odd j ∧ 3 ≤ j ∧ j ≤ k :=
  coeffSupport A _ k (higher_support A k) j h

/-- Linear term plus all higher Taylor terms in Equation (35). -/
def model (A : E3Instance n) (k : ℕ) (γ : ℝ) :=
  (A.numEquations:ℝ)/2 * γ + aggPoly A (highPart A k) γ

/-- Combine the actual per-clause Taylor polynomials without changing
the normalization. -/
theorem model_eq (A : E3Instance n) (hk : Odd k) (γ : ℝ) :
    model A k γ = 1/2 * ∑ p ∈ presentTriples A, truncated A p k γ := by
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun p hp => split_linear hp hk γ),
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,model,aggPoly,presentCount]
  ring

/-- Error in (37) for the actual alternating state. The physical clause
normalization gives an extra factor of one half. -/
theorem aggregate (hb : A.BoundedOccurrence D) (hD : 0 < D) (hk : Odd k) (γ : ℝ) :
    |qaoaExp A (-γ) (pi/4) - model A k γ| ≤
      A.numEquations / (2:ℝ) * (9 * Real.sqrt D * |γ|)^(k+2) := by
  rw [physical,model_eq _ hk,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ hp => clause_error hp hb hD hk γ))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,presentCount]
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
