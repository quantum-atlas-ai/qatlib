/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Dilution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Typicality without a variance floor

For m = D⁴ the exceptional probability scale D³/m is arbitrarily
small, yet every assignment on every sampled instance misses an
arbitrary prescribed gain c/√D. The degree is attained and the
active constraints are genuinely random.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dilution

open PredicateFour.CSPModel PredicateFour.CSPFamily
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {D m : ℕ} (hm : 0 < m)

/-- The ensemble and instance notions of the baseline coincide. -/
theorem family_mean (hd : D ≤ m) : (family D hm).muFamily = 1 - (D:ℝ)/(2*m) := by
  rw [CSPFamily.muFamily_eq_expect]
  change (family D hm).instanceLaw.expect (fun ω => mu ((family D hm).instance ω)) = _
  exact (congrArg (family D hm).instanceLaw.expect (funext (mean hm hd))).trans (expect_const _ _)

/-- Even the optimum can improve the baseline by at most D/(2m). -/
theorem advantage (hd : D ≤ m) (ω : Fin m → Bool) (z : Site m → Bool) :
    satFraction ((family D hm).instance ω) z ≤
      mu ((family D hm).instance ω) + (D:ℝ)/(2*m) := by
  rw [mean hm hd,sub_add_cancel]
  exact (satFraction_mem_unit _ z (fun i x => (boolean hm D i (ω i) x).1)
    (fun i x => (boolean hm D i (ω i) x).2)).2

private theorem small {c : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hg : (1/(2*c))^2 < (D:ℝ)) : (D:ℝ)/(2*(D^4:ℕ)) < c / Real.sqrt D := by
  have ht := Real.lt_sqrt_of_sq_lt hg
  have hp := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp ht)
    (by positivity : 0 < Real.sqrt D)
  calc
    _ ≤ 1/(2*(D:ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (D:ℝ)^2 ≤ (D^4:ℕ) := by
        exact_mod_cast Nat.pow_le_pow_right hD (show 2 ≤ 4 by decide)
      linarith
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hp,congrArg (fun t : ℝ => 2*c*t) (Real.sq_sqrt (Nat.cast_nonneg D))]

/-- A failure of the unrestricted typicality guarantee with
arbitrarily large degree and arbitrarily small D³/m. The same
example applies to the ensemble baseline by family_mean. -/
theorem theorem_two_counterexample {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (N : ℕ) :
    ∃ (D m : ℕ) (hm : 0 < m), N ≤ D ∧ 0 < D ∧ D ≤ m ∧
      (D:ℝ)^3 / m < ε ∧ (family D hm).Typical ∧ (family D hm).BooleanValues ∧
      Function.Injective (family D hm).scope ∧ (family D hm).BoundedArity 2 ∧
      (family D hm).BoundedDegree D ∧
      (∀ ω z, satFraction ((family D hm).instance ω) z <
        mu ((family D hm).instance ω) + c / Real.sqrt D) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((1/(2*c))^2) (1/ε))
  let D := n+N+1
  have hD : 0 < D := Nat.succ_pos _
  have he : max ((1/(2*c))^2) (1/ε) < (D:ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by unfold D;omega))
  have hd : D ≤ D^4 := Nat.le_self_pow (by decide) _
  have hm : 0 < D^4 := hD.trans_le hd
  refine ⟨D,D^4,hm,by unfold D;omega,hD,hd,?_,typical hm D,boolean hm D,distinct _ _,
    fun i => (binary hm D i).le,degree hm hD hd,fun ω z => ?_⟩
  · have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt he)
    rw [Nat.cast_pow,show (D:ℝ)^3 / (D:ℝ)^4 = 1/D by field_simp,div_lt_iff₀ (by positivity)]
    exact h.trans_eq (mul_comm _ _)
  · exact (advantage hm hd ω z).trans_lt (add_lt_add_right
      (small hc hD ((le_max_left _ _).trans_lt he)) _)

end Qatlib.Papers.QAOACSP16.MainResults.Dilution
