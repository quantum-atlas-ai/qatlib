/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.SineFailure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of (A.7) for a permitted sample-dependent tie rule

This uses arity three and distinct scopes. The obstruction does not
require a small number of clauses relative to the degree. The leading
term on the proposed right side may use any nonnegative variance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Collision

open Estimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem error {C : ℝ} {D : ℕ} (hD : 0 < D) (h : 16*C < D) :
    C / (D * Real.sqrt D) < 1/16 := by
  have hs : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by exact_mod_cast hD)
  rw [div_lt_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) D)]

/-- Arbitrarily large violations of the lower bound in (A.7).
Here D√D is D to the three-halves power, and the phase is 1/√D.
The variance may refer either to the selected coefficient or
to an individual, preselected coefficient. -/
theorem equationA7_counterexample (C : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (D m : ℕ) (hm : 0 < m), N ≤ D ∧ 0 < D ∧ D ≤ m ∧ (D:ℝ)^3/m < ε ∧
      (family D hm).Typical ∧ Function.Injective (family D hm).scope ∧
      (family D hm).BoundedArity 3 ∧ (family D hm).BoundedDegree D ∧
      (Finset.univ.filter fun i => Sum.inl (false,none) ∈ (family D hm).scope i).card = D ∧
      ∀ i : Fin m, i.val < D →
        (family D hm).instanceLaw.variance (selected hm D i) = 0 ∧
        sine hm D i ≤ -1/16 ∧
        ∀ v M : ℝ, 0 ≤ v →
          sine hm D i < 2*v*Real.exp (-2*M)/Real.sqrt D - C / (D*Real.sqrt D) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (16*C) (1/ε))
  obtain ⟨D,hd,hD,hg,hl,hu⟩ := ladder (a+N)
  have hb : max (16*C) (1/ε) < (D:ℝ) := ha.trans_le (Nat.cast_le.mpr (by omega))
  have hm : D ≤ D^4 := Nat.le_self_pow (by decide) _
  have hp : 0 < D^4 := hD.trans_le hm
  refine ⟨D,D^4,hp,by omega,hD,hm,?_,typical hp D,distinct D _,fun i =>
    (maximal hp D i true).1.le,degree hp hD hm,attained hp hm false,fun i hi =>
      ⟨variance hp D i,negative hp hm hD hg hl hu hi,fun v M hv => ?_⟩⟩
  · have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hb)
    rw [Nat.cast_pow,show (D:ℝ)^3 / (D:ℝ)^4 = 1/D by field_simp,div_lt_iff₀ (by positivity)]
    exact h.trans_eq (mul_comm _ _)
  · have he := error hD ((le_max_left _ _).trans_lt hb)
    have hv' : 0 ≤ 2*v*Real.exp (-2*M)/Real.sqrt D := by positivity
    linarith only [negative hp hm hD hg hl hu hi,he,hv']

end Qatlib.Papers.QAOACSP16.MainResults.Collision
