/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cubic bound for the exact finite objective

Estimate the three falling-factorial terms at any admissible
Hamming weight. A loose uniform cubic bound suffices to control
the speed of the physical evolution.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Qatlib.Papers.AdiabVsAnn02.MainResults (cost13 hammingWeight)

private theorem term {a b c d R : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ R)
    (hc : |c| ≤ R) (hd : |d| ≤ R) : |a*b*c*d| ≤ a*R^3 := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,show a*R^3 = a*R*R*R by ring]
  have hR := (abs_nonneg _).trans hb
  gcongr

/-- Operator entries of the final cost have at most cubic magnitude. -/
theorem cost_bound {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Bool) :
    |cost x| ≤ 3*(n:ℝ)^3 := by
  let w : ℝ := hammingWeight x
  have h0 : 0 ≤ w := Nat.cast_nonneg _
  have hw : w ≤ n := by unfold w; exact_mod_cast weight_le x
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hw' : |w| ≤ n := by rwa [abs_of_nonneg h0]
  have hv : |(n:ℝ)-w| ≤ n := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv' : |(n:ℝ)-w-1| ≤ n := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |w-1| ≤ n := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |w-2| ≤ n := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold cost cost13
  push_cast
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (term (by norm_num) hw' hv hv')
    (term (by norm_num) hw' h1 hv)) (term (by norm_num) hw' h1 h2)).trans
  linarith only [show (0:ℝ) ≤ (n:ℝ)^3 by positivity]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
