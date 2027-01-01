/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Power-law regimes for optimized search programs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics

namespace Prior
variable {n : ℕ} {k : ℝ}

/-- Proposition 2.5 in terms of expected costs of actual strategies, including
the three logarithmic transition points. -/
theorem all_regimes (hk : k < 0) :
    ((-1 < k ∧ k < 0) →
        IsTheta atTop (D k) (fun n => (n : ℝ)))
  ∧ ((-1 < k ∧ k < 0) →
        IsTheta atTop (Q k) (fun n => Real.sqrt (n : ℝ)))
  ∧ ((k = -1) →
        IsTheta atTop (D k)
          (fun n => (n : ℝ) / Real.log (n : ℝ)))
  ∧ ((k = -1) →
        IsTheta atTop (Q k)
          (fun n => Real.sqrt (n : ℝ) / Real.log (n : ℝ)))
  ∧ ((-2 < k ∧ k < -1) →
        IsTheta atTop (D k)
          (fun n => (n : ℝ) ^ (k + 2)))
  ∧ ((-(3 : ℝ) / 2 < k ∧ k < -1) →
        IsTheta atTop (Q k)
          (fun n => (n : ℝ) ^ (k + 3 / 2)))
  ∧ ((k = -2) →
        IsTheta atTop (D k) (fun n => Real.log (n : ℝ)))
  ∧ ((k = -(3 : ℝ) / 2) →
        IsTheta atTop (Q k) (fun n => Real.log (n : ℝ)))
  ∧ ((k < -2) →
        IsTheta atTop (D k) (fun _ => (1 : ℝ)))
  ∧ ((k < -(3 : ℝ) / 2) →
        IsTheta atTop (Q k) (fun _ => (1 : ℝ))) := by
  have he : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hh := prop_2_5 k hk (Q k)
    (he.mono fun _ h => (quantum_bound hk h).1)
    (he.mono fun _ h => by
      obtain ⟨ha,hb,_⟩ := quantum_bound hk h
      linarith only [ha,hb])
    (he.mono fun _ h => (quantum_bound hk h).2.2)
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := hh
  have hd := thetaD hk
  have hq := thetaQ hk
  exact ⟨fun h => hd.trans (a h),fun h => hq.trans (b h),
    fun h => hd.trans (c h),fun h => hq.trans (d h),
    fun h => hd.trans (e h),fun h => hq.trans (f h),
    fun h => hd.trans (g h),fun h' => hq.trans (h h'),
    fun h => hd.trans (i h),fun h => hq.trans (j h)⟩

/-- Corollary 2.6 with the exponent chosen as in the source proof. -/
theorem separation (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1/2) :
    ∃ k : ℝ, -2 < k ∧ k < -(3:ℝ)/2 ∧
      IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (1/2 - ε)) (D k) ∧
      IsBigO atTop (Q k) (fun _ : ℕ => (1:ℝ)) := by
  obtain ⟨k,ha,hb,hd,hq⟩ := cor_2_6 ε hε hsmall
  have hk : k < 0 := by linarith only [hb]
  exact ⟨k,ha,hb,hd.trans (thetaD hk).2,(thetaQ hk).1.trans hq⟩

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
