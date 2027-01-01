/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear planar repetition cost including a single initialization unit

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

/-- A strengthened planar estimate for the physical Hamiltonian. -/
theorem planar_budget (hg : 0 < γ) (ht : 0 ≤ t) (w : V n 2) :
    (n:ℝ)^2 * success γ w t ≤ planarConstant^2 * (1+t) := by
  have hx := pow_le_pow_left₀ (by positivity) (planar_envelope hg ht w) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_comm _ ((n:ℝ)^2)] at hx
  exact hx

/-- Counting one unit per preparation recovers the full classical lower bound
Ω(N), strengthening the order Ω(N/log N) in the corrected reading of (115). -/
theorem planar_paid (hg : 0 < γ) (ht : 0 ≤ t) (w : V n 2) :
    (n:ℝ)^2 / planarConstant^2 ≤ (1+t) / success γ w t := by
  have hp : 0 < planarConstant := by linarith [planarConstant_ge]
  rw [div_le_div_iff₀ (by positivity) (success_pos hg w t),mul_comm (1+t)]
  exact planar_budget hg ht w

theorem planar_duration (hg : 0 < γ) (ht : 1 ≤ t) (w : V n 2) :
    (n:ℝ)^2 / planarConstant^2 ≤ 2 * (t / success γ w t) :=
  (planar_paid hg (zero_le_one.trans ht) w).trans (paid_to_duration w ht)

/-- A fixed budget of independently prepared trials, allowing a different
positive coupling and a different time in every trial. -/
theorem planar_schedule {ι : Type} (s : Finset ι) (G T : ι → ℝ) (w : V n 2)
    (hg : ∀ i ∈ s, 0 < G i) (ht : ∀ i ∈ s, 0 ≤ T i) :
    (n:ℝ)^2 * (1 - ∏ i ∈ s, (1 - success (G i) w (T i))) ≤
      planarConstant^2 * ∑ i ∈ s, (1 + T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hg j (mem_insert_of_mem hj))
      (fun j hj => ht j (mem_insert_of_mem hj))
    have hx := planar_budget (hg i (mem_insert_self _ _)) (ht i (mem_insert_self _ _)) w
    rw [prod_insert hi,sum_insert hi]
    have hu : ∏ j ∈ s, (1 - success (G j) w (T j)) ≤ 1 :=
      prod_le_one₀ (fun j _ => sub_nonneg.mpr (success_le_one _ _ _))
        (fun j _ => sub_le_self _ (by unfold success;positivity))
    linarith [mul_le_mul_of_nonneg_left hu
      (by unfold success;positivity : 0 ≤ (n:ℝ)^2 * success (G i) w (T i))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
