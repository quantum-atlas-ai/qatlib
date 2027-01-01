/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Separate
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Objective
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear variance bound for the measured clause count

The dependency count is uniform over all signs and angles of
the circuit. It depends on the arity, degree and depth only.
There is no girth or random-graph assumption in this estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Circuit

variable {V E Ω : Type}

/-- Actual contribution of a single clause in a measured string. -/
def reward (H : E → Finset V) (J : E → Bool) (e : E) (x : V → Bool) :=
  (1 + signedSpin H J e x) / 2

/-- The clause is either satisfied or unsatisfied. -/
theorem reward_unit (H : E → Finset V) (J : E → Bool) (e : E) (x : V → Bool) :
    0 ≤ reward H J e x ∧ reward H J e x ≤ 1 := by
  have hs : signedSpin H J e x ^ 2 = 1 := by
    rw [signedSpin,mul_pow,parity,← Finset.prod_pow]
    have h (b) : spin b ^ 2 = 1 := by cases b <;> norm_num [spin]
    simp [h]
  rw [sq_eq_one_iff] at hs
  rcases hs with hs|hs <;> norm_num [reward,hs]

/-- A clause score uses just the incident spins. -/
theorem reward_reads (H : E → Finset V) (J : E → Bool) (e : E) :
    reads (· ∈ H e) (reward H J e) := by
  intro x y h
  have he : parity (H e) y = parity (H e) x :=
    Finset.prod_congr rfl fun v hv => congrArg spin (h v hv)
  rw [reward,reward,signedSpin,signedSpin,he]

variable [Fintype Ω] (w : Ω → ℝ)

private def covar (X Y : Ω → ℝ) :=
  (∑ x, w x * (X x * Y x)) - (∑ x, w x * X x) * (∑ x, w x * Y x)

private theorem covar_le (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (X Y : Ω → ℝ) (hx : ∀ x, 0 ≤ X x ∧ X x ≤ 1)
    (hy : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1) : covar w X Y ≤ 1 := by
  refine (sub_le_self _ (mul_nonneg
    (Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (hx x).1)
    (Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (hy x).1))).trans ?_
  refine (Finset.sum_le_sum fun x _ => ?_).trans_eq ht
  exact mul_le_of_le_one_right (hn x) ((mul_le_of_le_one_right (hx x).1 (hy x).2).trans (hx x).2)

variable [Fintype E]

private theorem covariance_sum (ht : ∑ x, w x = 1) (X : E → Ω → ℝ) :
    (∑ x, w x * ((∑ e, X e x) - ∑ y, w y * (∑ e, X e y))^2) =
      ∑ r, ∑ s, covar w (X r) (X s) := by
  let F (x : Ω) := ∑ e, X e x
  let m := ∑ y, w y * F y
  have hm : m = ∑ e, ∑ y, w y * X e y := by
    simp only [m,F,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hs : ∑ x, w x * (F x * F x) =
      ∑ r, ∑ s, ∑ x, w x * (X r x * X s x) := by
    simp only [F,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ = ∑ x, (w x * (F x * F x) - 2*m*(w x * F x) + (m*m)*w x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change w x * (F x - m)^2 = _
      ring
    _ = (∑ x, w x * (F x * F x)) - m*m := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,ht]
      change _ - 2*m*m + _ = _
      ring
    _ = _ := by
      rw [hs,hm,Finset.sum_mul_sum]
      simp only [covar,Finset.sum_sub_distrib]

variable [Fintype V] [DecidableEq V] [DecidableEq E]
variable {p k D : ℕ} (β γ : Fin p → ℝ) {H : E → Finset V} (J : E → Bool)

/-- The variance of the unnormalized measured count is at most
the number of clauses times the bound on one dependency ball. -/
theorem score_variance (hu : uniform H k) (hd : regular H D) :
    ∑ x, probability β γ (cost H J D) x *
        (score H J x - ∑ y, probability β γ (cost H J D) y * score H J y)^2 ≤
      (Fintype.card E : ℝ) * (((k+1)*(D+1))^(p+p+1) : ℕ) := by
  let P := probability β γ (cost H J D)
  let X := reward H J
  let K := ((k+1)*(D+1))^(p+p+1)
  change (∑ x, P x * ((∑ e, X e x) - ∑ y, P y * (∑ e, X e y))^2) ≤
    (Fintype.card E : ℝ) * K
  rw [covariance_sum P (probability_total _ _ _) X,← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro r _
  let B := edges H r (p+p+1)
  have he : ∑ s ∈ B, covar P (X r) (X s) = ∑ s, covar P (X r) (X s) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have h : Disjoint (vertices H r p) (vertices H s p) :=
      Finset.disjoint_left.mpr fun _ hv hv' => hs (meeting H r hv hv')
    exact sub_eq_zero.mpr (separate β γ D J hu r s h (reward_reads H J r) (reward_reads H J s))
  rw [← he]
  have hbound := Finset.sum_le_card_nsmul B (fun s => covar P (X r) (X s)) 1
    (fun s _ => covar_le P (probability_nonneg _ _ _) (probability_total _ _ _)
      _ _ (reward_unit H J r) (reward_unit H J s))
  rw [nsmul_eq_mul,mul_one] at hbound
  exact hbound.trans (Nat.cast_le.mpr (edge_volume r hu hd _))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
