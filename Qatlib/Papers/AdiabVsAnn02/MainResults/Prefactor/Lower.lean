/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Exclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform polynomial lower bound with the exact action
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

private theorem poincare_charge (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Ico (0:ℝ) 1,
      1 ≤ 4*(n:ℝ)^4*charge n (instantonAction q t θ φ) H*symGapAt q n s := by
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply Ultrafilter.eventually_imp.mpr
  intro hs
  let C := fun n => charge n (instantonAction q t θ φ) H
  rcases U.em (fun n => 4*(n:ℝ)^4*C n*symGapAt q n (S n) < 1) with hg|hg
  · have hb : ∀ᶠ n in U, ∃ x i j k, Bottleneck q n (S n) x i j k (C n) := by
      filter_upwards [(eventually_ge_atTop 4).filter_mono hU,hs,hg] with n hn ht he
      exact bottleneck_exists hn hq ht (exp_pos _).le he
    obtain ⟨X,hx⟩ := ActionRate.select hb
    obtain ⟨I,hi⟩ := ActionRate.select hx
    obtain ⟨J,hj⟩ := ActionRate.select hi
    obtain ⟨P,hp⟩ := ActionRate.select hj
    exact (no_obstruction hw hq hr hh hU hp).elim
  exact hg.mono fun _ h => le_of_not_gt h

private theorem normalize_charge (hn : 4 ≤ n) (r H : ℝ) :
    4*(n:ℝ)^4*charge n r H ≤ exp (n*r+(8*H+10)*log n) := by
  have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
  have he : 4*(n:ℝ)^4 ≤ (n:ℝ)^5 := by
    rw [pow_succ (n:ℝ) 4,mul_comm]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ charge n r H from (exp_pos _).le)).trans_eq
  rw [charge,power_exp (by omega : 0 < n)]
  congr 1
  push_cast
  ring

/-- A single fixed coefficient works simultaneously for all times of
the closed interpolation path, including its two endpoints. -/
theorem lower_uniform (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      exp (-(n*instantonAction q t θ φ+(8*H+10)*log n)) ≤ symGapAt q n s := by
  filter_upwards [poincare_charge hw hq hr hh,eventually_ge_atTop 4] with n he hn
  let A := n*instantonAction q t θ φ+(8*H+10)*log n
  have hl : Set.Ico (0:ℝ) 1 ⊆ {s | exp (-A) ≤ symGapAt q n s} := by
    intro s hs
    change exp (-A) ≤ symGapAt q n s
    rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
    exact (he s hs).trans (mul_le_mul_of_nonneg_right (normalize_charge hn _ _)
      (symmetric_positive_at hq (by omega : 3 ≤ n) hs.2.le).le)
  have hu := closure_minimal hl (isClosed_le continuous_const (symmetric_continuous q n))
  rw [closure_Ico zero_ne_one] at hu
  exact fun _ h => hu h

/-- Polynomially accurate lower estimate at the minimum. -/
theorem lower_minimum (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H) :
    ∀ᶠ n : ℕ in atTop,
      exp (-(n*instantonAction q t θ φ+(8*H+10)*log n)) ≤ symGap q n := by
  filter_upwards [lower_uniform hw hq hr hh] with n he
  obtain ⟨s,hs,h⟩ := symmetric_attains q n
  exact (he s hs).trans_eq h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
