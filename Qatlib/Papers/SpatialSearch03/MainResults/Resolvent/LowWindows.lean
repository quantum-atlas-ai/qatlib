/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GroundWindow
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ground-energy orders at the two rates printed on page 10

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem continuum_three_pos : 0 < continuum 3 :=
  lt_of_lt_of_le (by norm_num) (continuum_floor 3 le_rfl)

theorem planarRate_pos : 0 < planarRate := by unfold planarRate;positivity

theorem planarLog_limit : Tendsto planarLog atTop atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

/-- Dimension three, preserving the full possible first-moment error. -/
theorem detuning_three [NeZero n] (hn : 5 ≤ n) (a : ℝ) :
    |scaledDetuning n 3 (continuum 3 + a/n)| ≤ |a| + 3 * budget 3 := by
  have h := first_moment_error (d:=3) (n:=n) (by decide) (by omega)
  norm_num at h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  rw [scaledDetuning,show (n:ℝ)^3 / (n:ℝ)^2 * (continuum 3 + a/n - latSum1 n 3) =
    a - n * (latSum1 n 3 - continuum 3) by field_simp;ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hp]
  exact add_le_add_right h _

/-- Dimension two, with an arbitrary constant offset (including the
additive constant and the detuning in (111)). -/
theorem detuning_two [NeZero n] (hn : 48 ≤ n) (b : ℝ) :
    |scaledDetuning n 2 (planarRate * planarLog n + b)| ≤ |b| + marginalBudget 2 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  rw [scaledDetuning,div_self (by positivity),one_mul,
    show planarRate * planarLog n + b - latSum1 n 2 =
      b - (latSum1 n 2 - planarLog n/(4*π)) by rw [planarRate,← div_eq_inv_mul];ring]
  exact (abs_sub _ _).trans (add_le_add_right (planar_first_log hn) _)

/-- At the rate (101) the magnitude of the ground energy is Θ(N^(−2/3)),
uniformly for all a in a fixed bounded interval, and the amplitude bound
holds for every real time. -/
theorem three_ground_window (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ a : ℝ,
      |a| ≤ B → GroundWindow n 3 (continuum 3 + a/n) 1 c C := by
  have hp := continuum_three_pos
  obtain ⟨c,C,hc,hC,N,hN⟩ := bounded_ground_window (d:=3) (by decide) (by decide)
    (B + 3 * budget 3) hp
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B / continuum 3)
  refine ⟨c,C,hc,hC,max 5 (max N k),?_⟩
  intro n hn inst a ha
  have hu : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hb := (div_lt_iff₀ hp).mp
    (hk.trans_le (Nat.cast_le.mpr (show k ≤ n by omega)))
  have hd : |a/n| ≤ continuum 3 / 2 := by
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    linarith
  exact hN n (by omega) _ 1 zero_lt_one
    (by constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2])
    ((detuning_three (by omega : 5 ≤ n) a).trans (by linarith))

/-- At the rate (111) the magnitude is Θ(log N/N), again uniformly in
a bounded interval of offsets. Neither result uses the values in (40). -/
theorem two_ground_window (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ b : ℝ,
      |b| ≤ B → GroundWindow n 2 (planarRate * planarLog n + b) (planarLog n) c C := by
  have hp := planarRate_pos
  obtain ⟨c,C,hc,hC,N,hN⟩ := bounded_ground_window (d:=2) (by decide) (by decide)
    (B + marginalBudget 2 1) hp
  obtain ⟨k,hk⟩ := eventually_atTop.mp (planarLog_limit.eventually
    (eventually_gt_atTop (max 0 (2*B / planarRate))))
  refine ⟨c,C,hc,hC,max 48 (max N k),?_⟩
  intro n hn inst b hb
  have hh := hk n (by omega)
  have hu := lt_of_le_of_lt (le_max_left _ _) hh
  have hd := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hh)
  exact hN n (by omega) _ _ hu
    (by constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,abs_nonneg b])
    ((detuning_two (by omega : 48 ≤ n) b).trans (by linarith))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
