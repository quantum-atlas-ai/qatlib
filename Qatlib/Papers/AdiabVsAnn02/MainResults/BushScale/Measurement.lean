/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Intermediate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measuring the distinguished bit at the scale of its rotation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Born weight on the satisfying string in the ideal terminal pair. -/
theorem ideal_success (n : ℕ) (r : ℝ) :
    ‖finalState n r (solution n)‖^2 = 1/(1+r^2) := by
  rw [solution,final_amplitude]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,rootNorm,
    sq_sqrt (by positivity : 0 < 1+r^2).le]

/-- The normalized root coordinates give the usual two-level
polarization formula. -/
theorem turn_probability (b : ℝ) :
    1/(1+turnRatio 1 b^2) = (1+1/√(1+b^2))/2 := by
  have he := (turn_equations zero_lt_one b).2
  rw [pairGap,one_pow] at he
  have hp : 0 < √(1+b^2) := by positivity
  field_simp
  linarith only [he]

/-- Norm convergence up to arbitrary phases implies convergence of the
physical success probabilities for the complete satisfying string. -/
theorem read_pair (hr : ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
    ‖elapsed n 1 (A n) (S n*A n)-a n • finalState n r‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖elapsed n 1 (A n) (S n*A n) (solution n)‖^2)
      atTop (𝓝 (1/(1+r^2))) := by
  obtain ⟨a,ha,he⟩ := hr
  have ht : Tendsto (fun n => ‖elapsed n 1 (A n) (S n*A n) (solution n)‖)
      atTop (𝓝 (√(1/(1+r^2)))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
    refine Eventually.of_forall fun n => ?_
    have hh := PiLp.norm_apply_le
      (elapsed n 1 (A n) (S n*A n)-a n • finalState n r) (solution n)
    have hu : ‖(a n • finalState n r) (solution n)‖ = √(1/(1+r^2)) := by
      rw [PiLp.smul_apply,norm_smul,ha,one_mul,← ideal_success n,sqrt_sq (norm_nonneg _)]
    rw [Real.dist_eq,← hu]
    exact (abs_norm_sub_norm_le _ _).trans hh
  have hh := ht.pow 2
  rw [sq_sqrt (by positivity : 0 ≤ 1/(1+r^2))] at hh
  exact hh

/-- Any supercubic schedule has the stated one-parameter success
profile on the inverse-size time scale. -/
theorem measured_turn (hA : Tendsto (fun n => A n/N n^3) atTop atTop)
    (hs : ∀ᶠ n in atTop, S n ≤ 1)
    (ht : Tendsto (fun n => driverScale n (S n)) atTop (𝓝 b)) :
    Tendsto (fun n => ‖elapsed n 1 (A n) (S n*A n) (solution n)‖^2)
      atTop (𝓝 ((1+1/√(1+b^2))/2)) := by
  rw [← turn_probability]
  exact read_pair (during_turn hA hs ht)

/-- At the explicit intermediate point the solution already has
limiting probability one half. -/
theorem measured_midway (hA : Tendsto (fun n => A n/N n^3) atTop atTop) :
    Tendsto (fun n => ‖elapsed n 1 (A n) (midway n*A n) (solution n)‖^2)
      atTop (𝓝 (1/2)) := by
  have he := read_pair (S := midway) (uniform_root hA)
  norm_num at he
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
