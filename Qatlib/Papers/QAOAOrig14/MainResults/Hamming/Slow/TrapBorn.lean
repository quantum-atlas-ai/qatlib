/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRun
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLimitMean
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trapping in probability for the actual full computational-basis distribution
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- Mean-square relative displacement under the true computational
basis measurement of the full algorithm. -/
def measured (n : ℕ) (T : ℝ) :=
  ∑ z : Fin n → Bool, deviation n (hammingWeight z)*mass n T 1 z

/-- Total probability of a relative deficit of at least ε in
the measured Hamming weight. -/
def outsideRight (n : ℕ) (T ε : ℝ) :=
  ∑ z : Fin n → Bool with (hammingWeight z:ℝ)/n ≤ 1-ε, mass n T 1 z

/-- Grouping the full amplitudes by weight gives the same terminal
moment as the reduced dynamics. All layer multiplicities cancel. -/
theorem measured_eq (n : ℕ) (T : ℝ) : measured n T = displacement n T := by
  let v := evolved n T 1
  let f (i : Fin (n+1)) :=
    deviation n i.val*‖((√(Nat.choose n i.val:ℝ):ℝ):ℂ)⁻¹*v i‖^2
  have he (z : Fin n → Bool) :
      deviation n (hammingWeight z)*mass n T 1 z = f (WeightSector.index z) := by
    rw [mass,run_eq,WeightSector.embed_apply]
    rfl
  simp only [measured,he,WeightSector.grouped,displacement]
  refine sum_congr rfl fun i _ => ?_
  have hp := Nat.choose_pos (show i.val ≤ n by omega)
  unfold f
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (by positivity),mul_left_comm,← mul_assoc (Nat.choose n i.val:ℝ),
    mul_inv_cancel₀ (by positivity),one_mul]

/-- Finite Markov bound on a tail of the final physical law. -/
theorem measured_tail (n : ℕ) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    outsideRight n T ε ≤ measured n T/ε^2 := by
  rw [le_div_iff₀ (by positivity),outsideRight,sum_mul]
  have h (z : Fin n → Bool) (hz : (hammingWeight z:ℝ)/n ≤ 1-ε) :
      mass n T 1 z*ε^2 ≤ deviation n (hammingWeight z)*mass n T 1 z := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he.le (show ε ≤ 1-(hammingWeight z:ℝ)/n by linarith) 2)
      (sq_nonneg _)
  refine (sum_le_sum fun z hz => h z (mem_filter.mp hz).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Mean-square convergence for the full computational-basis law. -/
theorem SlowDuration.measured_limit (hT : SlowDuration T) :
    Tendsto (fun n => measured n (T n)) atTop (𝓝 0) := by
  simp only [measured_eq]
  exact hT.concentrated

/-- For every fixed positive ε, the probability of measuring
weight at most (1−ε)n tends to zero on every growing subexponential
run. This expresses concentration of the density, with no atomic
claim about w = n. -/
theorem trapping (hT : Tendsto T atTop atTop)
    (hr : Tendsto (fun n => log (T n)/n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => outsideRight n (T n) ε) atTop (𝓝 0) := by
  have h := (SlowDuration.measured_limit (T := T) ⟨hT,hr⟩).div_const (ε^2)
  rw [zero_div] at h
  exact squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => measured_tail _ _ he) h

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
