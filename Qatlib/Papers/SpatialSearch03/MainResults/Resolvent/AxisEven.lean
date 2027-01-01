/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AxisMean
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The central binomial law of one coordinate

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

variable {i : Fin d} {f : Torus d → ℝ}

/-- Every even cosine-pair moment factors as the appropriate central
binomial coefficient times the mean of the remaining coordinates. -/
theorem axisMean_even (hf : Continuous f) (h : ∀ z t, f (turn i t * z) = f z) (n : ℕ) :
    axisMean i f (2*n) = (n.centralBinom:ℝ) * ∫ z, f z ∂angular d := by
  induction n with
  | zero => simp [axisMean,Nat.centralBinom]
  | succ n ih =>
    have ha := axisMean_step hf h (2*n)
    rw [ih] at ha
    have hc : ((n:ℝ)+1) * (n+1).centralBinom =
        2 * (2*(n:ℝ)+1) * n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.mul_succ]
    push_cast at ha
    apply mul_left_cancel₀ (by positivity : (2:ℝ)*n+2 ≠ 0)
    linarith [congrArg (fun x : ℝ => x * ∫ z, f z ∂angular d) hc]

/-- Every odd conditional moment of a cosine pair vanishes. -/
theorem axisMean_odd (hf : Continuous f) (h : ∀ z t, f (turn i t * z) = f z) (n : ℕ) :
    axisMean i f (2*n+1) = 0 := by
  induction n with
  | zero => exact axisMean_one hf h
  | succ n ih =>
    have ha := axisMean_step hf h (2*n+1)
    rw [ih,mul_zero] at ha
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
    exact (mul_eq_zero.mp ha).resolve_left (by positivity)

/-- Sum of the cosine pairs on a subset of the axes. -/
def axisSum (S : Finset (Fin d)) (z : Torus d) := ∑ i ∈ S, cosinePair i z

/-- Each partial sum is continuous. -/
theorem axisSum_continuous (S : Finset (Fin d)) : Continuous (axisSum S) :=
  continuous_finsetSum S (fun i _ => cosinePair_continuous i)

/-- Rotation outside the selected axes fixes their partial sum. -/
theorem axisSum_fixed {S : Finset (Fin d)} (hi : i ∉ S) (z : Torus d) (t : ℝ) :
    axisSum S (turn i t * z) = axisSum S z := by
  refine sum_congr rfl fun j hj => ?_
  exact cosinePair_fixed (j:=j) (i:=i) (fun e => hi (e ▸ hj)) z t

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
