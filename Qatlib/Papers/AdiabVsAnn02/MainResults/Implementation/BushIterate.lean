/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform first-order consistency of every fixed position power

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- Envelopes for differences of powers after scaling by the smaller length. -/
def rateBound (A : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | k+1 => nextBound (rateBound A k)+linkBound (powerBound A k)

/-- One step of the telescoping comparison, holding the smaller power
fixed in the difference of the two operators. -/
theorem step_difference (n m k : ℕ) (f : ℕ → ℝ) :
    N n • (power m (k+1) f-power n (k+1) f) =
      positionOp m (N n • (power m k f-power n k f))+
        N n • (positionOp m (power n k f)-positionOp n (power n k f)) := by
  funext i
  simp only [power,positionOp,op,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- With rapid decay every fixed power has reciprocal-size accuracy.
The bounds hold pointwise even across the shorter cutoff. -/
theorem Major.power_rate (h : Major A f) (hn : n ≤ m) (k : ℕ) :
    Major (rateBound A k) (N n • (Correction.power m k f-Correction.power n k f)) := by
  induction k with
  | zero =>
    intro k i
    simp [Correction.power,rateBound]
  | succ k ih =>
    rw [step_difference,rateBound]
    exact (ih.next m).add ((h.power n k).rate hn)

/-- Error envelope for the complete Hamiltonian. -/
def actBound (A : ℕ → ℝ) :=
  (2:ℝ) • rateBound A 4+(2:ℝ) • rateBound A 2+(3:ℝ) • rateBound A 1

/-- Expansion of the error: the harmonic diagonal cancels at all sizes. -/
theorem act_difference (n m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    N n • (act m a f-act n a f) =
      fourthPower • (N n • (power m 4 f-power n 4 f))+
      (a-trap) • (N n • (power m 2 f-power n 2 f))+
      drift • (N n • (power m 1 f-power n 1 f)) := by
  funext i
  simp only [act,remainder,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The Hamiltonian comparison is uniform over the entire detuning band. -/
theorem Major.act_rate (h : Major A f) (hn : n ≤ m) (ha : Band a) :
    Major (actBound A) (N n • (act m a f-act n a f)) := by
  obtain ⟨h₄,h₂,h₁⟩ := coefficients ha
  rw [act_difference]
  exact (((h.power_rate hn 4).smul h₄).add
    ((h.power_rate hn 2).smul h₂)).add ((h.power_rate hn 1).smul h₁)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
