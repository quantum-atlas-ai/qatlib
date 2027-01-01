/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.StarInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both communication trajectories on the actual graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V}

/-- Time bound for the exact ideal transfer clock. -/
theorem transfer_time_le (n : ℕ) : transferTime n ≤ 4*Real.sqrt n := by
  have hu : Real.sqrt ((n:ℝ)/2) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_le_mul Real.pi_le_four hu (Real.sqrt_nonneg _) (by norm_num)

/-- Time bound for the Bell preparation clock. -/
theorem bell_time_le (n : ℕ) : searchTime n ≤ 4*Real.sqrt n :=
  mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (Real.sqrt_nonneg _)

/-- Angle of the Bell transfer curve. -/
theorem bell_angle (n : ℕ) (t : ℝ) :
    Real.sqrt 2*bellRate n*t/2 = t/Real.sqrt n := by
  rw [bellRate,← mul_assoc,← sq,Real.sq_sqrt (by norm_num),ρ]
  ring

/-- On the actual graph the sender–receiver probability follows the
fourth power law within the stated uniform error. -/
theorem Adequate.transmit_curve (h : Adequate G d b) (hn : i ≠ j) (he : ¬ G.Adj i j)
    (ht : 0 ≤ t) :
    |transmit G i j d t - Real.sin (t/Real.sqrt (2*(Fintype.card V:ℝ)))^4| ≤
      10*(10*b)+30*t*(10*b)^2 := by
  rw [transmit,transferMatrix,← chain_angle]
  exact (h.transfer hn he).curve ht

/-- On the actual graph the Bell-state fidelity has the same profile
with its shorter clock. -/
theorem Adequate.bell_curve (h : Adequate G d b) (hf : Triple G l i j) (ht : 0 ≤ t) :
    |bellHit G l i j d t - Real.sin (t/Real.sqrt (Fintype.card V))^4| ≤
      10*(10*b)+30*t*(10*b)^2 := by
  rw [bellHit,bellMatrix,← bell_angle]
  exact (h.entangle hf).curve ht

/-- Probability estimates at both printed times, with the same event
providing all of the bounds. -/
theorem Adequate.peaks (h : Adequate G d b) :
    (∀ i j, i ≠ j → ¬ G.Adj i j →
      |transmit G i j d (transferTime (Fintype.card V)) - 1| ≤
        10*(10*b)+30*transferTime (Fintype.card V)*(10*b)^2) ∧
    ∀ l i j, Triple G l i j →
      |bellHit G l i j d (searchTime (Fintype.card V)) - 1| ≤
        10*(10*b)+30*searchTime (Fintype.card V)*(10*b)^2 := by
  constructor
  · intro i j hi he
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hu := h.transmit_curve hi he
      (show 0 ≤ transferTime (Fintype.card V) by unfold transferTime; positivity)
    rwa [← chain_angle,transfer_clock hn,Real.sin_pi_div_two,one_pow] at hu
  intro l i j ht
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨l⟩
  have hu := h.bell_curve ht
    (show 0 ≤ searchTime (Fintype.card V) by unfold searchTime; positivity)
  rwa [← bell_angle,bell_clock hn,Real.sin_pi_div_two,one_pow] at hu

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
