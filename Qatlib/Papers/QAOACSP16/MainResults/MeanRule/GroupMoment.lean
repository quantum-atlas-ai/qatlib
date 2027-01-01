/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Size of the cross moment after averaging the held variables

Every active incidence contributes at least 4⁻ᵏ after averaging over
the frozen bits. Random partitioning supplies another factor 2⁻ᵏ.
There is no disjointness assumption on the scopes in these steps.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (r b : V → Bool) {k : ℕ}

/-- Mean marked gain at j after integrating both assignment masks. -/
def gain := uniformCube.expect fun r => uniformCube.expect fun x => response F j r x b

/-- The integrated proxy, computed without using the algorithm's output. -/
def mass := uniformCube.expect fun r => uniformCube.expect fun x => proxy F j r x

/-- Half of the guaranteed average cross moment per incident clause. -/
def fraction (k : ℕ) := 1/(2*(8:ℝ)^k)

/-- The cross-moment scale belongs to (0,1]. -/
theorem range (k : ℕ) : 0 < fraction k ∧ fraction k ≤ 1 := by
  unfold fraction
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := k)]

variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
include hb hw h₂ htop

/-- Per-incidence floor, with the law and the frozen bits in their
actual product order. -/
theorem incidence_floor (i : Fin F.m) (hj : j ∈ F.scope i) :
    1/(4:ℝ)^k ≤ uniformCube.expect (fun x =>
      F.law.expect fun t => gradient F j x i t * centered F j x i t) := by
  rw [Avg.swap uniformCube F.law
    (fun x t => gradient F j x i t * centered F j x i t)]
  refine (Avg.constant F.law _).ge.trans (Avg.mono F.law fun t => ?_)
  exact variance_floor (F.pred i t) j (hb i t)
    (by rw [F.pred_scope];exact hw i) (by rw [F.pred_scope];exact hj)
    (by rw [F.pred_scope];exact h₂ i) (by rw [F.pred_scope];exact htop i t)

/-- Sum of the per-label floors on a fixed mask. -/
theorem mask_floor :
    (1/(4:ℝ)^k) * (active F.scope r j).card ≤ uniformCube.expect (proxy F j r) := by
  unfold proxy Smooth.pairing
  rw [Avg.collect uniformCube (active F.scope r j)
    (fun i x => F.law.expect fun t => gradient F j x i t * centered F j x i t)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi =>
    incidence_floor F j hb hw h₂ htop i (site F.scope hi))
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Integrated cross moment at the chosen site. -/
theorem mass_floor : 2*fraction k*(atVertex F.scope j).card ≤ mass F j := by
  have h := Avg.mono uniformCube (fun r => mask_floor F j r hb hw h₂ htop)
  rw [Avg.mul] at h
  have he := mul_le_mul_of_nonneg_left (average_count F.scope hw j)
    (by positivity : 0 ≤ (1:ℝ)/4^k)
  refine le_trans (le_of_eq ?_) (he.trans h)
  rw [fraction,show (8:ℝ) = 4*2 by norm_num,mul_pow]
  ring

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
