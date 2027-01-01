/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact centered moment recurrence through degree 4
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

open QuantumSpike (average)

/-- Moment polynomial of order zero. -/
def μ0 (_p _h : ℝ) : ℝ := 1

/-- Moment polynomial of order one. -/
def μ1 (_p _h : ℝ) : ℝ := 0

/-- Initialize the recursion with total mass one. -/
theorem exact0 (_hn : 0 < n) (p : ℝ) : moment 0 n p = μ0 p (1/n) := moment_zero n p

/-- Initialize the recursion with mean zero. -/
theorem exact1 (_hn : 0 < n) (p : ℝ) : moment 1 n p = μ1 p (1/n) := moment_one n p

/-- Normalized moment polynomial of order 2 in the inverse size. -/
def μ2 (p h : ℝ) :=
  (1*(2*p*(1-p)*(μ0 p h)+(1-2*p)*(μ1 p h)))/2

/-- The exact normalized binomial moment of order 2. -/
theorem exact2 (hn : 0 < n) (p : ℝ) : moment 2 n p = μ2 p (1/n) := by
  have he : 2*moment 2 n p =
      1*(2*p*(1-p)*moment 0 n p+(1-2*p)*moment 1 n p) := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 2 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ2,← exact0 hn,← exact1 hn]
  linarith only [he]

/-- Normalized moment polynomial of order 3 in the inverse size. -/
def μ3 (p h : ℝ) :=
  (3*(2*p*(1-p)*(μ1 p h)+(1-2*p)*h*(μ2 p h))
      -1*h*(μ1 p h))/3

/-- The exact normalized binomial moment of order 3. -/
theorem exact3 (hn : 0 < n) (p : ℝ) : moment 3 n p = μ3 p (1/n) := by
  have he : 3*moment 3 n p =
      3*(2*p*(1-p)*moment 1 n p+(1-2*p)*(1/(n:ℝ))*moment 2 n p)
      -1*(1/(n:ℝ))*moment 1 n p := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 3 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ3,← exact1 hn,← exact2 hn]
  linarith only [he]

/-- Normalized moment polynomial of order 4 in the inverse size. -/
def μ4 (p h : ℝ) :=
  (6*(2*p*(1-p)*(μ2 p h)+(1-2*p)*(μ3 p h))
      -4*h*(μ2 p h)
      +1*(2*p*(1-p)*h*(μ0 p h)+(1-2*p)*h*(μ1 p h)))/4

/-- The exact normalized binomial moment of order 4. -/
theorem exact4 (hn : 0 < n) (p : ℝ) : moment 4 n p = μ4 p (1/n) := by
  have he : 4*moment 4 n p =
      6*(2*p*(1-p)*moment 2 n p+(1-2*p)*moment 3 n p)
      -4*(1/(n:ℝ))*moment 2 n p
      +1*(2*p*(1-p)*(1/(n:ℝ))*moment 0 n p+(1-2*p)*(1/(n:ℝ))*moment 1 n p) := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 4 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ4,← exact0 hn,← exact1 hn,← exact2 hn,← exact3 hn]
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
