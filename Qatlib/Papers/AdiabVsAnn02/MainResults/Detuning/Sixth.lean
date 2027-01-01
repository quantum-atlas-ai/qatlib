/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Fourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact centered moment recurrence through degree 6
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

/-- Normalized moment polynomial of order 5 in the inverse size. -/
def μ5 (p h : ℝ) :=
  (10*(2*p*(1-p)*(μ3 p h)+(1-2*p)*h*(μ4 p h))
      -10*h*(μ3 p h)
      +5*(2*p*(1-p)*h*(μ1 p h)+(1-2*p)*h^2*(μ2 p h))
      -1*h^2*(μ1 p h))/5

/-- The exact normalized binomial moment of order 5. -/
theorem exact5 (hn : 0 < n) (p : ℝ) : moment 5 n p = μ5 p (1/n) := by
  have he : 5*moment 5 n p =
      10*(2*p*(1-p)*moment 3 n p+(1-2*p)*(1/(n:ℝ))*moment 4 n p)
      -10*(1/(n:ℝ))*moment 3 n p
      +5*(2*p*(1-p)*(1/(n:ℝ))*moment 1 n p+(1-2*p)*(1/(n:ℝ))^2*moment 2 n p)
      -1*(1/(n:ℝ))^2*moment 1 n p := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 5 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ5,← exact1 hn,← exact2 hn,← exact3 hn,← exact4 hn]
  linarith only [he]

/-- Normalized moment polynomial of order 6 in the inverse size. -/
def μ6 (p h : ℝ) :=
  (15*(2*p*(1-p)*(μ4 p h)+(1-2*p)*(μ5 p h))
      -20*h*(μ4 p h)
      +15*(2*p*(1-p)*h*(μ2 p h)+(1-2*p)*h*(μ3 p h))
      -6*h^2*(μ2 p h)
      +1*(2*p*(1-p)*h^2*(μ0 p h)+(1-2*p)*h^2*(μ1 p h)))/6

/-- The exact normalized binomial moment of order 6. -/
theorem exact6 (hn : 0 < n) (p : ℝ) : moment 6 n p = μ6 p (1/n) := by
  have he : 6*moment 6 n p =
      15*(2*p*(1-p)*moment 4 n p+(1-2*p)*moment 5 n p)
      -20*(1/(n:ℝ))*moment 4 n p
      +15*(2*p*(1-p)*(1/(n:ℝ))*moment 2 n p+(1-2*p)*(1/(n:ℝ))*moment 3 n p)
      -6*(1/(n:ℝ))^2*moment 2 n p
      +1*(2*p*(1-p)*(1/(n:ℝ))^2*moment 0 n p+(1-2*p)*(1/(n:ℝ))^2*moment 1 n p) := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 6 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ6,← exact0 hn,← exact1 hn,← exact2 hn,← exact3 hn,← exact4 hn,← exact5 hn]
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
