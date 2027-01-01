/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Sixth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact centered moment recurrence through degree 7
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

/-- Normalized moment polynomial of order 7 in the inverse size. -/
def μ7 (p h : ℝ) :=
  (21*(2*p*(1-p)*(μ5 p h)+(1-2*p)*h*(μ6 p h))
      -35*h*(μ5 p h)
      +35*(2*p*(1-p)*h*(μ3 p h)+(1-2*p)*h^2*(μ4 p h))
      -21*h^2*(μ3 p h)
      +7*(2*p*(1-p)*h^2*(μ1 p h)+(1-2*p)*h^3*(μ2 p h))
      -1*h^3*(μ1 p h))/7

/-- The exact normalized binomial moment of order 7. -/
theorem exact7 (hn : 0 < n) (p : ℝ) : moment 7 n p = μ7 p (1/n) := by
  have he : 7*moment 7 n p =
      21*(2*p*(1-p)*moment 5 n p+(1-2*p)*(1/(n:ℝ))*moment 6 n p)
      -35*(1/(n:ℝ))*moment 5 n p
      +35*(2*p*(1-p)*(1/(n:ℝ))*moment 3 n p+(1-2*p)*(1/(n:ℝ))^2*moment 4 n p)
      -21*(1/(n:ℝ))^2*moment 3 n p
      +7*(2*p*(1-p)*(1/(n:ℝ))^2*moment 1 n p+(1-2*p)*(1/(n:ℝ))^3*moment 2 n p)
      -1*(1/(n:ℝ))^3*moment 1 n p := by
    apply sub_eq_zero.mp
    rw [← SpikeConstant.stationary n p (term 7 n p)]
    simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [generator_term]
    norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
    field_simp
    ring
  rw [μ7,← exact1 hn,← exact2 hn,← exact3 hn,← exact4 hn,← exact5 hn,← exact6 hn]
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
