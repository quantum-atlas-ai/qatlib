/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.TrialWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact kinetic part of the tilted-binomial test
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

open QuantumSpike (average generator)

/-- Dirichlet energy of the tilted function as a polynomial in inverse size. -/
def kinetic (p h : ℝ) :=
  2*(μ2 p h+μ4 p h)-2*p*(1-p)*(μ0 p h+μ2 p h)-(1-2*p)*(μ1 p h+μ3 p h)

/-- The generator on the quadratic trial function has an exact expression in
the first three normalized monomials, including at zero. -/
theorem generator_tilt (hn : 0 < n) (p : ℝ) (i : ℕ) :
    generator n p (tilt n p) i = 2*term 2 n p i-2*p*(1-p)-(1-2*p)*term 1 n p i := by
  have he : generator n p (tilt n p) i = generator n p (term 2 n p) i := by
    unfold generator tilt
    ring
  rw [he,generator_term]
  norm_num only [term,Nat.reduceAdd,Nat.reduceDiv]
  field_simp
  ring

/-- Exact weighted generator expectation, before taking any asymptotic limit. -/
theorem kinetic_exact (hn : 0 < n) (p : ℝ) :
    average n p (fun i => tilt n p i*generator n p (tilt n p) i) = kinetic p (1/n) := by
  rw [kinetic,← exact0 hn,← exact1 hn,← exact2 hn,← exact3 hn,← exact4 hn]
  simp only [moment,average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [generator_tilt hn,show term 0 n p i = 1 by norm_num [term],
    show term 4 n p i = term 2 n p i*term 2 n p i from term_step 2 n p i,
    show term 3 n p i = term 1 n p i*term 2 n p i from term_step 1 n p i,tilt]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
