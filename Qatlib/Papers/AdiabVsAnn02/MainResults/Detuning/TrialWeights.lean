/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Seventh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomially tilted trial weights and their moments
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

/-- The extra quadratic weight of the left-well trial. -/
def tilt (n : ℕ) (p : ℝ) (i : ℕ) := 1+term 2 n p i

/-- Moment in the unnormalized squared trial distribution. -/
def tilted (k n : ℕ) (p : ℝ) :=
  average n p (fun i => tilt n p i^2*term k n p i)

/-- A step by two in the degree is exactly multiplication by the normalized
squared fluctuation. -/
theorem term_step (k n : ℕ) (p : ℝ) (i : ℕ) :
    term (k+2) n p i = term k n p i*term 2 n p i := by
  unfold term
  rw [show (k+2+1)/2=(k+1)/2+1 by omega,pow_succ,pow_add]
  norm_num only [Nat.reduceAdd,Nat.reduceDiv,pow_one]
  ring

/-- The squared tilt gives a linear combination of just three moments. -/
theorem tilted_eq (k n : ℕ) (p : ℝ) :
    tilted k n p = moment k n p+2*moment (k+2) n p+moment (k+4) n p := by
  simp only [tilted,moment,average,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show k+4=k+2+2 by omega,term_step (k+2),term_step k,tilt]
  ring

/-- Trial norm polynomial. -/
def W0 (p h : ℝ) := μ0 p h+2*μ2 p h+μ4 p h

/-- First tilted moment polynomial. -/
def W1 (p h : ℝ) := μ1 p h+2*μ3 p h+μ5 p h

/-- Second tilted moment polynomial. -/
def W2 (p h : ℝ) := μ2 p h+2*μ4 p h+μ6 p h

/-- Third tilted moment polynomial. -/
def W3 (p h : ℝ) := μ3 p h+2*μ5 p h+μ7 p h

/-- Exact norm of the unnormalized trial. -/
theorem weight0 (hn : 0 < n) (p : ℝ) :
    average n p (fun i => tilt n p i^2) = W0 p (1/n) := by
  have he := tilted_eq 0 n p
  norm_num only [Nat.reduceAdd,exact0 hn,exact2 hn,exact4 hn] at he
  simpa only [W0,tilted,term,pow_zero,mul_one,one_mul,
    Nat.reduceAdd,Nat.reduceDiv] using he

/-- Exact first normalized moment after tilting. -/
theorem weight1 (hn : 0 < n) (p : ℝ) : tilted 1 n p = W1 p (1/n) := by
  rw [tilted_eq,W1,← exact1 hn,← exact3 hn,← exact5 hn]

/-- Exact second normalized moment after tilting. -/
theorem weight2 (hn : 0 < n) (p : ℝ) : tilted 2 n p = W2 p (1/n) := by
  rw [tilted_eq,W2,← exact2 hn,← exact4 hn,← exact6 hn]

/-- Exact third normalized moment after tilting. -/
theorem weight3 (hn : 0 < n) (p : ℝ) : tilted 3 n p = W3 p (1/n) := by
  rw [tilted_eq,W3,← exact3 hn,← exact5 hn,← exact7 hn]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
