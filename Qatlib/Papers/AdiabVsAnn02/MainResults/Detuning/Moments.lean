/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Wells
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Central binomial moments in the natural finite-size normalization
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

/-- Centered weight, without rescaling. -/
def centered (n : ℕ) (p : ℝ) (i : ℕ) := (i:ℝ)-n*p

/-- Terms of even order are powers of the rescaled square of the fluctuation.
Odd orders carry one more reciprocal-size factor. -/
def term (k n : ℕ) (p : ℝ) (i : ℕ) := (1/(n:ℝ))^((k+1)/2)*centered n p i^k

/-- Moment of the centered monomial with respect to the exact binomial law. -/
def moment (k n : ℕ) (p : ℝ) := average n p (term k n p)

/-- The mass has moment one. -/
theorem moment_zero (n : ℕ) (p : ℝ) : moment 0 n p = 1 := by
  simp [moment,average,term,total]

/-- Apply the binomial generator to a centered monomial. The backward term
has coefficient zero at layer zero. -/
theorem generator_term (k n : ℕ) (p : ℝ) (i : ℕ) :
    generator n p (term k n p) i =
      (1/(n:ℝ))^((k+1)/2)*(
        (n*(p*(1-p))-p*centered n p i)*(centered n p i^k-(centered n p i+1)^k)+
        (n*(p*(1-p))+(1-p)*centered n p i)*(centered n p i^k-(centered n p i-1)^k)) := by
  have h₁ : centered n p (i+1) = centered n p i+1 := by
    rw [centered,centered,Nat.cast_add,Nat.cast_one]
    ring
  have h₂ : n*(p*(1-p))-p*centered n p i = ((n:ℝ)-i)*p := by unfold centered; ring
  have h₃ : n*(p*(1-p))+(1-p)*centered n p i = i*(1-p) := by unfold centered; ring
  rw [h₂,h₃,generator]
  unfold term
  rw [h₁]
  by_cases hi : i = 0
  · rw [hi,Nat.cast_zero]
    ring
  rw [show centered n p (i-1) = centered n p i-1 by
    rw [centered,centered,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    ring]
  ring

/-- The first centered moment vanishes identically. -/
theorem moment_one (n : ℕ) (p : ℝ) : moment 1 n p = 0 := by
  unfold moment
  have h := SpikeConstant.stationary n p (term 1 n p)
  rw [show generator n p (term 1 n p) = term 1 n p by
    funext i
    rw [generator_term]
    unfold term
    ring] at h
  exact h

/-- The reciprocal-size parameter tends to zero. -/
theorem inv_size : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := mesh le_rfl 1

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
