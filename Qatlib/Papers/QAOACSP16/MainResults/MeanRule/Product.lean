/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Clip
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Absolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests of a sum of independent centered random variables

Deleting the observation on the marked coordinate exposes the
independence needed for the interval and smoothing estimates. Both
coordinate functions use the same random input.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ)
variable (S : Finset (Fin m))

/-- Sum of the uncentered cross moments at the selected coordinates.
For centered inputs this equals the covariance of the two sums. -/
def pairing := ∑ i ∈ S, (p i).expect fun t => u i t * z i t

/-- Average of a real test applied to the sum of the z-coordinates. -/
def test (f : ℝ → ℝ) :=
  (independentSampleLaw p).expect fun ω => f (subtotal z S ω)

/-- Correlation between the sum of the u-coordinates and a test of
the sum of the z-coordinates. -/
def score (f : ℝ → ℝ) :=
  (independentSampleLaw p).expect fun ω => subtotal u S ω * f (subtotal z S ω)

/-- Contribution of one coordinate to the tested score. -/
def piece (f : ℝ → ℝ) (i : Fin m) :=
  (independentSampleLaw p).expect fun ω => u i (ω i) * f (subtotal z S ω)

/-- Decomposition by marked coordinate. -/
theorem pieces (f : ℝ → ℝ) : score p u z S f = ∑ i ∈ S, piece p u z S f i := by
  rw [score]
  simp only [subtotal,Finset.sum_mul]
  exact Avg.collect _ S (fun i ω => u i (ω i) * f (subtotal z S ω))

/-- Independence from the deleted sum, with no centering condition. -/
theorem fresh (i : Fin m) (g : P → ℝ) (f : ℝ → ℝ) :
    (independentSampleLaw p).expect (fun ω => g (ω i) * f (subtotal z (S.erase i) ω)) =
      (p i).expect g * test p z (S.erase i) f := by
  have h₁ : uses {i} (fun ω : Fin m → P => g (ω i)) :=
    fun _ _ h => congrArg g (h _ (Finset.mem_singleton_self i))
  have h₂ : uses (S.erase i) (fun ω => f (subtotal z (S.erase i) ω)) := by
    intro ω ψ h
    exact congrArg f (Finset.sum_congr rfl fun j hj => congrArg (z j) (h j hj))
  rw [independent p h₁ h₂ (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
    independentSampleLaw_expect_coord _ i g]
  rfl

/-- A difference against a fresh observation has the original score. -/
theorem difference (i : Fin m) (hu : (p i).expect (u i) = 0) (f : ℝ → ℝ) :
    piece p u z S f i = (independentSampleLaw p).expect (fun ω =>
      u i (ω i) * (f (subtotal z S ω) - f (subtotal z (S.erase i) ω))) := by
  simp only [mul_sub]
  rw [Avg.sub,fresh p z S i (u i) f,hu,zero_mul,sub_zero]
  rfl

omit [Fintype P] [DecidableEq P] in
/-- Recovering the sum adds the marked summand exactly once. -/
theorem rebuild {i : Fin m} (hi : i ∈ S) (ω : Fin m → P) :
    subtotal z S ω = z i (ω i) + subtotal z (S.erase i) ω :=
  (Finset.add_sum_erase _ (fun j => z j (ω j)) hi).symm

/-- Self-pairing equals the actual second moment. -/
theorem self_pair (hz : ∀ i, (p i).expect (z i) = 0) :
    pairing p z z S = (independentSampleLaw p).expect fun ω => subtotal z S ω ^ 2 := by
  rw [second p z hz]
  simp only [pairing,sq]

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
