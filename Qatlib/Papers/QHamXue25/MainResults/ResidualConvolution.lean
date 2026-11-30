/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Ring

/-!
# The explicit homotopy residual

The quadratic mode coefficients in equations (25) and (26) drive a scalar
recurrence. Summing the residual turns it into a first-order recurrence,
whose convolution kernel has ratio `1 + hH(t)`.

## References

* [XueEtAl2025QHAM]
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.QHamXue25

variable {R : Type} [CommRing R]

/-- The order-`n` quadratic term, after each linear factor is evaluated on
the indicated homotopy coefficient. -/
def quadraticTerm {κ : Type} [Fintype κ] (left right : κ → ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), ∑ k : κ, left k j * right k (n - j)

/-- The running sum of residual orders strictly before the current index. -/
def residualPrefix (γ : R) (q : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => (1 + γ) * residualPrefix γ q n - q n

/-- Equation (25), computed with a running prefix sum. The index `n`
denotes the paper's residual `R_{n+1}`. -/
def homotopyResidual (γ : R) (q : ℕ → R) (n : ℕ) : R :=
  γ * residualPrefix γ q n - q n

private theorem prefix_eq_sum (γ : R) (q : ℕ → R) (n : ℕ) :
    residualPrefix γ q n = ∑ l ∈ Finset.range n, homotopyResidual γ q l := by
  induction n with
  | zero => simp [residualPrefix]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [residualPrefix, homotopyResidual]
      ring

/-- The running-sum implementation solves the exact residual recurrence
in equation (25). -/
theorem homotopyResidual_recurrence (γ : R) (q : ℕ → R) (n : ℕ) :
    homotopyResidual γ q n = γ * (∑ l ∈ Finset.range n, homotopyResidual γ q l) - q n := by
  rw [← prefix_eq_sum]
  rfl

private theorem prefix_eq_convolution (γ : R) (q : ℕ → R) (n : ℕ) :
    residualPrefix γ q n = -(∑ l ∈ Finset.range n, (1 + γ) ^ (n - 1 - l) * q l) := by
  induction n with
  | zero => simp [residualPrefix]
  | succ n ih =>
      rw [residualPrefix, ih, Finset.sum_range_succ]
      have htail : (1 + γ) ^ (n + 1 - 1 - n) * q n = q n := by simp
      have hkernel :
          (∑ l ∈ Finset.range n, (1 + γ) ^ (n + 1 - 1 - l) * q l) =
            (1 + γ) * (∑ l ∈ Finset.range n, (1 + γ) ^ (n - 1 - l) * q l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := Finset.mem_range.mp hl
        have hexp : n + 1 - 1 - l = (n - 1 - l) + 1 := by omega
        rw [hexp, pow_succ']
        exact mul_assoc _ _ _
      rw [hkernel, htail]
      ring

/-- The geometric convolution representation of the residual. -/
theorem homotopyResidual_closed (γ : R) (q : ℕ → R) (n : ℕ) :
    homotopyResidual γ q n =
      -q n - γ * (∑ l ∈ Finset.range n, (1 + γ) ^ (n - 1 - l) * q l) := by
  rw [homotopyResidual, prefix_eq_convolution]
  ring

/-- Equation (26) is the unique sequence solving equation (25) with
the quadratic contributions from the homotopy coefficients. -/
theorem quadraticResidual_iff_closed {κ : Type} [Fintype κ]
    (γ : R) (left right : κ → ℕ → R) (r : ℕ → R) :
    (∀ n, r n = γ * (∑ l ∈ Finset.range n, r l) - quadraticTerm left right n) ↔
      (∀ n, r n = -quadraticTerm left right n -
        γ * (∑ l ∈ Finset.range n, (1 + γ) ^ (n - 1 - l) * quadraticTerm left right l)) := by
  let q := quadraticTerm left right
  have hUnique (h : ∀ n, r n = γ * (∑ l ∈ Finset.range n, r l) - q n) :
      ∀ n, r n = homotopyResidual γ q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        rw [h n, homotopyResidual_recurrence]
        congr 2
        apply Finset.sum_congr rfl
        intro l hl
        exact ih l (Finset.mem_range.mp hl)
  constructor
  · intro h n
    exact (hUnique h n).trans (homotopyResidual_closed γ q n)
  · intro h
    have heq : r = homotopyResidual γ q := by
      funext n
      exact (h n).trans (homotopyResidual_closed γ q n).symm
    rw [heq]
    exact homotopyResidual_recurrence γ q

end Qatlib.Papers.QHamXue25
