/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FinitePinsker

@[expose] public section

/-!
# Finite Assouad bounds on the Boolean cube

This module defines Boolean parameter cubes, coordinate flips, and coordinate error risks for
decoders of finite sample records. `coordinate_pair_lower` bounds the sum of neighboring risks
using a KL divergence bound, and `average_hamming_lower` sums the estimate over the cube. The
statistical distance and testing background is described in [Watrous2018].

## Main statements

* `coordinate_pair_lower`: For strictly positive masses and neighboring KL divergence at most
  `kappa`, the sum of paired coordinate risks is at least `1 - sqrt (n * kappa / 2)`.
* `average_hamming_lower`: For strictly positive cube indexed laws with neighboring KL
  divergence at most `kappa`, the average sum of coordinate risks is at least `m / 2 * (1 - sqrt
  (n * kappa / 2))`.

## References

* [Watrous, 2018][Watrous2018]
-/

set_option autoImplicit false
namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad
open FiniteInformationDivergence
open scoped BigOperators Classical
noncomputable section

/-- The Boolean parameter cube with `m` coordinates. -/
abbrev Cube (m : ℕ) := Fin m → Bool

/-- The Boolean cube point obtained by negating coordinate `i` and leaving the other coordinates
unchanged. -/
def flipAt {m : ℕ} (i : Fin m) (theta : Cube m) : Cube m :=
  Function.update theta i (!theta i)

/-- Flipping coordinate `i` negates the value at that coordinate. -/
@[simp] theorem flipAt_self {m : ℕ} (i : Fin m) (theta : Cube m) :
    flipAt i theta i = !theta i := by simp [flipAt]

/-- Flipping the same coordinate twice returns the original Boolean cube point. -/
@[simp] theorem flipAt_twice {m : ℕ} (i : Fin m) (theta : Cube m) :
    flipAt i (flipAt i theta) = theta := by
  funext j
  by_cases h : j=i
  · subst j; simp [flipAt]
  · simp [flipAt, h]

/-- The self inverse equivalence on the Boolean cube that flips coordinate `i`. -/
def flipEquiv {m : ℕ} (i : Fin m) : Cube m ≃ Cube m where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := flipAt_twice i
  right_inv := flipAt_twice i

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The probability that a decoder of `n` independent samples misidentifies coordinate `i` of
parameter `theta`. -/
def coordinateRisk {m n : ℕ} (P : Cube m → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (decode : (Fin n → X) → Cube m) (theta : Cube m) (i : Fin m) : ℝ :=
  (P theta).probEvent (fun w => decode w i ≠ theta i)

/-- The sum of coordinate risks at neighboring cube points equals the binary testing error sum
between their sample record distributions. -/
theorem paired_error {m n : ℕ} (P : Cube m → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (decode : (Fin n → X) → Cube m) (theta : Cube m) (i : Fin m) :
    coordinateRisk P decode theta i + coordinateRisk P decode (flipAt i theta) i =
      errorSum (records (P theta) n) (records (P (flipAt i theta)) n)
        (fun w => decide (decode w i ≠ theta i)) := by
  unfold coordinateRisk Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent errorSum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases ht : theta i <;> cases hd : decode w i <;>
    simp [flipAt_self, ht, hd, records,
        Qatlib.Concepts.MonteCarloMean.FinDistBounds.independentSampleLaw, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf]

/-- For strictly positive masses and neighboring KL divergence at most `kappa`, the sum of
paired coordinate risks is at least `1 - sqrt (n * kappa / 2)`. -/
theorem coordinate_pair_lower {m n : ℕ} (P : Cube m → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (hpos : ∀ theta x, 0 < (P theta).prob x) (kappa : ℝ)
    (hkl : ∀ theta (i : Fin m), kl (P theta) (P (flipAt i theta)) ≤ kappa)
    (decode : (Fin n → X) → Cube m) (theta : Cube m) (i : Fin m) :
    1-Real.sqrt ((n : ℝ)*kappa/2) ≤
      coordinateRisk P decode theta i + coordinateRisk P decode (flipAt i theta) i := by
  rw [paired_error]
  have h := FinitePinsker.records_testing (P theta) (P (flipAt i theta))
    (hpos theta) (hpos _) n (fun w => decide (decode w i ≠ theta i))
  have hs : Real.sqrt ((n : ℝ)*kl (P theta) (P (flipAt i theta))/2) ≤
      Real.sqrt ((n : ℝ)*kappa/2) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hkl theta i) (Nat.cast_nonneg _)) (by norm_num)
  linarith

/-- For strictly positive cube indexed laws with neighboring KL divergence at most `kappa`, the
average sum of coordinate risks is at least `m / 2 * (1 - sqrt (n * kappa / 2))`. -/
theorem average_hamming_lower {m n : ℕ} (P : Cube m → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (hpos : ∀ theta x, 0 < (P theta).prob x) (kappa : ℝ)
    (hkl : ∀ theta (i : Fin m), kl (P theta) (P (flipAt i theta)) ≤ kappa)
    (decode : (Fin n → X) → Cube m) :
    (m : ℝ)/2*(1-Real.sqrt ((n : ℝ)*kappa/2)) ≤
      (∑ theta : Cube m, ∑ i, coordinateRisk P decode theta i) /
        (Fintype.card (Cube m) : ℝ) := by
  have hi (i : Fin m) :
      (Fintype.card (Cube m) : ℝ)*(1-Real.sqrt ((n : ℝ)*kappa/2)) ≤
        2*∑ theta : Cube m, coordinateRisk P decode theta i := by
    have hs := Finset.sum_le_sum (fun theta (_ : theta ∈ (Finset.univ : Finset (Cube m))) =>
      coordinate_pair_lower P hpos kappa hkl decode theta i)
    have he : (∑ theta : Cube m, coordinateRisk P decode (flipAt i theta) i) =
        ∑ theta : Cube m, coordinateRisk P decode theta i :=
      (flipEquiv i).sum_comp (fun theta => coordinateRisk P decode theta i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_add_distrib, he] at hs
    linarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hi i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  rw [Finset.sum_comm] at hs
  have hc : 0 < (Fintype.card (Cube m) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube m))
  apply (le_div_iff₀ hc).mpr
  nlinarith

end
end Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad
