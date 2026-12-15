/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Inference.SubsetKikuchi.SubsetMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian ensemble and smooth spectral trade-off

[KothariXu2025Smooth], Theorems 1.8 and 1.11, and Claim 4.4.
The sharp high-probability norm bound is a premise of the detection reduction.
-/

@[expose] public section

namespace Qatlib.Papers.SmoothTensor25.Tradeoff

open Qatlib.Concepts.SubsetKikuchi.SubsetMatrix
open MeasureTheory ProbabilityTheory

/-- Product of independent standard Gaussian laws on unordered order-r coordinates. -/
noncomputable def symmetricGaussian (n r : Nat) : Measure (Level n r → ℝ) := by
  classical
  exact Measure.pi fun _ => gaussianReal 0 1

/-- Planted model on distinct symmetric coordinates. -/
def plantedTensor {n r : Nat} (noise : Level n r → ℝ) (v : Fin n → ℝ)
    (strength : ℝ) (s : Level n r) : ℝ := noise s + strength * liftSign v s.val

/-- The spike contributes exactly its strength to each supported signed row term. -/
theorem signed_spike_term {n r level : Nat} (v : Fin n → ℝ) (hv : ∀ i, v i * v i = 1)
    (strength : ℝ) (s t : Level n level) (supported : (delta s.val t.val).card = r) :
    liftSign v s.val * entry (plantedTensor (r := r) (fun _ => 0) v strength) s t * liftSign v t.val =
      strength := by
  simp only [entry, dite_eq_left supported, plantedTensor, zero_add, liftSign_delta v hv]
  calc
    _ = strength * (liftSign v s.val * liftSign v s.val) *
        (liftSign v t.val * liftSign v t.val) := by ring
    _ = strength := by simp [liftSign_square v hv]

/-- Deterministic separation from the even-order noise and planted-energy bounds. -/
theorem separate_even {null planted bound strength : ℝ} {degree : Nat}
    (nullBound : null ≤ bound) (signalBound : strength * degree - bound ≤ planted)
    (margin : 2 * bound < strength * degree) : null ≤ bound ∧ bound < planted :=
  ⟨nullBound, by linarith⟩

/-- The signal strength scale in Theorem 1.11, omitting its order-dependent constant. -/
noncomputable def thresholdScale (n level order : ℝ) : ℝ :=
  n ^ (-order / 4) * level ^ (1 / 2 - order / 4)

/-- The even-order noise factor in Theorem 1.8, expanded into powers of size and level. -/
noncomputable def evenNoiseScale (n level order : ℝ) : ℝ :=
  n ^ (order / 4) * level ^ (order / 4 + 1 / 2)

/-- Multiplying the threshold by the leading degree scale gives the noise scale. -/
theorem threshold_mul_degree {n level : ℝ} (hn : 0 < n) (hl : 0 < level) (order : ℝ) :
    thresholdScale n level order * (n ^ (order / 2) * level ^ (order / 2)) =
      evenNoiseScale n level order := by
  unfold thresholdScale evenNoiseScale
  rw [mul_mul_mul_comm, ← Real.rpow_add hn, ← Real.rpow_add hl]
  congr 2 <;> ring

/-- At fixed ambient dimension, increasing the hierarchy level lowers the signal scale. -/
theorem threshold_antitone {n small large order : ℝ} (hn : 0 < n) (hs : 0 < small)
    (hlevels : small ≤ large) (horder : 2 ≤ order) :
    thresholdScale n large order ≤ thresholdScale n small order := by
  unfold thresholdScale
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn.le _)
  exact Real.rpow_le_rpow_of_nonpos hs hlevels (by linarith)

end Qatlib.Papers.SmoothTensor25.Tradeoff
