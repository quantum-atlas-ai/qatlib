/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QLattice03.MainResults.SubsetCoefficients

@[expose] public section


set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Foundations.FiniteCounts.SubsetMoments

example {α R : Type*} [DecidableEq α] [CommSemiring R]
    {s : Finset α} {x : α} (hx : x ∉ s) (k : ℕ) (a : α → R) :
    weightedSubsetSum (insert x s) (k + 1) a =
      weightedSubsetSum s (k + 1) a + a x * weightedSubsetSum s k a :=
  weightedSubsetSum_succ_insert hx k a

example : weightedSubsetSum (∅ : Finset ℕ) 0 (fun _ => (2 : ℕ)) = 1 := by
  simp [weightedSubsetSum]

example : weightedSubsetSum (∅ : Finset ℕ) 1 (fun _ => (2 : ℕ)) = 0 := by
  simp [weightedSubsetSum]

example (z c : ℂ) :
    (z - c) * (∑ r ∈ Finset.range 0, z ^ (0 - 1 - r) * c ^ r) = z ^ 0 - c ^ 0 :=
  finiteGeometricKernel_mul z c 0

example : finiteCauchyWeight (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 2) 0 = 2 := by
  simp [finiteCauchyWeight]

example {ι : Type*} [Fintype ι] (z g : ι → ℂ) (N : ℕ) (c : ℂ)
    (hz : ∀ i, z i ^ N = 1) (hc : 1 - c ^ N ≠ 0) :
    finiteCauchyWeight z g c =
      (1 - c ^ N)⁻¹ * ∑ r ∈ Finset.range N, c ^ r *
        ∑ i, g i * z i ^ (N - 1 - r) :=
  finiteCauchyWeight_interpolate z g N c hz hc

example : ¬(1 - (1 : ℂ) ^ 1 ≠ 0) := by simp

example : subsetSumSupportExists (fun _ : Fin 1 => (0 : ZMod 2)) 0 0 := by
  simp [subsetSumSupportExists]

example : ¬ subsetSumSupportExists (fun _ : Fin 1 => (0 : ZMod 2)) 1 1 := by
  simp [subsetSumSupportExists]
