/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Fractional.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact success and continuation masses of individual folded labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Fractional

open Real (pi sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.CountRel
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix (chance positive_chance exclude)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N P : ℕ} {φ a b : ℝ}

/-- The mass of reporting a particular numerical folded frequency. -/
def bin (P : ℕ) (φ : ℝ) (j : ℕ) :=
  mass φ (fun z : Fin P => sourceFold P z = j)

private theorem restrict (φ : ℝ) (E : Fin P → Prop) (S : Finset (Fin P))
    (he : ∀ z, E z ↔ z ∈ S) : mass φ E = ∑ z ∈ S, ‖qpeKernel P φ z‖^2 := by
  have hh : univ.filter E = S := by ext z; simp only [mem_filter, mem_univ, true_and, he]
  rw [mass, hh]

/-- A nonzero folded label below the midpoint is exactly a pair of distinct
raw labels. -/
theorem pair_bin (φ : ℝ) (z : Fin P) (hz : 0 < z.val) (hu : 2*z.val < P) :
    bin P φ z.val = ‖qpeKernel P φ z‖^2 + ‖qpeKernel P φ (mirror z)‖^2 := by
  have he (i : Fin P) : sourceFold P i = z.val ↔ i ∈ ({z, mirror z} : Finset (Fin P)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    simp only [mirror, sourceFold, ite_eq_right hz.ne']
    omega
  have hne : z ≠ mirror z := by
    intro h
    have hh := congrArg Fin.val h
    simp only [mirror, ite_eq_right hz.ne'] at hh
    omega
  rw [bin, restrict _ _ {z,mirror z} he, sum_pair hne]

/-- After substituting the squared sines a single identity controls each
nontrivial folded bin. -/
theorem pair_eq (φ : ℝ) (j : ℕ) (hj : 0 < j) (hu : 2*j < P)
    (hφ : sin (pi*φ)^2 = a) (hb : sin (pi*j/P)^2 = b) :
    (P:ℝ)^2 * bin P φ j * (a-b)^2 = 2*sin (P*(pi*φ))^2 * (a+b-2*a*b) := by
  let z : Fin P := ⟨j, by omega⟩
  have hh := pair φ z
  dsimp only [z] at hh
  rw [hφ, hb] at hh
  rw [show bin P φ j = _ from pair_bin φ z hj hu]
  exact hh

/-- At zero no reflected copy is added. -/
theorem origin (hp : 0 < P) (hφ : sin (pi*φ)^2 = a) :
    (P:ℝ)^2 * bin P φ 0 * a = sin (P*(pi*φ))^2 := by
  let z : Fin P := ⟨0, hp⟩
  have he (i : Fin P) : sourceFold P i = 0 ↔ i ∈ ({z} : Finset (Fin P)) := by
    rw [Finset.mem_singleton, Fin.ext_iff]
    simp only [sourceFold, z]
    omega
  rw [bin, restrict _ _ {z} he, sum_singleton]
  simpa only [z, Nat.cast_zero, mul_zero, zero_div, sub_zero, hφ] using kernel φ z

/-- A continuing pilot has measured folded frequency zero or one. -/
theorem continuing (P : ℕ) (φ : ℝ) :
    mass φ (fun z => sourceFold P z ≤ 1) = bin P φ 0 + bin P φ 1 := by
  unfold bin mass
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

end Qatlib.Papers.QCounting98.MainResults.Fractional
