/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deterministic rounding cannot restore certainty on odd grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout

variable {N M k : ℕ}

/-- A permitted integer readout of each scaled counting label in
step 7 of Approx_Count. -/
def permissible (N : ℕ) (d : (m : ℕ) → Fin m → ℤ) : Prop :=
  ∀ m (z : Fin m), |(d m z:ℝ) - estimate N z| ≤ 2/3

/-- One concrete choice within the tolerance, with ties rounded up. -/
def nearest (N m : ℕ) (z : Fin m) : ℤ := ⌊estimate N z + 1/2⌋

theorem nearest_ok (N : ℕ) : permissible N (nearest N) := by
  intro m z
  unfold nearest
  rw [abs_le]
  constructor
  · linarith only [Int.lt_floor_add_one (estimate N z + 1/2)]
  · linarith only [Int.floor_le (estimate N z + 1/2)]

theorem force_exact {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d)
    (z : Fin M) {n : ℕ} (h : estimate N z = n) : d M z = n := by
  apply sub_eq_zero.mp
  apply force_zero
  rw [sub_zero, Int.cast_sub, Int.cast_natCast, ← h]
  exact hd M z

/-- Conditional probability of the right integer on a full-marked
instance. Resolutions below two are excluded by the caller. -/
def fullRead (hN : 0 < N) (d : (m : ℕ) → Fin m → ℤ) (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then
    ∑ z ∈ univ.filter (fun z : Fin m => d m z = N), mass hN univ hm z
  else 0

theorem odd_deficit (hN : 0 < N) (hM : 2 ≤ M) (odd : Odd M)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    fullRead hN d M ≤ 1 - 1 / (M:ℝ)^2 := by
  rw [fullRead, dite_eq_left hM]
  let z : Fin M := ⟨0,by omega⟩
  have he : d M z = (0:ℤ) := force_exact hd z (n:=0) (by simp [estimate, z, aeEstimate])
  have hz : z ∉ univ.filter (fun z : Fin M => d M z = N) := by
    intro hk
    have hh := (mem_filter.mp hk).2
    rw [he] at hh
    omega
  have h := missed hN univ hM _ hz
  rw [show mass hN univ hM z = 1 / (M:ℝ)^2 from odd_zero hN hM odd] at h
  linarith only [h]

theorem even_certain (hN : 0 < N) (hM : 2 ≤ M) (heven : 2 ∣ M)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    fullRead hN d M = 1 := by
  rw [fullRead, dite_eq_left hM, ← total hN univ hM]
  apply sum_subset (subset_univ _)
  intro i hi hout
  by_contra hn
  have hp := lt_of_le_of_ne (nonnegative hN univ hM i) (Ne.symm hn)
  have he : estimate N i = N := by rw [estimate, full_even hN hM heven i hp, mul_one]
  exact hout (mem_filter.mpr ⟨hi,force_exact hd i he⟩)

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
