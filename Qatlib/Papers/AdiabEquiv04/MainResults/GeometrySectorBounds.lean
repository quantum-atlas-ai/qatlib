/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalPath
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorSeparation

@[expose] public section

/-!
# Comparison with the one-dimensional anchored input sectors

The suffix penalty in [AharonovEtAl2007Adiabatic], p. 27,
adds a positive semidefinite diagonal to the time-zero
input penalty. This yields the same nonzero-input energy
separation and leaves the zero-input clock unchanged.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The additional suffix terms beyond time zero are positive semidefinite. -/
theorem suffix_input_psd {n : ℕ} (L : ℕ) (x : CompBasis n) :
    ((geometrySectorInput L x).mat - (sectorInput L (inputWt x)).mat).PosSemidef := by
  change ((diagonal fun t : Fin (L + 1) => (suffixWeight x t.val : ℂ)) -
    (diagonal fun t => if t = 0 then (inputWt x : ℂ) else 0)).PosSemidef
  rw [diagonal_sub, posSemidef_diagonal_iff]
  intro t
  by_cases h : t = 0
  · subst t
    simp [suffix_weight_initial]
  · simp [h]

/-- The geometric sector's Rayleigh form dominates the time-zero input-penalty form. -/
theorem geometry_sector_rayleigh_ge {n : ℕ} (L : ℕ) (x : CompBasis n) (s : ℝ)
    (v : Vector (Fin (L + 1))) :
    rayleigh ((HS0 L s).add (sectorInput L (inputWt x))).mat v ≤
      rayleigh (geometrySector L x s).mat v := by
  let A := (geometrySectorInput L x).mat
  let B := (sectorInput L (inputWt x)).mat
  have hpos : 0 ≤ rayleigh (A - B) v := (suffix_input_psd L x).re_dotProduct_nonneg v
  have hsum := rayleigh_add B (A - B) v
  rw [show B + (A - B) = A by abel] at hsum
  change rayleigh ((HS0 L s).mat + B) v ≤ rayleigh ((HS0 L s).mat + A) v
  rw [rayleigh_add, rayleigh_add]
  linarith

/-- The geometric all-zero-input sector is exactly the reduced clock Hamiltonian. -/
theorem geometry_sector_zero (n L : ℕ) (s : ℝ) :
    geometrySector L (fun _ : Fin n => (0 : Fin 2)) s = HS0 L s := by
  have ha : (geometrySectorInput L (fun _ : Fin n => (0 : Fin 2))).mat = 0 := by
    simp [geometrySectorInput, suffix_weight_zero]
  have he (A B : Hamiltonian (Fin (L + 1))) (hm : A.mat = B.mat) : A = B := by
    cases A
    cases B
    simp_all
  apply he
  change (HS0 L s).mat + (geometrySectorInput L (fun _ : Fin n => (0 : Fin 2))).mat = (HS0 L s).mat
  rw [ha, add_zero]

/-- Every nonzero input sector stays above the reduced clock ground energy by the anchored bound. -/
theorem geometry_sector_separation {n L : ℕ} (hL : 1 ≤ L) (x : CompBasis n)
    (hx : x ≠ fun _ => 0) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : 0 < Fintype.card (Fin (L + 1))) (v : Vector (Fin (L + 1))) (hv : IsNormalized v) :
    groundEnergy (HS0 L s) hc + 1 / (4 * (L : ℝ) ^ 2) ≤ rayleigh (geometrySector L x s).mat v := by
  exact (clock_sector_separation hL (sector_wt_pos x hx) s hs hs' hc).trans
    ((groundEnergy_le_rayleigh _ hc v hv).trans (geometry_sector_rayleigh_ge L x s v))

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
