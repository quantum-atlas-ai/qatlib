/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorPath

@[expose] public section

/-!
# Block diagonalization of the actual legal-clock Hamiltonian

[AharonovEtAl2007Adiabatic], Claim 3.13, printed p. 16,
uses the input sectors to block diagonalize the restriction of the path
to the whole legal-clock space.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The sector matrices put together in the product order of the full legal basis. -/
def sectorBlocks (n L : ℕ) (s : ℝ) : Matrix (LegalClockBasis n L) (LegalClockBasis n L) ℂ :=
  fun i j => if i.1 = j.1 then (sectorPath L s (inputWt j.1)).mat i.2 j.2 else 0

/-- The physical source path intertwines with the complete matrix of input sectors. -/
theorem source_sector_block_mul {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    (sourcePath n L hL gates s).mat * sectorBasis (L := L) gates =
      sectorBasis (L := L) gates * sectorBlocks n L s := by
  ext p w
  obtain ⟨x, t⟩ := w
  let C := sectorEmbed (L := L) gates x
  let H := (sourcePath n L hL gates s).mat
  let A := (sectorPath L s (inputWt x)).mat
  have h : H * C = C * A := source_path_sector_mul hL gates x s
  change (H * C) p t = ∑ z : LegalClockBasis n L,
    sectorBasis (L := L) gates p z * sectorBlocks n L s z (x, t)
  rw [congrFun (congrFun h p) t, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [sectorBasis, sectorBlocks, ite_true]
    rfl
  · intro y _ hy
    simp [sectorBlocks, hy]
  · simp

/-- The actual physical restriction written in legal computational coordinates. -/
def legalPath {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    Hamiltonian (LegalClockBasis n L) :=
  restrict (legalClockEmbed n L) (sourcePath n L hL gates s) (legal_clock_embed_isometry n L)

/-- Claim 3.13. Unitary conjugation of the actual legal-clock Hamiltonian gives exactly
the direct sum of clock Hamiltonians with their input penalties. -/
theorem source_legal_blocks {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    (restrict (sectorChange (L := L) gates) (legalPath hL gates s)
      (sector_change_isometry gates)).mat = sectorBlocks n L s := by
  let U := sectorChange (L := L) gates
  let V := legalClockEmbed n L
  let B := sectorBasis (L := L) gates
  let H := (sourcePath n L hL gates s).mat
  have hB : B = V * U := sector_basis_eq gates
  have hB' : Bᴴ = Uᴴ * Vᴴ := by rw [hB, Matrix.conjTranspose_mul]
  have hi : Bᴴ * B = 1 := sector_basis_isometry gates
  have hm : H * B = B * sectorBlocks n L s := source_sector_block_mul hL gates s
  change Uᴴ * (Vᴴ * H * V) * U = sectorBlocks n L s
  calc
    _ = Bᴴ * (H * B) := by rw [hB', hB]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hm, ← Matrix.mul_assoc, hi, Matrix.one_mul]

/-- A block diagonal matrix acts on each input sector independently. -/
theorem sector_blocks_mulVec {n L : ℕ} (s : ℝ) (v : Vector (LegalClockBasis n L))
    (x : CompBasis n) (t : Fin (L + 1)) :
    (sectorBlocks n L s *ᵥ v) (x, t) =
      ((sectorPath L s (inputWt x)).mat *ᵥ (fun j => v (x, j))) t := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [sectorBlocks]
  · intro y _ hy
    simp [sectorBlocks, Ne.symm hy]
  · simp

/-- The quadratic form of the source block matrix is the sum of the sector quadratic forms. -/
theorem sector_blocks_rayleigh {n L : ℕ} (s : ℝ) (v : Vector (LegalClockBasis n L)) :
    rayleigh (sectorBlocks n L s) v =
      ∑ x : CompBasis n, rayleigh (sectorPath L s (inputWt x)).mat (fun j => v (x, j)) := by
  unfold rayleigh dotProduct
  rw [Fintype.sum_prod_type, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.star_apply, sector_blocks_mulVec]

/-- The squared norm in block coordinates is the sum of input-sector squared norms. -/
theorem sector_blocks_normSq {n L : ℕ} (v : Vector (LegalClockBasis n L)) :
    normSq v = ∑ x : CompBasis n, normSq (fun j : Fin (L + 1) => v (x, j)) := by
  unfold normSq
  exact Fintype.sum_prod_type _

end Qatlib.Papers.AdiabEquiv04.MainResults
