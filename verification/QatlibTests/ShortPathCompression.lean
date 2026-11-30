/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShortPathOpt18.MainResults.CompressionGap

/-!
# Short-path compression consumer

The real one-spin Hamiltonian has two distinct diagonal energies and a
nonzero spin-flip coupling. Its compression gives the half-unit gap bound
throughout the path, including its coupled endpoint.
-/

set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Papers.ShortPathOpt18.MainResults
open Qatlib.Papers.ShortPathOpt18.MainResults

namespace QatlibTests.ShortPathCompression

/-- The other computational basis state for a single spin. -/
private def up : Config 1 := fun _ => true

/-- The reference spin and the flipped spin are distinct. -/
private theorem up_ne_zero : up ≠ zeroConfig 1 := by
  intro h
  have := congrFun h 0
  simp [up, zeroConfig] at this

/-- The two computational basis states exhaust the one-spin configuration space. -/
private theorem univ_configs : (Finset.univ : Finset (Config 1)) = {zeroConfig 1, up} := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hv : v 0
  · exact Or.inl (funext fun i => by
      simpa only [show i = 0 from Subsingleton.elim i 0, zeroConfig] using hv)
  · exact Or.inr (funext fun i => by
      simpa only [show i = 0 from Subsingleton.elim i 0, up] using hv)

/-- The bare energy splitting is one unit. -/
private def energy (v : Config 1) : ℝ := if v = zeroConfig 1 then -1 else 0

/-- The terminal Hamiltonian has nonzero coupling between the two spin states. -/
private theorem endpoint_coupling :
    hsMatrix energy (1 / 2) 1 1 (zeroConfig 1) up = -(1 / 2) := by
  have hf : up = bitFlip (0 : Fin 1) (zeroConfig 1) := by
    funext i
    simp [show i = 0 from Subsingleton.elim i 0, up, zeroConfig]
  have hx : xMatrix 1 (zeroConfig 1) up = 1 := by
    simp only [xMatrix, Fin.sum_univ_one, ite_eq_left hf]
  norm_num [hsMatrix, hzMatrix, diagonal_apply_ne _ up_ne_zero.symm, hx]

/-- The single complementary basis vector has zero terminal energy. -/
private theorem endpoint_compression :
    ComplementLowerBound (hsMatrix energy (1 / 2) 1 1) (zeroConfig 1) (-1 + 1 / 2) := by
  intro x hx
  have hf : up ≠ bitFlip (0 : Fin 1) up := by
    intro h
    have := congrFun h 0
    simp [up] at this
  have hdiag : hsMatrix energy (1 / 2) 1 1 up up = 0 := by
    norm_num [hsMatrix, hzMatrix, energy, xMatrix, up_ne_zero, hf]
  rw [dotProduct, dotProduct, univ_configs]
  simp [Matrix.mulVec, dotProduct, univ_configs, up_ne_zero.symm, hx]
  nlinarith [sq_nonneg (x up)]

/-- The midpoint has the same compression lower bound as the coupled endpoint. -/
example : ComplementLowerBound (diagonal energy -
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • xMatrix 1)) (zeroConfig 1) (-1 + 1 / 2) := by
  have h : ComplementLowerBound (diagonal energy - (1 : ℝ) •
      ((1 / 2 : ℝ) • xMatrix 1)) (zeroConfig 1) (-1 + 1 / 2) := by
    simpa [hsMatrix, hzMatrix] using endpoint_compression
  exact complement_lower_bound_of_later energy
    (A := (1 / 2 : ℝ) • xMatrix 1)
    (fun i j => by
      change 0 ≤ (1 / 2 : ℝ) * xMatrix 1 i j
      unfold xMatrix
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split <;> norm_num))
    (zeroConfig 1) (s := 1 / 2) (by norm_num) (by norm_num) h
/-- A coupled symmetric two-level matrix has gap at least its diagonal splitting. -/
example : ∃ E, HasSpectralGap (!![(-1 : ℝ), -1; -1, 0]) E 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; -1, 0]
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hL : ComplementLowerBound H 0 0 := by
    intro x hx
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, H, hx]
  obtain ⟨E, _, _, _, _, hgap⟩ :=
    gap_of_complement_lower_bound hH 0 hL (by norm_num [H])
  exact ⟨E, by simpa [H] using hgap⟩

/-- The coupled one-spin Hamiltonian satisfies the half-unit gap at the endpoint. -/
example : hsMatrix energy (1 / 2) 1 1 (zeroConfig 1) up ≠ 0 ∧
    ∃ E, HasSpectralGap (hsMatrix energy (1 / 2) 1 1) E (1 / 2) := by
  have hterminal : ComplementLowerBound (hsMatrix energy (1 / 2) 1 1)
      (zeroConfig 1) (energy (zeroConfig 1) + 1 / 2) := by
    simpa [energy] using endpoint_compression
  obtain ⟨E, _, hgap, _⟩ := short_path_gap_of_terminal_compression energy (zeroConfig 1)
    (B := 1 / 2) (by norm_num) 1 (by norm_num) hterminal 1 ⟨by norm_num, le_rfl⟩
  exact ⟨by rw [endpoint_coupling]; norm_num, E, hgap⟩

end QatlibTests.ShortPathCompression
