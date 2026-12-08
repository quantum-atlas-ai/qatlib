/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.FreeFermion24.MainResults.Prop5SpectralNorm.SourceSpectralNorm

@[expose] public section

/-!
# Operator norm of the reduced clock drive

[AharonovEtAl2007Adiabatic], Claim 3.9, applies the adiabatic theorem to the
reduced interpolation. The endpoint difference from Eqs. (7) and (8) is
Hermitian and each row has at most two entries of modulus `1/2`. The
operator norm is therefore at most one, uniformly in the clock length.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.FreeFermion24.MainResults.Model (rowSupport SparseHermitian)
open Qatlib.Papers.FreeFermion24.MainResults.Prop5SpectralNorm (prop5_spectralNorm_le)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Twice the difference of the two reduced endpoint matrices. -/
private def twiceClockDrive (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  (2 : ℂ) • (S0Final L - S0Init L)

/-- The scaled drive has only zero, plus-one, and minus-one entries. -/
private theorem twice_clock_drive_entries (L : ℕ) (i j : Fin (L + 1)) :
    twiceClockDrive L i j = 0 ∨ twiceClockDrive L i j = 1 ∨ twiceClockDrive L i j = -1 := by
  by_cases h : i = j
  · subst j
    by_cases h0 : i.val = 0
    · norm_num [twiceClockDrive, S0Init, S0Final, h0]
    · by_cases hlast : i.val = L
      · have hL : L ≠ 0 := by omega
        norm_num [twiceClockDrive, S0Init, S0Final, hlast, hL]
      · norm_num [twiceClockDrive, S0Init, S0Final, h0, hlast]
  · by_cases hn : i.val + 1 = j.val ∨ j.val + 1 = i.val <;>
      norm_num [twiceClockDrive, S0Init, S0Final, h, hn]

/-- An interior diagonal and every non-neighboring off-diagonal entry vanish. -/
private theorem twice_clock_drive_support (L : ℕ) (i j : Fin (L + 1))
    (h : twiceClockDrive L i j ≠ 0) :
    (i = j ∧ (i.val = 0 ∨ i.val = L)) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_cases hij : i = j
  · subst j
    apply Or.inl
    refine ⟨rfl, ?_⟩
    by_contra hnot
    push Not at hnot
    exact h (by simp [twiceClockDrive, S0Init, S0Final, hnot.1, hnot.2])
  · apply Or.inr
    by_contra hnot
    exact h (by simp [twiceClockDrive, S0Init, S0Final, hij, hnot])

/-- Each scaled row has at most two supported columns, with a diagonal entry only at an endpoint. -/
private theorem twice_clock_drive_row_support (L : ℕ) (i : Fin (L + 1)) :
    rowSupport (twiceClockDrive L) i ≤ 2 := by
  classical
  let rows := Finset.univ.filter (fun j : Fin (L + 1) => twiceClockDrive L i j ≠ 0)
  let candidates : Finset ℕ := if i.val = 0 then {0, 1}
    else if i.val = L then {L, L - 1} else {i.val - 1, i.val + 1}
  have hsub : rows.image Fin.val ⊆ candidates := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hn := twice_clock_drive_support L i k (Finset.mem_filter.mp hk).2
    by_cases h0 : i.val = 0
    · simp only [candidates, ite_eq_left h0, Finset.mem_insert, Finset.mem_singleton]
      rcases hn with ⟨rfl, _⟩ | h | h <;> omega
    · by_cases hlast : i.val = L
      · simp only [candidates, ite_eq_right h0, ite_eq_left hlast,
          Finset.mem_insert, Finset.mem_singleton]
        rcases hn with ⟨rfl, _⟩ | h | h <;> omega
      · simp only [candidates, ite_eq_right h0, ite_eq_right hlast,
          Finset.mem_insert, Finset.mem_singleton]
        rcases hn with ⟨rfl, h | h⟩ | h | h <;> omega
  have hsize : ∀ a b : ℕ, ({a, b} : Finset ℕ).card ≤ 2 := by
    intro a b
    rcases Finset.card_pair_eq_one_or_two (a := a) (b := b) with h | h <;> omega
  have hcard : candidates.card ≤ 2 := by
    unfold candidates
    split_ifs <;> exact hsize _ _
  calc
    rowSupport (twiceClockDrive L) i = (rows.image Fin.val).card :=
      (Finset.card_image_of_injective rows Fin.val_injective).symm
    _ ≤ candidates.card := Finset.card_le_card hsub
    _ ≤ 2 := hcard

/-- The operator-norm drive bound used for the reduced interpolation in Claim 3.9. The bound is
independent of the number of clock steps. -/
theorem reduced_clock_drive_norm (L : ℕ) : ‖S0Final L - S0Init L‖ ≤ 1 := by
  let drive : SparseHermitian (L + 1) 2 :=
    { A := twiceClockDrive L
      hermitian := ((S0Final_isHermitian L).sub (S0Init_isHermitian L)).smul (by
        simp [IsSelfAdjoint])
      rowSupport_le := twice_clock_drive_row_support L
      entry_norm_le_one := fun i j => by
        rcases twice_clock_drive_entries L i j with h | h | h <;> simp [h] }
  have h := prop5_spectralNorm_le drive
  change ‖(2 : ℂ) • (S0Final L - S0Init L)‖ ≤ (2 : ℝ) at h
  rw [norm_smul] at h
  norm_num at h
  linarith

/-- The difference of two reduced path matrices is their parameter difference times the
endpoint drive. -/
theorem reduced_clock_path_difference (L : ℕ) (s t : ℝ) :
    (HS0 L s).mat - (HS0 L t).mat = ((s - t : ℝ) : ℂ) • (S0Final L - S0Init L) := by
  ext i j
  simp [HS0, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, Matrix.smul_apply]
  ring

/-- The reduced path is one-Lipschitz in the interpolation parameter for the matrix operator norm. -/
theorem reduced_clock_path_lipschitz (L : ℕ) (s t : ℝ) :
    ‖(HS0 L s).mat - (HS0 L t).mat‖ ≤ |s - t| := by
  rw [reduced_clock_path_difference, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (reduced_clock_drive_norm L)

end Qatlib.Papers.AdiabEquiv04.MainResults
