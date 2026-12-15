/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Papers.LatticeFilter21.MainResults.Model.SourceModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rank of cyclic shifts of a Fourier error state

[ChenLiuZhandry2021], Eq. (20) and Lemma 40, count the independent shifts
of the Fourier transform of a window amplitude. The rank is the size of
its support because the shift matrix is unitarily similar to the amplitude
diagonal times a nonzero phase and normalization.

<https://arxiv.org/pdf/2108.11015v2#page=34>
-/

namespace Qatlib.Papers.LatticeFilter21.MainResults

open Matrix
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Papers.LatticeFilter21.MainResults (fhat invSqrt)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {q : ℕ} [NeZero q]

/-- The shift-state matrix with the state of shift `y + j` as column `j`. -/
noncomputable def fourierShiftMatrix (f : ZMod q → ℂ) (y : ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  fun k j => fhat f (k - y - j)

/-- The matrix of Fourier shifts has rank equal to the number of nonzero original amplitudes. -/
theorem fourier_shift_rank (f : ZMod q → ℂ) (y : ZMod q) :
    (fourierShiftMatrix f y).rank = (Finset.univ.filter (fun x => f x ≠ 0)).card := by
  classical
  let F := zmodQFTGate (N := q)
  set t : ℂ := (Real.sqrt (q : ℝ) : ℂ) with htdef
  let w (x : ZMod q) := t * f x * ZMod.stdAddChar (-(y * x))
  have ht : t ≠ 0 := by
    rw [htdef]
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos q))
  have htStar : star t = t := by
    rw [htdef]
    exact Complex.conj_ofReal _
  have phaseStar (z : ZMod q) : star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) :=
    conj_stdAddChar z
  have hdiag : fourierShiftMatrix f y = F * Matrix.diagonal w * Fᴴ := by
    ext k j
    change fhat f (k - y - j) = (F * Matrix.diagonal w * Fᴴ) k j
    rw [fhat, Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hchar : ZMod.stdAddChar (x * (k - y - j)) =
        ZMod.stdAddChar (k * x) * ZMod.stdAddChar (-(y * x)) * ZMod.stdAddChar (-(j * x)) := by
      rw [show x * (k - y - j) = k * x + -(y * x) + -(j * x) by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    simp only [F, zmodQFTGate_apply, w, invSqrt, hchar, ← htdef, star_mul, star_inv₀,
      htStar, phaseStar]
    field_simp [ht]
  have hF : F * Fᴴ = 1 := zmodQFTGate_mul_conjTranspose (NeZero.pos q)
  rw [hdiag, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hF),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hF),
    Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro x _
  have hphase : ZMod.stdAddChar (-(y * x)) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [norm_stdAddChar]; norm_num)
  simp [w, ht, hphase]

/-- The centered window `[-B,B]` mapped to residues modulo `q`. -/
def centeredSupport (B : ℕ) : Finset (ZMod q) :=
  Finset.univ.image (fun i : Fin (2 * B + 1) => (i.val : ZMod q) - B)

/-- The bounded uniform amplitude used before the Fourier transform. -/
noncomputable def centeredAmplitude (B : ℕ) (x : ZMod q) : ℂ :=
  if x ∈ centeredSupport B then invSqrt (2 * B + 1) else 0

/-- For a nonwrapping uniform window the shift matrix has rank `2B+1`, as does
its transpose in the paper's row convention ([ChenLiuZhandry2021], Lemma 40). -/
theorem rank_centered_fourier_shifts (B : ℕ) (hB : 2 * B + 1 ≤ q) (y : ZMod q) :
    (fourierShiftMatrix (centeredAmplitude B) y)ᵀ.rank = 2 * B + 1 := by
  classical
  have hamp : invSqrt (2 * B + 1) ≠ 0 := by
    unfold invSqrt
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity :
      (0 : ℝ) < ((2 * B + 1 : ℕ) : ℝ)))
  have hwindow : Finset.univ.filter (fun x : ZMod q => centeredAmplitude B x ≠ 0) =
      centeredSupport B := by
    ext x
    by_cases hx : x ∈ centeredSupport B <;> simp [centeredAmplitude, hx, hamp]
  rw [Matrix.rank_transpose, fourier_shift_rank, hwindow, centeredSupport,
    Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have he : (i.val : ZMod q) = j.val := by
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod q => z + B) hij
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hB),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hB)] using congrArg ZMod.val he

end Qatlib.Papers.LatticeFilter21.MainResults
