/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogSimCode24.MainResults.GadgetModel

/-!
# Single-qubit error compression in the zero-energy space

[CaoEtAl2024], Section III.B, Eq. (11), uses the full zero-energy projector.
With nonzero coefficients of distinct absolute values in each block, the
nonidentity single-qubit Pauli operators change the energy of every Bell label.
The result allows zero-energy cancellations between different blocks.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnalogSimCode24.MainResults

open Qatlib.Papers.AnalogSimCode24.MainResults.GadgetModel

variable {β : Type} [Fintype β] [DecidableEq β]

/-- A Bell-basis monomial that sends every zero-energy label outside the
zero-energy sector has zero compression to that sector. -/
private theorem compress_mono_eq_zero (gx gz : β → ℝ) (f : State β → State β)
    (coeff : State β → ℂ) (h : ∀ ω, energy gx gz ω = 0 → energy gx gz (f ω) ≠ 0) :
    P0 gx gz * mono f coeff * P0 gx gz = 0 := by
  unfold P0
  rw [mono_mul, mono_mul]
  ext i j
  by_cases hj : energy gx gz j = 0
  · simp [mono, hj, h j hj]
  · simp [mono, hj]

/-- A nonzero penalty weight makes any single-sign flip leave the zero-energy sector. -/
private theorem one_flip_leaves_zero (gx gz : β → ℝ) (x : Coord β)
    (hw : coordWeight gx gz x ≠ 0) (ω : State β) (hω : energy gx gz ω = 0) :
    energy gx gz (flipAt x ω) ≠ 0 := by
  rw [energy_flipAt, hω, zero_add]
  have hs : (Sign.sgn (ω x) : ℝ) ≠ 0 := by
    exact_mod_cast Sign.sgn_ne_zero (ω x)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hs

/-- The full zero-energy projector detects either physical X or physical Z
at any qubit of a block whose two penalty coefficients are nonzero. -/
theorem zero_compression_pauli (gx gz : β → ℝ) (b : β) (i : Fin 4) (P : PauliUnit)
    (hx : gx b ≠ 0) (hz : gz b ≠ 0) :
    P0 gx gz * (P.op b i).mat * P0 gx gz = 0 := by
  rw [PauliOp.mat]
  apply compress_mono_eq_zero
  intro ω hω
  refine one_flip_leaves_zero gx gz _ ?_ ω hω
  cases P
  · simpa [PauliUnit.op, coordWeight, coord] using hz
  · simpa [PauliUnit.op, coordWeight, coord] using hx

/-- Opposite Pauli axes flip two signs of one Bell pair. Distinct absolute
penalty weights make those energy changes unable to cancel. -/
private theorem opposite_flips_leave_zero (gx gz : β → ℝ) (b : β) (i : Fin 4)
    (hweights : |gx b| ≠ |gz b|) (ω : State β) (hω : energy gx gz ω = 0) :
    energy gx gz (flipAt (coord b i 0) (flipAt (coord b i 1) ω)) ≠ 0 := by
  have hcoord : coord b i 0 ≠ coord b i 1 := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun c : Coord β => c.2.2) h)
  intro h
  rw [energy_flipAt_flipAt gx gz hcoord, hω] at h
  have hgz : coordWeight gx gz (coord b i 0) = gz b := by simp [coordWeight, coord]
  have hgx : coordWeight gx gz (coord b i 1) = gx b := by simp [coordWeight, coord]
  rw [hgz, hgx] at h
  have hs : gz b * (Sign.sgn (ω (coord b i 0)) : ℝ) =
      -(gx b * (Sign.sgn (ω (coord b i 1)) : ℝ)) := by
    linarith only [h]
  have habs (s : Sign) : |(Sign.sgn s : ℝ)| = 1 := by
    cases s <;> norm_num [Sign.sgn]
  have he := congrArg abs hs
  simp only [abs_mul, abs_neg, habs, mul_one] at he
  exact hweights he.symm

/-- The same-site product XZ also has zero compression. Its scalar multiple
by the imaginary unit supplies the physical Y case. -/
theorem zero_compression_pauli_product (gx gz : β → ℝ) (b : β) (i : Fin 4)
    (hweights : |gx b| ≠ |gz b|) :
    P0 gx gz * ((PauliUnit.X.op b i).mat * (PauliUnit.Z.op b i).mat) * P0 gx gz = 0 := by
  rw [PauliOp.mat, PauliOp.mat, mono_mul]
  apply compress_mono_eq_zero
  exact opposite_flips_leave_zero gx gz b i hweights

/-- The indicator of the zero-energy Bell labels is idempotent. -/
private theorem zeroProjector_idempotent (gx gz : β → ℝ) :
    P0 gx gz * P0 gx gz = P0 gx gz := by
  unfold P0
  rw [mono_mul]
  apply mono_congr rfl
  funext ω
  by_cases h : energy gx gz ω = 0 <;> simp [h]

/-- In the physical one-site Pauli expansion, only the identity coefficient
survives compression to the full zero-energy eigenspace, as in Eq. (11). -/
theorem compress_local_pauli_span (gx gz : β → ℝ) (b : β) (i : Fin 4)
    (hx : gx b ≠ 0) (hz : gz b ≠ 0) (hweights : |gx b| ≠ |gz b|) (a x z y : ℂ) :
    P0 gx gz * (a • 1 + x • (PauliUnit.X.op b i).mat + z • (PauliUnit.Z.op b i).mat +
      y • ((PauliUnit.X.op b i).mat * (PauliUnit.Z.op b i).mat)) * P0 gx gz =
      a • P0 gx gz := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    zero_compression_pauli gx gz b i _ hx hz, zero_compression_pauli_product gx gz b i hweights,
    zeroProjector_idempotent, smul_zero, add_zero]

end Qatlib.Papers.AnalogSimCode24.MainResults
