/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# A physical two-mode boundary for covariance resetting

On the one-particle sector of two modes, the raw covariance has entries
`conj (ψ a) * ψ b`, in the convention of Eq. (2). A balanced one-particle
unitary yields a valid covariance. Resetting the bath occupation to vacuum
while retaining the cross entries takes it outside the positive cone.

## References

* [Kumar, Lazarides, and Ala-Nissila (2026)][KumarLazaridesAlaNissila2026Reset],
  arXiv:2603.27619v1, Eqs. (2), (4)–(5), (20)–(22).
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix ComplexOrder

namespace Qatlib.Papers.CoherentReset26.MainResults

noncomputable section

/-- The Eq. (2) covariance of amplitudes in an actual two-mode one-particle register. -/
def particleCovariance (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (star ψ) ψ

/-- The particle occupies the system mode, with the bath mode in vacuum. -/
def systemParticle : Fin 2 → ℂ := ![1, 0]

/-- One exact amplitude of a balanced splitter, including a common global phase. -/
def balancedAmplitude : ℂ := (1 + Complex.I) / 2

/-- Symmetric Hadamard splitter, carrying the same phase in both output amplitudes. -/
def balancedUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![balancedAmplitude, balancedAmplitude; balancedAmplitude, -balancedAmplitude]

/-- Plane rotation up to a common phase, with the same normalization as the splitter. -/
def rotationUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![balancedAmplitude, -balancedAmplitude; balancedAmplitude, balancedAmplitude]

/-- The raw indexed covariance law printed in Eq. (5). -/
def indexedCovariance (U ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ∑ i : Fin 2, ∑ j : Fin 2, star (U a i) * U b j * ρ i j

/-- The compact covariance law printed separately in Eq. (4). -/
def compactCovariance (U ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Uᴴ * ρ * U

/-- EC with a vacuum bath erases the bath diagonal and retains both cross entries. -/
def vacuumEC (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0, ρ 0 1; ρ 1 0, 0]

/-- RI with a vacuum bath also erases both cross entries. -/
def vacuumRI (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0, 0; 0, 0]

/-- The covariance before resetting in the balanced two-mode example. -/
def beforeReset : Matrix (Fin 2) (Fin 2) ℂ :=
  particleCovariance (balancedUnitary *ᵥ systemParticle)

/-- The normalized amplitude has squared modulus one half. -/
private theorem star_amplitude_mul :
    starRingEnd ℂ balancedAmplitude * balancedAmplitude = (1 / 2 : ℂ) := by
  apply Complex.ext <;> norm_num [balancedAmplitude, Complex.div_re, Complex.div_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-- The finite balanced splitter is a genuine one-particle unitary. -/
theorem balanced_is_unitary : balancedUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [balancedUnitary, Matrix.star_apply, Matrix.mul_apply,
      Fin.sum_univ_two, star_amplitude_mul]

/-- The plane-rotation witness is also unitary on the one-particle register. -/
theorem rotation_is_unitary : rotationUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [rotationUnitary, Matrix.star_apply, Matrix.mul_apply,
      Fin.sum_univ_two, star_amplitude_mul]

/-- The unreset covariance equals the two-mode matrix in the C17 exact witness. -/
theorem before_reset_entries :
    beforeReset = !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [beforeReset, particleCovariance, balancedUnitary, systemParticle,
      Matrix.mulVec, Matrix.vecMulVec, dotProduct, Fin.sum_univ_two, star_amplitude_mul]

/-- A balanced unitary applied to this normalized one-particle input gives a
positive trace-one covariance immediately before resetting. -/
theorem before_reset_physical :
    beforeReset.PosSemidef ∧ beforeReset.trace = 1 := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_star_self (balancedUnitary *ᵥ systemParticle)
  · norm_num [before_reset_entries, Matrix.trace, Fin.sum_univ_two]

/-- The complementary projector is positive, as required of a fermionic covariance. -/
theorem before_reset_fermion_bound : (1 - beforeReset).PosSemidef := by
  let opposite : Fin 2 → ℂ := ![balancedAmplitude, -balancedAmplitude]
  have hcomp : 1 - beforeReset = particleCovariance opposite := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [before_reset_entries, particleCovariance, opposite, Matrix.vecMulVec,
        star_amplitude_mul]
  rw [hcomp]
  exact Matrix.posSemidef_vecMulVec_star_self opposite

/-- Both printed covariance laws agree on the specific balanced unitary used by the reset witness. -/
theorem before_reset_matches_both :
    compactCovariance balancedUnitary (particleCovariance systemParticle) = beforeReset ∧
    indexedCovariance balancedUnitary (particleCovariance systemParticle) = beforeReset := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [compactCovariance, indexedCovariance, balancedUnitary, particleCovariance,
      systemParticle, before_reset_entries, Matrix.star_apply, Matrix.mul_apply,
      Matrix.vecMulVec, Fin.sum_univ_two, star_amplitude_mul]

/-- The negative value on the mode difference is the explicit failure of positivity. -/
theorem vacuum_ec_negative_form :
    star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ (vacuumEC beforeReset *ᵥ ![1, -1]) = (-1 / 2 : ℂ) := by
  norm_num [vacuumEC, before_reset_entries, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- The Eq. (20)–(22) vacuum overwrite fails to preserve positive semidefiniteness. -/
theorem vacuum_ec_not_posSemidef : ¬ (vacuumEC beforeReset).PosSemidef := by
  intro h
  have hform := h.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℂ)
  rw [vacuum_ec_negative_form] at hform
  have hreal : (0 : ℝ) ≤ (-1 / 2 : ℂ).re := (Complex.nonneg_iff.mp hform).1
  norm_num at hreal

/-- In the same witness, the RI rule erases both correlations as specified. -/
theorem vacuum_ri_entries :
    vacuumRI beforeReset = !![(1 / 2 : ℂ), 0; 0, 0] := by
  simp [vacuumRI, before_reset_entries]

/-- On a separate unitary, the printed compact and indexed laws have opposite signed cross terms. -/
theorem rotation_formulas_disagree :
    compactCovariance rotationUnitary (particleCovariance systemParticle) 0 1 =
      (-1 / 2 : ℂ) ∧
    indexedCovariance rotationUnitary (particleCovariance systemParticle) 0 1 =
      (1 / 2 : ℂ) := by
  constructor <;>
    norm_num [compactCovariance, indexedCovariance, rotationUnitary, particleCovariance,
      systemParticle, Matrix.star_apply, Matrix.mul_apply, Matrix.vecMulVec,
      Fin.sum_univ_two, star_amplitude_mul]

end

end Qatlib.Papers.CoherentReset26.MainResults
