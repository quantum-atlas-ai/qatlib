/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Papers.PPTCompose26.Composition.NonTrivial

@[expose] public section

/-!
# Degenerate ergotropic gap

For Proposition 1 of [MukherjeeRoyBhattacharyaBanik2016], arXiv:1605.03691v1, p. 4.
The two local Hamiltonians have energy levels 0 and 1. The total energy-one eigenspace
is degenerate and admits passive states with a nonpositive partial transpose.
-/

namespace Qatlib.Papers.ErgotropicGap16.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The tensor-product basis of two qubits. -/
abbrev TwoQubit := Fin 2 × Fin 2

/-- The coefficient vector of the computational state indexed by `a`. -/
def basisKet (a : TwoQubit) : TwoQubit → ℂ := fun i => if i = a then 1 else 0

/-- The unnormalized Bell vector `|01⟩ + |10⟩`. -/
def plusKet : TwoQubit → ℂ := fun i => if i.1 = i.2 then 0 else 1

/-- The unnormalized Bell vector `|01⟩ - |10⟩`. -/
def minusKet : TwoQubit → ℂ := basisKet (0, 1) - basisKet (1, 0)

/-- The equal mixture of the ground product state and the normalized plus Bell state. -/
def state : Matrix TwoQubit TwoQubit ℂ :=
  (1 / 2 : ℝ) • vecMulVec (basisKet (0, 0)) (star (basisKet (0, 0))) +
    (1 / 4 : ℝ) • vecMulVec plusKet (star plusKet)

/-- The local two-level Hamiltonian. -/
def localH : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

/-- The additive Hamiltonian with energy levels `0, 1, 1, 2`. -/
def totalH : Matrix TwoQubit TwoQubit ℂ :=
  diagonal (fun i => (i.1.val : ℂ) + (i.2.val : ℂ))

/-- The displayed total Hamiltonian is the sum of the two local lifts. -/
theorem totalH_additive :
    totalH = localH ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ localH := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [totalH, localH, diagonal, one_apply, kronecker_apply]

/-- The real energy expectation of a state, represented by the real trace pairing. -/
def energy {n : Type*} [Fintype n] (H R : Matrix n n ℂ) : ℝ :=
  (trace (H * R)).re

/-- Evolution of an operator by a unitary conjugation. -/
def rotate {n : Type*} [Fintype n] (U R : Matrix n n ℂ) : Matrix n n ℂ := U * R * Uᴴ

/-- The example is a positive semidefinite trace-one operator. -/
theorem state_density : state.PosSemidef ∧ trace state = 1 := by
  constructor
  · exact ((posSemidef_vecMulVec_self_star (basisKet (0, 0))).smul (by norm_num)).add
      ((posSemidef_vecMulVec_self_star plusKet).smul (by norm_num))
  · norm_num [state, basisKet, plusKet, vecMulVec, trace, diag, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The complement of the state's half-identity upper bound is positive semidefinite. -/
theorem state_half_bound : ((1 / 2 : ℝ) • (1 : Matrix TwoQubit TwoQubit ℂ) - state).PosSemidef := by
  have h :
      (1 / 2 : ℝ) • (1 : Matrix TwoQubit TwoQubit ℂ) - state =
        (1 / 4 : ℝ) • vecMulVec minusKet (star minusKet) +
          (1 / 2 : ℝ) • vecMulVec (basisKet (1, 1)) (star (basisKet (1, 1))) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [state, basisKet, plusKet, minusKet, vecMulVec, one_apply]
  rw [h]
  exact ((posSemidef_vecMulVec_self_star minusKet).smul (by norm_num)).add
    ((posSemidef_vecMulVec_self_star (basisKet (1, 1))).smul (by norm_num))

private theorem trace_rotate {n : Type*} [Fintype n] [DecidableEq n]
    (U R : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) : trace (rotate U R) = trace R := by
  have h : Uᴴ * U = 1 := (mem_unitaryGroup_iff'.mp hU)
  rw [rotate, trace_mul_comm (U * R) Uᴴ, ← mul_assoc, h, one_mul]

private theorem total_energy_formula (R : Matrix TwoQubit TwoQubit ℂ) :
    energy totalH R = (R (0, 1) (0, 1)).re + (R (1, 0) (1, 0)).re +
      2 * (R (1, 1) (1, 1)).re := by
  norm_num [energy, totalH, diagonal_mul, trace, diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.mul_re, add_assoc]

/-- The actual input energy is one half. -/
theorem state_energy : energy totalH state = 1 / 2 := by
  rw [total_energy_formula]
  norm_num [state, basisKet, plusKet, vecMulVec]

/-- Every global unitary has energy at least the actual input energy. -/
theorem globally_passive (U : Matrix TwoQubit TwoQubit ℂ) (hU : U ∈ unitaryGroup TwoQubit ℂ) :
    energy totalH state ≤ energy totalH (rotate U state) := by
  have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hpos : (rotate U state).PosSemidef := state_density.1.mul_mul_conjTranspose_same U
  have hbound : ((1 / 2 : ℝ) • (1 : Matrix TwoQubit TwoQubit ℂ) -
      rotate U state).PosSemidef := by
    simpa only [rotate, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU']
      using state_half_bound.mul_mul_conjTranspose_same U
  have h11 : 0 ≤ (rotate U state (1, 1) (1, 1)).re :=
    (Complex.nonneg_iff.mp hpos.diag_nonneg).1
  have h00 : (rotate U state (0, 0) (0, 0)).re ≤ 1 / 2 := by
    have h := (Complex.nonneg_iff.mp
      (hbound.diag_nonneg (i := ((0, 0) : TwoQubit)))).1
    simpa [Complex.sub_re, sub_nonneg] using h
  have ht := congrArg Complex.re ((trace_rotate U state hU).trans state_density.2)
  simp only [trace, diag, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] at ht
  rw [state_energy, total_energy_formula]
  linarith

/-- The globally and locally attainable extracted works both have maximum zero. -/
theorem zero_ergotropy :
    IsGreatest {w : ℝ | ∃ U ∈ unitaryGroup TwoQubit ℂ,
      w = energy totalH state - energy totalH (rotate U state)} 0 ∧
    IsGreatest {w : ℝ | ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ),
      U ∈ unitaryGroup (Fin 2) ℂ ∧ V ∈ unitaryGroup (Fin 2) ℂ ∧
      w = energy totalH state - energy totalH (rotate (U ⊗ₖ V) state)} 0 := by
  constructor
  · refine ⟨⟨1, one_mem _, by simp [rotate]⟩, ?_⟩
    rintro w ⟨U, hU, rfl⟩
    exact sub_nonpos.mpr (globally_passive U hU)
  · refine ⟨⟨1, 1, one_mem _, one_mem _, by simp [rotate]⟩, ?_⟩
    rintro w ⟨U, V, hU, hV, rfl⟩
    have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
    have hV' : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
    have h := mem_unitaryGroup_iff.mpr (show (U ⊗ₖ V) * star (U ⊗ₖ V) = 1 by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
        hU', hV', one_kronecker_one])
    exact sub_nonpos.mpr (globally_passive (U ⊗ₖ V) h)

/-- The common reduced state of both physical subsystems. -/
def marginal : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]

/-- Partial traces over the two factors give the same diagonal local state. -/
theorem both_marginals :
    PartialTrace state = marginal ∧
      PartialTrace (state.submatrix (Prod.swap : TwoQubit → TwoQubit) Prod.swap) = marginal := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PartialTrace, Matrix.submatrix, state, marginal, basisKet, plusKet, vecMulVec,
      diagonal, Fin.sum_univ_two]

private theorem local_energy_formula (R : Matrix (Fin 2) (Fin 2) ℂ) :
    energy localH R = (R 1 1).re := by
  simp [energy, localH, diagonal_mul, trace, diag, Fin.sum_univ_two]

/-- Each reduced state already minimizes its actual Hamiltonian energy over all local unitaries. -/
theorem marginals_passive (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    energy localH marginal ≤ energy localH (rotate U marginal) := by
  have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hcap : marginal - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![(1 / 2 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [marginal, diagonal, one_apply]
  have hd : (diagonal ![(1 / 2 : ℂ), 0]).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  have h : (rotate U marginal - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    rw [← hcap] at hd
    simpa only [rotate, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU']
      using hd.mul_mul_conjTranspose_same U
  have hd₁ := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))).1
  have hm : (marginal 1 1).re = (1 / 4 : ℝ) := by norm_num [marginal, diagonal]
  rw [local_energy_formula, local_energy_formula, hm]
  simpa [Complex.sub_re, sub_nonneg] using hd₁

/-- The vector `|00⟩ - 2|11⟩` for the partial transpose test. -/
def pptKet : TwoQubit → ℂ := basisKet (0, 0) - 2 • basisKet (1, 1)

/-- The partial transpose has a negative quadratic form on an explicit vector. -/
theorem partial_transpose_form :
    star pptKet ⬝ᵥ (partialTransposeRef state *ᵥ pptKet) = (-1 / 2 : ℂ) := by
  norm_num [pptKet, partialTransposeRef, state, basisKet, plusKet, vecMulVec, dotProduct, mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  change star (2 : ℂ) * (1 / 4) = 1 / 2
  norm_num [star_ofNat]

/-- The `00,11` principal submatrix of the partial transpose has determinant `-1/16`. -/
theorem partial_transpose_minor :
    ((partialTransposeRef state).submatrix (fun i : Fin 2 => (i, i))
      (fun i : Fin 2 => (i, i))).det = (-1 / 16 : ℂ) := by
  norm_num [det_fin_two, partialTransposeRef, state, basisKet, plusKet, vecMulVec]

/-- PPT necessity implies the physical input state is entangled. -/
theorem state_entangled : ¬ IsSeparable state := by
  intro hs
  have hpos :=
    Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef hs
  have h := hpos.dotProduct_mulVec_nonneg pptKet
  rw [partial_transpose_form, Complex.nonneg_iff] at h
  norm_num at h

/-- The degenerate Hamiltonian admits an entangled state that is already globally and locally passive. -/
theorem proposition_one_counterexample :
    (state.PosSemidef ∧ trace state = 1) ∧ (¬ IsSeparable state) ∧
      (∀ U ∈ unitaryGroup TwoQubit ℂ, energy totalH state ≤ energy totalH (rotate U state)) ∧
      (PartialTrace state = marginal ∧
        PartialTrace (state.submatrix (Prod.swap : TwoQubit → TwoQubit) Prod.swap) = marginal) ∧
      (∀ U ∈ unitaryGroup (Fin 2) ℂ, energy localH marginal ≤ energy localH (rotate U marginal)) :=
  ⟨state_density, state_entangled, globally_passive, both_marginals, marginals_passive⟩

end

end Qatlib.Papers.ErgotropicGap16.MainResults
