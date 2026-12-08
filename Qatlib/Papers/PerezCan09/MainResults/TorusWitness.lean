/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Scalar freedom in the square PEPS gauges

The uniform tensor copies its four virtual indices into one physical word. The one-site
boundary map is therefore injective. The finite torus contraction is nonzero, and unequal
horizontal scalar gauges give the same four-leg action with their paired inverses.
The model addresses the matrix uniqueness sentence of [PerezGarciaEtAl2009], Theorem 4.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Kronecker Matrix

namespace Qatlib.Papers.PerezCan09.MainResults.TorusWitness

/-- A single virtual leg has bond dimension two. -/
abbrev Leg := Fin 2

/-- Four ordered indices in source order left, down, right, up. -/
abbrev PortWord := (Leg × Leg) × (Leg × Leg)

/-- A square complex matrix on a single virtual leg. -/
abbrev LegMatrix := Matrix Leg Leg ℂ

/-- The physical basis is the full four-port word, of dimension sixteen. -/
def siteTensor : Matrix PortWord PortWord ℂ := 1

/-- The one-site boundary-to-physical map is the site tensor applied to boundary data. -/
def oneSiteRegion (boundary : PortWord → ℂ) : PortWord → ℂ :=
  siteTensor.mulVec boundary

/-- An arbitrary boundary function is returned entry by entry by the one-site tensor. -/
theorem one_site_region_eq (boundary : PortWord → ℂ) : oneSiteRegion boundary = boundary := by
  exact Matrix.one_mulVec boundary

/-- The one-site region is injective in the sense of the source boundary map. -/
theorem one_site_injective : Function.Injective oneSiteRegion := by
  intro first second h
  simpa only [one_site_region_eq] using h

/-- The finite square torus has ten coordinates per side. -/
abbrev Site := Fin 10 × Fin 10

/-- A bond assignment stores the outgoing right and up virtual indices at each site. -/
abbrev Bonds := Site → Bool → Leg

/-- Incoming indices use the neighbors' outgoing indices with cyclic coordinates. -/
def portsAt (bonds : Bonds) (v : Site) : PortWord :=
  ((bonds (v.1, v.2 - 1) false, bonds (v.1 - 1, v.2) true),
    (bonds v false, bonds v true))

/-- Contract the shared bonds of the uniform tensor around the torus. -/
def periodicAmplitude (physical : Site → PortWord) : ℂ :=
  ∑ bonds : Bonds, ∏ v : Site, siteTensor (physical v) (portsAt bonds v)

/-- Choose the physical word in which every port has the zero index. -/
def allZeroPhysical : Site → PortWord := fun _ => ((0, 0), (0, 0))

/-- The all-zero physical word admits exactly the all-zero bond assignment. -/
theorem periodic_amplitude_all_zero : periodicAmplitude allZeroPhysical = 1 := by
  classical
  let zeroBonds : Bonds := fun _ _ => 0
  unfold periodicAmplitude
  rw [Finset.sum_eq_single zeroBonds]
  · apply Finset.prod_eq_one
    intro v _
    simp [portsAt, zeroBonds, allZeroPhysical, siteTensor, Matrix.one_apply]
  · intro bonds _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
    obtain ⟨direction, hd⟩ := Function.ne_iff.mp hv
    have different : portsAt bonds v ≠ allZeroPhysical v := by
      intro e
      cases direction
      · exact hd (congrArg (fun p : PortWord => p.2.1) e)
      · exact hd (congrArg (fun p : PortWord => p.2.2) e)
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [siteTensor, Ne.symm different]
  · simp

/-- The two physical dimensions have the strict one-site size budget of Theorem 4. -/
theorem source_patch_size : 5 * 1 < (10 : ℕ) ∧ 5 * 1 < (10 : ℕ) := by
  decide

/-- A nonzero scalar defines an invertible multiple of the virtual identity. -/
def scalarGauge (scalar : ℂ) (h : scalar ≠ 0) : LegMatrixˣ where
  val := scalar • (1 : LegMatrix)
  inv := scalar⁻¹ • (1 : LegMatrix)
  val_inv := by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ h, one_smul]
  inv_val := by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ h, one_smul]

/-- The paired horizontal and vertical gauges act in the order used by Theorem 4. -/
def fourLegGauge (horizontal vertical : LegMatrixˣ) : Matrix PortWord PortWord ℂ :=
  ((horizontal.val ⊗ₖ vertical.val) ⊗ₖ (horizontal.inv ⊗ₖ vertical.inv))

/-- The source row equation for the two identical site tensors in the witness. -/
def IsGaugeForEqualTensors (horizontal vertical : LegMatrixˣ) : Prop :=
  siteTensor * fourLegGauge horizontal vertical = siteTensor

/-- Rescaling the horizontal identity cancels against its actual inverse on the right leg. -/
theorem scalar_gauge_tensor (scalar : ℂ) (h : scalar ≠ 0) :
    fourLegGauge (scalarGauge scalar h) 1 = 1 := by
  change (((scalar • (1 : LegMatrix)) ⊗ₖ (1 : LegMatrix)) ⊗ₖ
    ((scalar⁻¹ • (1 : LegMatrix)) ⊗ₖ (1 : LegMatrix))) = 1
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    inv_mul_cancel₀ h, one_smul, Matrix.one_kronecker_one]

/-- Every nonzero horizontal scalar gauge satisfies the identical-tensor row equation. -/
theorem scalar_gauge_solves (scalar : ℂ) (h : scalar ≠ 0) :
    IsGaugeForEqualTensors (scalarGauge scalar h) 1 := by
  unfold IsGaugeForEqualTensors
  rw [scalar_gauge_tensor, mul_one]

/-- Scaling the identity by two changes its matrix, as tested at the first diagonal entry. -/
theorem doubled_gauge_ne_identity : scalarGauge 2 (by norm_num) ≠ (1 : LegMatrixˣ) := by
  intro eq
  have h := congrArg (fun u : LegMatrixˣ => u.val 0 0) eq
  change ((2 : ℂ) • (1 : LegMatrix)) 0 0 = (1 : LegMatrix) 0 0 at h
  norm_num [Matrix.smul_apply, Matrix.one_apply] at h

/-- Literal distinct-matrix uniqueness fails for a nonzero finite PEPS with injective region. -/
theorem injective_torus_counterexample :
    Function.Injective oneSiteRegion ∧
    periodicAmplitude allZeroPhysical = 1 ∧
    (5 * 1 < (10 : ℕ) ∧ 5 * 1 < (10 : ℕ)) ∧
    ∃ y₁ y₂ z : LegMatrixˣ, y₁ ≠ y₂ ∧
      IsGaugeForEqualTensors y₁ z ∧ IsGaugeForEqualTensors y₂ z := by
  refine ⟨one_site_injective, periodic_amplitude_all_zero, source_patch_size, 1,
    scalarGauge 2 (by norm_num), 1, Ne.symm doubled_gauge_ne_identity, ?_, scalar_gauge_solves 2 _⟩
  · change siteTensor * (((1 : LegMatrix) ⊗ₖ (1 : LegMatrix)) ⊗ₖ
      ((1 : LegMatrix) ⊗ₖ (1 : LegMatrix))) = siteTensor
    simp only [Matrix.one_kronecker_one, mul_one]

/-- One horizontal loop contains each column of a single row exactly once. -/
def horizontalLoop (row : Fin 10) : Finset Site :=
  Finset.univ.map ⟨fun col => (row, col), fun _ _ h => congrArg Prod.snd h⟩

/-- One vertical loop contains each row of a single column exactly once. -/
def verticalLoop (col : Fin 10) : Finset Site :=
  Finset.univ.map ⟨fun row => (row, col), fun _ _ h => congrArg Prod.fst h⟩

/-- Diagonal physical action by the unitary minus identity at the selected sites. -/
def phaseOn (sites : Finset Site) (physical : Site → PortWord) : ℂ :=
  (-1 : ℂ) ^ sites.card * periodicAmplitude physical

/-- Each horizontal and vertical loop has trivial total phase, but one site changes the vector. -/
theorem loop_phase_counterexample :
    (∀ row : Fin 10, phaseOn (horizontalLoop row) = periodicAmplitude) ∧
    (∀ col : Fin 10, phaseOn (verticalLoop col) = periodicAmplitude) ∧
    phaseOn ({(0, 0)} : Finset Site) allZeroPhysical ≠ periodicAmplitude allZeroPhysical := by
  constructor
  · intro row
    funext word
    norm_num [phaseOn, horizontalLoop]
  constructor
  · intro col
    funext word
    norm_num [phaseOn, verticalLoop]
  · norm_num [phaseOn, periodic_amplitude_all_zero]

/-- The ordered standard row with its nonzero entry in the first column. -/
def firstRow : Matrix (Fin 1) (Fin 2) ℂ := fun _ i => if i = 0 then 1 else 0

/-- The ordered standard row with its nonzero entry in the second column. -/
def secondRow : Matrix (Fin 1) (Fin 2) ℂ := fun _ i => if i = 1 then 1 else 0

/-- Both standard rows have explicit right inverses and hence full row rank. -/
theorem standard_rows_right_inverse :
    firstRow * firstRow.transpose = 1 ∧ secondRow * secondRow.transpose = 1 := by
  constructor
  all_goals
    ext i j
    fin_cases i
    fin_cases j
    norm_num [firstRow, secondRow, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- At equal zero products the two full-row-rank factors need not be related by left scaling. -/
theorem row_factor_counterexample :
    (0 : Matrix (Fin 1) (Fin 1) ℂ) * firstRow = (0 : Matrix (Fin 1) (Fin 1) ℂ) * secondRow ∧
    firstRow * firstRow.transpose = 1 ∧ secondRow * secondRow.transpose = 1 ∧
    ¬ ∃ scaling : Matrix (Fin 1) (Fin 1) ℂ, secondRow = scaling * firstRow := by
  obtain ⟨h₁, h₂⟩ := standard_rows_right_inverse
  refine ⟨by simp, h₁, h₂, ?_⟩
  rintro ⟨scaling, h⟩
  have entry := congrArg (fun A : Matrix (Fin 1) (Fin 2) ℂ => A 0 1) h
  norm_num [firstRow, secondRow, Matrix.mul_apply] at entry

end Qatlib.Papers.PerezCan09.MainResults.TorusWitness
