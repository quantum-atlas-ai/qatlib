/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy bounds for lattice field cutoffs

The lattice scalar-field form is the sum of the kinetic energy in the momentum law and the
gradient and quartic potential energies in the field law. The lattice spacing gives the
finite-difference denominator and the cell volume. The form domain supplies integrability of
the terms used in the expectation. The two laws can be the respective Born laws of a state.

Completing a square gives a lower bound for the potential even with negative bare mass squared.
The resulting energy estimate bounds the second moments of both readouts and the probability of
any coordinate exceeding its cutoff in either readout. The two readouts have separate laws.
-/

@[expose] public section

namespace Qatlib.Foundations.CanonicalField

open MeasureTheory
open scoped BigOperators ENNReal

/-- Parameters of a finite lattice of scalar fields. Each bond contributes one squared finite
difference. The bare mass squared can be negative. -/
structure LatticeEnergy (ι : Type*) where
  dimension : ℕ
  spacing : ℝ
  bareMassSq : ℝ
  coupling : ℝ
  bonds : Finset (ι × ι)

variable {ι F P : Type*} [MeasurableSpace F] [MeasurableSpace P]

/-- The physical volume of one cell. -/
def LatticeEnergy.cellVolume (L : LatticeEnergy ι) : ℝ := L.spacing ^ L.dimension

/-- The local mass and quartic interaction energy density. -/
noncomputable def LatticeEnergy.potential (L : LatticeEnergy ι) (x : ℝ) : ℝ :=
  (L.bareMassSq / 2) * x ^ 2 + (L.coupling / 24) * x ^ 4

/-- The nonnegative gradient energy density from the lattice bonds. -/
noncomputable def LatticeEnergy.gradientDensity (L : LatticeEnergy ι) (x : ι → ℝ) : ℝ :=
  ∑ b ∈ L.bonds, ((x b.1 - x b.2) / L.spacing) ^ 2 / 2

/-- The field part of the energy density, containing both the gradient and the potential. -/
noncomputable def LatticeEnergy.fieldDensity [Fintype ι] (L : LatticeEnergy ι) (x : ι → ℝ) : ℝ :=
  (∑ i, L.potential (x i)) + L.gradientDensity x

/-- The momentum part of the energy density. -/
noncomputable def kineticDensity [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (1 / 2 : ℝ) * (x i) ^ 2

/-- The second moment of one coordinate under its readout law. -/
noncomputable def coordinateMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : Ω → ι → ℝ) (i : ι) : ℝ :=
  ∫ x, (q x i) ^ 2 ∂μ

/-- The Hamiltonian form is evaluated on separate field and momentum laws without assigning a
simultaneous law to the two readouts. -/
noncomputable def LatticeEnergy.energy [Fintype ι] (L : LatticeEnergy ι) (μ : Measure F)
    (ν : Measure P) (φ : F → ι → ℝ) (π : P → ι → ℝ) : ℝ :=
  L.cellVolume * ((∫ x, L.fieldDensity (φ x) ∂μ) + (∫ x, kineticDensity (π x) ∂ν))

/-- The integrability domain of the form and the coordinate second moments. A zero quartic
coupling does not impose a fourth-moment requirement. -/
structure LatticeEnergy.InFormDomain [Fintype ι] (L : LatticeEnergy ι)
    (μ : Measure F) (ν : Measure P) (φ : F → ι → ℝ) (π : P → ι → ℝ) : Prop where
  fieldDensity : Integrable (fun x => L.fieldDensity (φ x)) μ
  fieldMoment : ∀ i, Integrable (fun x => (φ x i) ^ 2) μ
  momentumMoment : ∀ i, Integrable (fun x => (π x i) ^ 2) ν

/-- Completing the quartic square gives a quadratic lower bound after a constant shift. -/
theorem quartic_quadratic_lower_bound (a b δ x : ℝ) (hb : 0 < b) :
    δ * x ^ 2 ≤ a * x ^ 2 + b * x ^ 4 + (a - δ) ^ 2 / (4 * b) := by
  have heq : b * (x ^ 2 + (a - δ) / (2 * b)) ^ 2 =
      a * x ^ 2 + b * x ^ 4 + (a - δ) ^ 2 / (4 * b) - δ * x ^ 2 := by
    field_simp [ne_of_gt hb]
    ring
  exact sub_nonneg.mp (heq ▸ mul_nonneg hb.le (sq_nonneg _))

/-- The energy shift per site from retaining a positive quadratic coefficient `δ` in a
potential with positive quartic coupling. -/
noncomputable def LatticeEnergy.quarticShift (L : LatticeEnergy ι) (δ : ℝ) : ℝ :=
  (L.bareMassSq / 2 - δ) ^ 2 / (4 * (L.coupling / 24))

variable [Fintype ι]

/-- The total energy bound per cell, including the energy-density shift over all lattice
sites. The shift in total energy is multiplied by the physical lattice volume. -/
noncomputable def LatticeEnergy.shiftedBudget (L : LatticeEnergy ι) (E shift : ℝ) : ℝ :=
  E / L.cellVolume + (Fintype.card ι : ℝ) * shift

/-- The field energy density with its full lattice shift dominates any local quadratic term. -/
private theorem field_quadratic_le (L : LatticeEnergy ι) {δ shift : ℝ} (hδ : 0 ≤ δ)
    (hpot : ∀ x, δ * x ^ 2 ≤ L.potential x + shift) (x : ι → ℝ) (i : ι) :
    δ * (x i) ^ 2 ≤ L.fieldDensity x + (Fintype.card ι : ℝ) * shift := by
  have hpos (j : ι) : 0 ≤ L.potential (x j) + shift :=
    (mul_nonneg hδ (sq_nonneg _)).trans (hpot (x j))
  have hg : 0 ≤ L.gradientDensity x := by
    unfold LatticeEnergy.gradientDensity
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  calc
    δ * (x i) ^ 2 ≤ L.potential (x i) + shift := hpot (x i)
    _ ≤ ∑ j, (L.potential (x j) + shift) :=
      Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
    _ ≤ _ := by
      simp only [LatticeEnergy.fieldDensity, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      linarith

/-- A lower quadratic bound on the potential yields local second-moment bounds for both laws. -/
theorem moments_le_of_potential_bound (L : LatticeEnergy ι) (μ : Measure F) (ν : Measure P)
    [IsProbabilityMeasure μ] (φ : F → ι → ℝ) (π : P → ι → ℝ)
    (hdom : L.InFormDomain μ ν φ π) (ha : 0 < L.spacing) {E δ shift : ℝ} (hδ : 0 < δ)
    (hpot : ∀ x, δ * x ^ 2 ≤ L.potential x + shift) (hE : L.energy μ ν φ π ≤ E) (i : ι) :
    coordinateMoment μ φ i ≤ L.shiftedBudget E shift / δ ∧
      coordinateMoment ν π i ≤ 2 * L.shiftedBudget E shift := by
  have hv : 0 < L.cellVolume := pow_pos ha _
  have he' : (∫ x, L.fieldDensity (φ x) ∂μ) + (∫ x, kineticDensity (π x) ∂ν) ≤
      E / L.cellVolume :=
    (le_div_iff₀ hv).2 (by simpa only [LatticeEnergy.energy, mul_comm L.cellVolume] using hE)
  have hf := integral_mono ((hdom.fieldMoment i).const_mul δ)
    (hdom.fieldDensity.add (integrable_const ((Fintype.card ι : ℝ) * shift)))
    (fun z => field_quadratic_le L hδ.le hpot (φ z) i)
  rw [integral_const_mul, integral_add' hdom.fieldDensity (integrable_const _), integral_const,
    probReal_univ, one_smul] at hf
  have hk : Integrable (fun x => kineticDensity (π x)) ν :=
    integrable_finsetSum _ (fun j _ => (hdom.momentumMoment j).const_mul _)
  have hp := integral_mono ((hdom.momentumMoment i).const_mul (1 / 2 : ℝ)) hk (fun z =>
    Finset.single_le_sum (fun j _ =>
      mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (sq_nonneg (π z j))) (Finset.mem_univ i))
  rw [integral_const_mul] at hp
  have hfn : 0 ≤ ∫ x, (φ x i) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hpn : 0 ≤ ∫ x, (π x i) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hf' := (mul_nonneg hδ.le hfn).trans hf
  have hp' := (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) hpn).trans hp
  constructor
  · apply (le_div_iff₀ hδ).2
    unfold coordinateMoment LatticeEnergy.shiftedBudget
    linarith
  · unfold coordinateMoment LatticeEnergy.shiftedBudget
    linarith

/-- A positive bare mass squared and a nonnegative coupling require no energy shift. -/
theorem positive_mass_moments (L : LatticeEnergy ι) (μ : Measure F) (ν : Measure P)
    [IsProbabilityMeasure μ] (φ : F → ι → ℝ) (π : P → ι → ℝ)
    (hdom : L.InFormDomain μ ν φ π) (ha : 0 < L.spacing) (hm : 0 < L.bareMassSq)
    (hg : 0 ≤ L.coupling) {E : ℝ} (hE : L.energy μ ν φ π ≤ E) (i : ι) :
    coordinateMoment μ φ i ≤ (E / L.cellVolume) / (L.bareMassSq / 2) ∧
      coordinateMoment ν π i ≤ 2 * (E / L.cellVolume) := by
  have hpot (x : ℝ) : (L.bareMassSq / 2) * x ^ 2 ≤ L.potential x + 0 := by
    unfold LatticeEnergy.potential
    have hh : 0 ≤ (L.coupling / 24) * x ^ 4 := mul_nonneg (div_nonneg hg (by norm_num))
      (by positivity)
    linarith
  simpa only [LatticeEnergy.shiftedBudget, mul_zero, add_zero] using
    moments_le_of_potential_bound L μ ν φ π hdom ha (div_pos hm (by norm_num)) hpot hE i

/-- A positive quartic coupling controls the local moments for either sign of the bare mass
squared. The caller may choose the positive quadratic coefficient used for the cutoff. -/
theorem quartic_mass_moments (L : LatticeEnergy ι) (μ : Measure F) (ν : Measure P)
    [IsProbabilityMeasure μ] (φ : F → ι → ℝ) (π : P → ι → ℝ)
    (hdom : L.InFormDomain μ ν φ π) (ha : 0 < L.spacing) (hg : 0 < L.coupling)
    {E δ : ℝ} (hδ : 0 < δ) (hE : L.energy μ ν φ π ≤ E) (i : ι) :
    coordinateMoment μ φ i ≤ L.shiftedBudget E (L.quarticShift δ) / δ ∧
      coordinateMoment ν π i ≤ 2 * L.shiftedBudget E (L.quarticShift δ) :=
  moments_le_of_potential_bound L μ ν φ π hdom ha hδ (fun x =>
    quartic_quadratic_lower_bound _ _ _ x (div_pos hg (by norm_num))) hE i

/-- The event that at least one coordinate reaches its absolute-value cutoff. -/
def cutoffEvent {Ω : Type*} (q : Ω → ι → ℝ) (r : ι → ℝ) : Set Ω :=
  ⋃ i, {x | r i ≤ |q x i|}

/-- Chebyshev's second-moment bound and a union bound control the full coordinate cutoff event.
The coordinate bounds need no independence. -/
theorem cutoff_probability_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : Ω → ι → ℝ) (r B : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hi : ∀ i, Integrable (fun x => (q x i) ^ 2) μ)
    (hB : ∀ i, coordinateMoment μ q i ≤ B i) :
    μ (cutoffEvent q r) ≤ ∑ i, ENNReal.ofReal (B i / (r i) ^ 2) := by
  have hm := measure_iUnion_le (μ := μ) (fun i => {x | r i ≤ |q x i|})
  rw [tsum_fintype] at hm
  refine hm.trans (Finset.sum_le_sum fun i _ => ?_)
  let v := fun x => ENNReal.ofReal ((q x i) ^ 2)
  have hp : 0 < (r i) ^ 2 := pow_pos (hr i) _
  have hs : {x | r i ≤ |q x i|} = {x | ENNReal.ofReal ((r i) ^ 2) ≤ v x} := by
    ext x
    change r i ≤ |q x i| ↔ ENNReal.ofReal ((r i) ^ 2) ≤ ENNReal.ofReal ((q x i) ^ 2)
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    rw [← sq_abs (q x i)]
    exact (sq_le_sq₀ (hr i).le (abs_nonneg _)).symm
  have hl : (∫⁻ x, v x ∂μ) = ENNReal.ofReal (coordinateMoment μ q i) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  rw [hs]
  calc
    μ {x | ENNReal.ofReal ((r i) ^ 2) ≤ v x} ≤
        (∫⁻ x, v x ∂μ) / ENNReal.ofReal ((r i) ^ 2) :=
      meas_ge_le_lintegral_div (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (coordinateMoment μ q i / (r i) ^ 2) := by
      rw [hl, ENNReal.ofReal_div_of_pos hp]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB i) hp.le)

/-- A common energy bound gives a sum of failure budgets for the field and momentum cutoff
events, evaluated in their respective laws. -/
theorem quartic_cutoff_budget (L : LatticeEnergy ι) (μ : Measure F) (ν : Measure P)
    [IsProbabilityMeasure μ] (φ : F → ι → ℝ) (π : P → ι → ℝ)
    (hdom : L.InFormDomain μ ν φ π) (ha : 0 < L.spacing) (hg : 0 < L.coupling)
    {E δ : ℝ} (hδ : 0 < δ) (hE : L.energy μ ν φ π ≤ E) (rφ rπ : ι → ℝ)
    (hrφ : ∀ i, 0 < rφ i) (hrπ : ∀ i, 0 < rπ i) :
    μ (cutoffEvent φ rφ) + ν (cutoffEvent π rπ) ≤
      (∑ i, ENNReal.ofReal (L.shiftedBudget E (L.quarticShift δ) / δ / (rφ i) ^ 2)) +
      ∑ i, ENNReal.ofReal (2 * L.shiftedBudget E (L.quarticShift δ) / (rπ i) ^ 2) := by
  have hm i := quartic_mass_moments L μ ν φ π hdom ha hg hδ hE i
  exact add_le_add (cutoff_probability_le μ φ rφ _ hrφ hdom.fieldMoment (fun i => (hm i).1))
    (cutoff_probability_le ν π rπ _ hrπ hdom.momentumMoment (fun i => (hm i).2))

end Qatlib.Foundations.CanonicalField
