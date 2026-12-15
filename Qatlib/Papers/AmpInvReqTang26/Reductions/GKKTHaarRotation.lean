/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarBorn
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.Theorem13CorrectedHami
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Rotations of the actual Haar basis law

The normalized Haar measure on a finite unitary group is also right
invariant: right translation gives another left-invariant measure with
the same mass. This gives spherical rotation invariance for the
unweighted column of the inverse measurement gate. It also reduces
any fixed-direction moment to an actual matrix-entry moment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_isHaarMeasure
  haarUnitaryGroup_univ)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance rotationMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance rotationMatrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Translating the normalized unitary Haar law on the right preserves it. -/
theorem gkkt_haar_measure_right_invariant :
    (haarUnitaryGroup I).IsMulRightInvariant := by
  let μ := haarUnitaryGroup I
  let : μ.IsHaarMeasure := haarUnitaryGroup_isHaarMeasure I
  constructor
  intro U
  let ν := Measure.map (· * U) μ
  have hmeas : Measurable (fun V : Matrix.unitaryGroup I ℂ => V * U) := by fun_prop
  have hν : ν Set.univ = 1 := by
    change Measure.map (· * U) μ Set.univ = 1
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, haarUnitaryGroup_univ]
  let : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  let : ν.IsMulLeftInvariant := by
    change (Measure.map (· * U) μ).IsMulLeftInvariant
    infer_instance
  have hscale := isMulInvariant_eq_smul_of_compactSpace ν μ
  have huniv := congrArg (fun m : Measure (Matrix.unitaryGroup I ℂ) => m Set.univ) hscale
  have hc : (haarScalarFactor ν μ : ℝ≥0∞) = 1 := by
    rw [Measure.smul_apply] at huniv
    change ν Set.univ = (haarScalarFactor ν μ : ℝ≥0∞) * μ Set.univ at huniv
    have hμ : μ Set.univ = 1 := haarUnitaryGroup_univ I
    rw [hν, hμ, mul_one] at huniv
    exact huniv.symm
  change ν = μ
  have hfactor : haarScalarFactor ν μ = 1 := by exact_mod_cast hc
  simpa only [hfactor, one_smul] using hscale

/-- A retained basis vector is the corresponding ket acted on by the adjoint measurement gate. -/
theorem gkkt_basis_vector_eq_gate (V : Matrix.unitaryGroup I ℂ) (k : I) :
    gkktHaarBasisVector V k = ApplyGate (V : Matrix I I ℂ)ᴴ (Ket k) := by
  funext j
  exact (applyGate_eq_mulVec_ket (V : Matrix I I ℂ)ᴴ k j).symm

/-- Right multiplying the measurement gate rotates all retained basis vectors by the adjoint. -/
theorem gkkt_haar_basis_right (V U : Matrix.unitaryGroup I ℂ) (k : I) :
    gkktHaarBasisVector (V * U) k =
      ApplyGate (U : Matrix I I ℂ)ᴴ (gkktHaarBasisVector V k) := by
  rw [gkkt_basis_vector_eq_gate, gkkt_basis_vector_eq_gate V]
  change ApplyGate ((V : Matrix I I ℂ) * (U : Matrix I I ℂ))ᴴ (Ket k) = _
  rw [Matrix.conjTranspose_mul, applyGate_mul]

/-- The unweighted Haar vector law is invariant under every known unitary rotation. -/
theorem gkkt_haar_vector_rotation (U : Matrix.unitaryGroup I ℂ) (k : I) :
    Measure.map (ApplyGate (U : Matrix I I ℂ)ᴴ) (gkktHaarVectorLaw k) =
      gkktHaarVectorLaw k := by
  let μ := haarUnitaryGroup I
  let : μ.IsMulRightInvariant := gkkt_haar_measure_right_invariant
  have hgate : Measurable (ApplyGate (U : Matrix I I ℂ)ᴴ) := by
    apply Measurable.of_eval
    intro j
    unfold ApplyGate Matrix.mulVec dotProduct
    exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).measurable
  rw [gkktHaarVectorLaw, Measure.map_map hgate (gkkt_haar_basis_vector_measurable k)]
  have heq : ApplyGate (U : Matrix I I ℂ)ᴴ ∘ (fun V => gkktHaarBasisVector V k) =
      (fun V => gkktHaarBasisVector V k) ∘ fun V => V * U := by
    funext V
    exact (gkkt_haar_basis_right V U k).symm
  rw [heq, ← Measure.map_map (gkkt_haar_basis_vector_measurable k) (by fun_prop),
    map_mul_right_eq_self]

/-- A unit input can be sent from a ket by a known unitary. The Haar distribution of
its actual measured output coordinate thus has the same tested law as the corresponding
matrix entry. -/
theorem gkkt_haar_direction_test (z : QState I) (hz : Normalized z) (k l : I)
    (f : ℂ → ℝ≥0∞) :
    (∫⁻ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ) z k) ∂haarUnitaryGroup I) =
     ∫⁻ V : Matrix.unitaryGroup I ℂ, f ((V : Matrix I I ℂ) k l) ∂haarUnitaryGroup I := by
  let : (haarUnitaryGroup I).IsMulRightInvariant := gkkt_haar_measure_right_invariant
  obtain ⟨U, hU, hcol⟩ :=
    Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn l z hz
  let U' : Matrix.unitaryGroup I ℂ := ⟨U, hU⟩
  have hstate : ApplyGate U (Ket l) = z := by
    funext j
    exact (applyGate_eq_mulVec_ket U l j).trans (hcol j)
  calc
    _ = ∫⁻ V : Matrix.unitaryGroup I ℂ,
        f (((V * U' : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k l) ∂haarUnitaryGroup I := by
      apply lintegral_congr
      intro V
      change f (ApplyGate (V : Matrix I I ℂ) z k) =
        f (((V : Matrix I I ℂ) * U) k l)
      rw [← applyGate_eq_mulVec_ket ((V : Matrix I I ℂ) * U) l k, applyGate_mul, hstate]
    _ = _ := lintegral_mul_right_eq_self (fun V : Matrix.unitaryGroup I ℂ =>
      f ((V : Matrix I I ℂ) k l)) U'

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
