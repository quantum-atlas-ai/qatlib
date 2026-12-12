/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QuantumSVM13.TraceReadout.TraceEstimation

/-!
# Norm-tagged preparation and cluster-mean projection

[SupervisedML13], pages 3–4, Eq. (1). The norm-controlled evolution puts the
sine of the scaled norm in the accepted flag. The joint state and the
projection direction both have their source branch weights. The common
factor of the query/sample preparation is kept in the squared Born weight.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.SupervisedML13.NormTagCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QuantumSVM13.TraceReadout

/-- The qubit flag starts at zero, while the sample label carries an arbitrary coherent
coefficient, including the query and sample coefficients of Eq. (1). -/
def tagInput {m : ℕ} (w : Fin m → ℂ) : QState (Fin 2 × Fin m) :=
  fun p => if p.1 = 0 then w p.2 else 0

/-- The simulated Hamiltonian evolves each sample-label sector by its own Pauli-X rotation.
The accepted flag therefore multiplies its input by the exact sine coefficient. -/
theorem norm_tag_evolution {m : ℕ} (radius : Fin m → ℝ) (w : Fin m → ℂ) (t : ℝ)
    (i : Fin 2) (j : Fin m) :
    ApplyGate (HamiltonianEvolution (traceHamiltonian radius) t) (tagInput w) (i, j) =
      (if i = 0 then (Real.cos (|radius j| * t) : ℂ)
        else -(Complex.I * (Real.sin (|radius j| * t) : ℂ))) * w j := by
  rw [traceEvolution_matrix, ApplyGate, blockDiagonal_mulVec_apply]
  fin_cases i <;> simp [tagInput, pauliX, Matrix.one_apply]

/-- The two-stage preparation apart from the recorded data norms. The distinguished label
selects the query, while the other labels furnish an equally weighted sample superposition. -/
def jointData {M N : ℕ} (u : Fin N → ℝ) (v : Fin M → Fin N → ℝ) :
    Option (Fin M) × Fin N → ℝ :=
  fun (j, x) => (Real.sqrt 2)⁻¹ *
    (match j with
     | none => u x
     | some j => (Real.sqrt M)⁻¹ * v j x)

/-- The norm-weighted direction on the label register used in the projection. -/
def normDirection {M : ℕ} (queryNorm : ℝ) (sampleNorm : Fin M → ℝ) (Z : ℝ) :
    Option (Fin M) → ℝ
  | none => queryNorm / Real.sqrt Z
  | some j => -((Real.sqrt M)⁻¹ * sampleNorm j) / Real.sqrt Z

/-- Applying the rank-one label projection and keeping its accepted system amplitude. -/
def projected {M N : ℕ} (ϕ : Option (Fin M) → ℝ)
    (ψ : Option (Fin M) × Fin N → ℝ) (x : Fin N) : ℝ :=
  ∑ j, ϕ j * ψ (j, x)

/-- Multiplying the two source sample coefficients produces the arithmetic mean rather than
an unweighted sum. The query and sample branches retain their common factor. -/
theorem projection_amplitude {M N : ℕ} (u : Fin N → ℝ) (v : Fin M → Fin N → ℝ)
    (q : ℝ) (s : Fin M → ℝ) (Z : ℝ) (hM : 0 < M) (x : Fin N) :
    projected (normDirection q s Z) (jointData u v) x =
      ((Real.sqrt 2)⁻¹ / Real.sqrt Z) *
        (q * u x - (M : ℝ)⁻¹ * ∑ j, s j * v j x) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have h : (Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (M : ℝ))⁻¹ = (M : ℝ)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hM'.le]
  unfold projected
  rw [Fintype.sum_option]
  simp only [normDirection, jointData]
  have hterm (j : Fin M) :
      -((Real.sqrt M)⁻¹ * s j) / Real.sqrt Z * ((Real.sqrt 2)⁻¹ * ((Real.sqrt M)⁻¹ * v j x)) =
        -(((Real.sqrt 2)⁻¹ / Real.sqrt Z) * (M : ℝ)⁻¹) * (s j * v j x) := by
    rw [← h]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- The accepted projection weight of the two normalized branches is their mean-distance
square scaled by 1/(2Z). The factor two comes from the equal-weight coherent input. -/
theorem projection_born_distance {M N : ℕ} (u : Fin N → ℝ) (v : Fin M → Fin N → ℝ)
    (q : ℝ) (s : Fin M → ℝ) (Z : ℝ) (hZ : 0 ≤ Z) (hM : 0 < M) :
    (∑ x, (projected (normDirection q s Z) (jointData u v) x) ^ 2) =
      (2 * Z)⁻¹ * ∑ x, (q * u x - (M : ℝ)⁻¹ * ∑ j, s j * v j x) ^ 2 := by
  simp_rw [projection_amplitude _ _ _ _ _ hM, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hZ]
  rw [div_eq_mul_inv, ← mul_inv]

end Qatlib.Papers.SupervisedML13.NormTagCircuit
