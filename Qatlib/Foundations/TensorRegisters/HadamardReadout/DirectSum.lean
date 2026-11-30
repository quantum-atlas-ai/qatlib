/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hadamard readout of a two-branch state

The Hilbert direct sum of two copies of the target space models a leading qubit in its
computational basis. Its norm is the Euclidean norm of the two branch norms.
The first-qubit Hadamard is a complex linear isometric equivalence on this space.
For unit target vectors, the two squared output branch norms give the Born probabilities.

The construction supplies the interference identities for [BuhrmanSpalek2006], Lemma 5,
and the phase-sensitive conditional readout in [Regev2004], Lemma 4.7.
The model assumes the coherent input is supplied and makes no preparation or sampling cost claim.
-/

set_option autoImplicit false

open scoped ComplexInnerProductSpace

namespace Qatlib.Foundations.TensorRegisters.HadamardReadout

variable {H : Type*} [NormedAddCommGroup H]

/-- The square of the Hadamard coefficient is one half. -/
private theorem hadamard_coefficient_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]

section

variable [InnerProductSpace ℂ H]

/-- The equally weighted coherent state in the orthogonal computational-basis sectors. -/
noncomputable def equalBranches (φ ψ : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • φ, (Real.sqrt 2)⁻¹ • ψ)

/-- The first-qubit Hadamard acts by the scaled sum and difference of the two target branches. -/
noncomputable def hadamard : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  let transform (x : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
    WithLp.toLp 2 (a • (x.fst + x.snd), a • (x.fst - x.snd))
  have ha : a * a = (2 : ℝ)⁻¹ := by
    rw [← pow_two, show a = (Real.sqrt 2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num)]
  have self_inverse (x : WithLp 2 (H × H)) : transform (transform x) = x := by
    apply (WithLp.ofLp_injective 2)
    apply Prod.ext
    · change a • (a • (x.fst + x.snd) + a • (x.fst - x.snd)) = x.fst
      rw [← smul_add, smul_smul, ha, show x.fst + x.snd + (x.fst - x.snd) =
        (2 : ℝ) • x.fst by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num),
        one_smul]
    · change a • (a • (x.fst + x.snd) - a • (x.fst - x.snd)) = x.snd
      rw [← smul_sub, smul_smul, ha, show x.fst + x.snd - (x.fst - x.snd) =
        (2 : ℝ) • x.snd by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num),
        one_smul]
  exact
    { toFun := transform
      invFun := transform
      left_inv := self_inverse
      right_inv := self_inverse
      map_add' := fun x y => by
        apply (WithLp.ofLp_injective 2)
        apply Prod.ext
        · change a • ((x.fst + y.fst) + (x.snd + y.snd)) =
            a • (x.fst + x.snd) + a • (y.fst + y.snd)
          rw [← smul_add]
          abel
        · change a • ((x.fst + y.fst) - (x.snd + y.snd)) =
            a • (x.fst - x.snd) + a • (y.fst - y.snd)
          rw [← smul_add]
          abel
      map_smul' := fun c x => by
        apply (WithLp.ofLp_injective 2)
        apply Prod.ext
        · change a • (c • x.fst + c • x.snd) = c • (a • (x.fst + x.snd))
          rw [← smul_add, smul_comm]
        · change a • (c • x.fst - c • x.snd) = c • (a • (x.fst - x.snd))
          rw [← smul_sub, smul_comm]
      norm_map' := fun x => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖transform x‖ ^ 2 = ‖x‖ ^ 2
        simp only [WithLp.prod_norm_sq_eq_of_L2]
        change ‖a • (x.fst + x.snd)‖ ^ 2 + ‖a • (x.fst - x.snd)‖ ^ 2 =
          ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
        have hnorm : ‖a‖ ^ 2 = (2 : ℝ)⁻¹ := by
          rw [Real.norm_eq_abs, sq_abs, pow_two, ha]
        simp only [norm_smul, mul_pow, hnorm, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
        ring }

/-- On an arbitrary joint state, the Hadamard mixes only the computational-basis index. -/
theorem hadamard_apply (x : WithLp 2 (H × H)) :
    hadamard x =
      WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • (x.fst + x.snd), (Real.sqrt 2)⁻¹ • (x.fst - x.snd)) :=
  rfl

/-- The branch vectors of the equal-weight input become the half-sum and half-difference. -/
theorem hadamard_equalBranches (φ ψ : H) :
    hadamard (equalBranches φ ψ) =
      WithLp.toLp 2 ((2 : ℝ)⁻¹ • (φ + ψ), (2 : ℝ)⁻¹ • (φ - ψ)) := by
  have ha : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    simpa only [pow_two] using hadamard_coefficient_sq
  simp only [hadamard_apply, equalBranches, WithLp.toLp_fst, WithLp.toLp_snd,
    ← smul_add, ← smul_sub, smul_smul, ha]

/-- The equal-weight coherent input is a unit vector whenever both supplied vectors are unit. -/
theorem norm_equalBranches (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖equalBranches φ ψ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [equalBranches, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, hφ, hψ, mul_one,
    Real.norm_eq_abs, sq_abs, hadamard_coefficient_sq]
  norm_num

end

/-- Squared norm of the computational-basis branch selected by the ancilla outcome.
For unit states this is the Born probability. -/
noncomputable def branchWeight (x : WithLp 2 (H × H)) (outcome : Bool) : ℝ :=
  ‖if outcome then x.snd else x.fst‖ ^ 2

/-- Projecting onto the chosen qubit sector and retaining the entire register gives the
same Born weight as extracting the target branch in that sector. -/
theorem branchWeight_eq_projected_norm_sq (x : WithLp 2 (H × H)) (outcome : Bool) :
    branchWeight x outcome =
      ‖WithLp.toLp 2 (if outcome then (0, x.snd) else (x.fst, 0))‖ ^ 2 := by
  cases outcome <;> simp [branchWeight]

/-- The Born weights across the two outcomes sum to the squared norm of the joint state. -/
theorem branchWeight_sum (x : WithLp 2 (H × H)) :
    branchWeight x false + branchWeight x true = ‖x‖ ^ 2 := by
  simpa [branchWeight] using (WithLp.prod_norm_sq_eq_of_L2 x).symm

/-- Both outcome weights of a unit state lie in the closed probability interval. -/
theorem branchWeight_mem_Icc (x : WithLp 2 (H × H)) (hx : ‖x‖ = 1) (outcome : Bool) :
    branchWeight x outcome ∈ Set.Icc (0 : ℝ) 1 := by
  have hsum := branchWeight_sum x
  rw [hx, one_pow] at hsum
  have nonneg (b : Bool) : 0 ≤ branchWeight x b := sq_nonneg _
  refine ⟨nonneg outcome, ?_⟩
  rw [← hsum]
  cases outcome
  · exact le_add_of_nonneg_right (nonneg true)
  · exact le_add_of_nonneg_left (nonneg false)

variable [InnerProductSpace ℂ H]

/-- The zero outcome has Born probability (1 + Re ⟪φ, ψ⟫) / 2 on unit inputs. -/
theorem zero_probability (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    branchWeight (hadamard (equalBranches φ ψ)) false = (1 + (⟪φ, ψ⟫).re) / 2 := by
  rw [hadamard_equalBranches]
  change ‖(2 : ℝ)⁻¹ • (φ + ψ)‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_add_sq (𝕜 := ℂ), hφ, hψ, RCLike.re_to_complex]
  norm_num [Real.norm_eq_abs]
  ring

/-- The one outcome has Born probability (1 - Re ⟪φ, ψ⟫) / 2 on unit inputs. -/
theorem one_probability (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    branchWeight (hadamard (equalBranches φ ψ)) true = (1 - (⟪φ, ψ⟫).re) / 2 := by
  rw [hadamard_equalBranches]
  change ‖(2 : ℝ)⁻¹ • (φ - ψ)‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_sub_sq (𝕜 := ℂ), hφ, hψ, RCLike.re_to_complex]
  norm_num [Real.norm_eq_abs]
  ring

/-- The Hadamard readout of two unit vectors gives a normalized binary distribution. -/
theorem probability_sum (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    branchWeight (hadamard (equalBranches φ ψ)) false +
      branchWeight (hadamard (equalBranches φ ψ)) true = 1 := by
  rw [branchWeight_sum, hadamard.norm_map, norm_equalBranches φ ψ hφ hψ, one_pow]

/-- Both Hadamard readout probabilities are in the unit interval for any pair of unit vectors. -/
theorem probability_mem_Icc (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (outcome : Bool) :
    branchWeight (hadamard (equalBranches φ ψ)) outcome ∈ Set.Icc (0 : ℝ) 1 :=
  branchWeight_mem_Icc _ ((hadamard.norm_map _).trans (norm_equalBranches φ ψ hφ hψ)) outcome

/-- A unit-modulus phase on the second branch rotates the overlap before taking its real
part. The phase i therefore changes the one probability to (1 + Im ⟪φ, ψ⟫) / 2. -/
theorem one_probability_phase (φ ψ : H) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    branchWeight (hadamard (equalBranches φ (z • ψ))) true = (1 - (z * ⟪φ, ψ⟫).re) / 2 := by
  have hunit : ‖z • ψ‖ = 1 := by rw [norm_smul, hz, hψ, one_mul]
  rw [one_probability φ (z • ψ) hφ hunit, inner_smul_right]

end Qatlib.Foundations.TensorRegisters.HadamardReadout
