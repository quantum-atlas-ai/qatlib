/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SourceDynamics
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Reduced DB-QITE state update

[GluzaEtAl2024ImagDBrak], Lemma 14 and Eq. (166), in the
[versioned preprint](https://arxiv.org/abs/2412.04554v2).
The phase of a normalized pure-state projector yields an exact characteristic-function
formula for one DB-QITE step in a Hamiltonian eigenbasis. Conjugating the reference
projector also connects the recursive unitary word to the reduced state update.
These identities provide the state model for the cooling and fidelity estimates.
-/

public section

namespace Qatlib.Papers.ImagDBrak24

open Matrix NormedSpace
open Qatlib.Papers.ImagDBrak24.MainResults
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponentiating a scalar multiple of the projector onto a unit vector applies the
scalar exponential on that line and the identity on its orthogonal complement. -/
private theorem exp_smul_pure_state (ψ : ι → ℂ) (hψ : IsState ψ) (c : ℂ) :
    exp (c • pureState ψ) = 1 + (Complex.exp c - 1) • pureState ψ := by
  have hp (n : ℕ) : pureState ψ ^ (n + 1) = pureState ψ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pureState_mul_self hψ]
  let a (n : ℕ) : ℂ := ((Nat.factorial (n + 1) : ℂ)⁻¹) • c ^ (n + 1)
  have hc := expSeries_summable' (𝕂 := ℂ) c
  have ha : Summable a := by
    exact hc.comp_injective Nat.succ_injective
  have htail : ∑' n, a n = Complex.exp c - 1 := by
    rw [Complex.exp_eq_exp_ℂ, exp_eq_tsum ℂ]
    change (∑' n, a n) = (∑' n, ((Nat.factorial n : ℂ)⁻¹) • c ^ n) - 1
    rw [hc.tsum_eq_zero_add]
    simp [a]
  have hmat := expSeries_summable' (𝕂 := ℂ) (c • pureState ψ)
  rw [exp_eq_tsum ℂ]
  change (∑' n, ((Nat.factorial n : ℂ)⁻¹) • (c • pureState ψ) ^ n) = _
  refine hmat.tsum_eq_zero_add.trans ?_
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  simp_rw [smul_pow, hp, smul_smul]
  congr 1
  calc
    _ = (∑' n, a n) • pureState ψ := ha.tsum_smul_const _
    _ = _ := by rw [htail]

/-- In the Hamiltonian eigenbasis, evolution multiplies each coordinate by its
spectral phase. -/
theorem diagonal_unitary_evolve_mul_vec (lam : ι → ℝ) (t : ℝ) (ψ : ι → ℂ) (i : ι) :
    (unitaryEvolve (diagHam lam) t *ᵥ ψ) i =
      Complex.exp ((t : ℂ) * (Complex.I * (lam i : ℂ))) * ψ i := by
  rw [unitaryEvolve, diagHam, ← diagonal_smul, exp_diagonal, Pi.exp_def, mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ, mul_assoc]

/-- The reduced DB-QITE update is the input state plus a scalar multiple of its
forward Hamiltonian evolution. The scalar uses the characteristic function at the
negative square root of the step size, as in Eq. (126). -/
theorem dbqite_next_eq_characteristic_update (lam : ι → ℝ) (s : ℝ)
    (ψ : ι → ℂ) (hψ : IsState ψ) :
    dbqiteNext lam s ψ = ψ + ((Complex.exp ((Real.sqrt s : ℂ) * Complex.I) - 1) *
      charFun lam ψ (-Real.sqrt s)) • (unitaryEvolve (diagHam lam) (Real.sqrt s) *ᵥ ψ) := by
  unfold dbqiteNext charFun
  rw [show unitaryEvolve (pureState ψ) (Real.sqrt s) = _ from exp_smul_pure_state ψ hψ _,
    add_mulVec, one_mulVec, smul_mulVec, pureState_mulVec, mulVec_add]
  simp only [mulVec_smul, smul_smul]
  congr 1
  ext i
  rw [diagonal_unitary_evolve_mul_vec, diagonal_unitary_evolve_mul_vec, ← mul_assoc,
    ← Complex.exp_add]
  simp

/-- Applying the unitary recursion of Eq. (166) to its reference vector gives the
reduced update of Eq. (124) on the prepared state. -/
theorem dbqite_unitary_step_mul_vec (lam : ι → ℝ) (x₀ : ι → ℂ) (s : ℝ)
    (U : Matrix ι ι ℂ) (hU : IsUnitary U) :
    dbqiteUnitaryStep lam x₀ s U *ᵥ x₀ = dbqiteNext lam s (U *ᵥ x₀) := by
  have hproj : U * pureState x₀ * Uᴴ = pureState (U *ᵥ x₀) := by
    change U * vecMulVec x₀ (star x₀) * Uᴴ = vecMulVec (U *ᵥ x₀) (star (U *ᵥ x₀))
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hU.2, hU.1⟩, rfl⟩
  have hphase : U * unitaryEvolve (pureState x₀) (Real.sqrt s) * Uᴴ =
      unitaryEvolve (pureState (U *ᵥ x₀)) (Real.sqrt s) := by
    unfold unitaryEvolve
    let c : ℂ := (Real.sqrt s : ℂ) * Complex.I
    calc
      U * exp (c • pureState x₀) * Uᴴ = exp (U * (c • pureState x₀) * Uᴴ) := by
        rw [← inv_eq_left_inv hU.1, Matrix.exp_conj U _ hunit]
      _ = exp (c • pureState (U *ᵥ x₀)) := by rw [mul_smul_comm, smul_mul_assoc, hproj]
  unfold dbqiteUnitaryStep dbqiteNext
  rw [mul_assoc (unitaryEvolve (diagHam lam) _) U, mul_assoc _ (U * _), hphase]
  simp only [← mulVec_mulVec]

end Qatlib.Papers.ImagDBrak24
