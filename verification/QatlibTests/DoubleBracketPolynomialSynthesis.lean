/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DoubleBracket25.MainResults.PolynomialSynthesis

/-!
# Double-bracket polynomial synthesis on a two-level Hamiltonian

An off-diagonal Hamiltonian moves the initial basis state to the other basis state.
Its variance is positive at both inputs to the quadratic recursion. A nonreal root
and an imaginary leading coefficient also exercise the two distinct phase effects.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Papers.DoubleBracket25.MainResults
open Qatlib.Papers.DoubleBracket25.MainResults

namespace QatlibTests.DoubleBracketPolynomialSynthesis

/-- The Hamiltonian swaps the two basis states. -/
private def H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The first and second basis states, selected by the Boolean argument. -/
private def basisState (b : Bool) : Fin 2 → ℂ :=
  if b then ![0, 1] else ![1, 0]

/-- The swap Hamiltonian is Hermitian. -/
private theorem hermitian : H.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]

/-- Both basis states have squared norm one. -/
private theorem normalized (b : Bool) : vecInner (basisState b) (basisState b) = 1 := by
  cases b <;> simp [basisState, vecInner, Fin.sum_univ_two]

/-- The swap takes each basis state to the other one. -/
private theorem swap (b : Bool) : H *ᵥ basisState b = basisState (!b) := by
  funext i
  cases b <;> fin_cases i <;> simp [H, basisState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The expectation of the swap vanishes on either basis state. -/
private theorem mean (b : Bool) : energy H (basisState b) = 0 := by
  rw [energy, swap]
  cases b <;> simp [basisState, vecInner, Fin.sum_univ_two]

/-- Each basis state has unit variance under the swap. -/
private theorem variance (b : Bool) : energyVariance H (basisState b) = 1 := by
  rw [energyVariance, ← mulVec_mulVec, swap, swap, Bool.not_not, normalized, mean]
  norm_num

/-- Euclidean normalization fixes each basis state. -/
private theorem normalize_basis (b : Bool) : normalizeState (basisState b) = basisState b := by
  simp [normalizeState, vecNorm, normalized]

/-- The real-shift synthesis for root zero gives a unitary that prepares the second basis state. -/
example :
    let U := bracketExp (-(1 / Real.sqrt 1) * Real.arccos (0 / Real.sqrt (1 + 0 ^ 2)))
      (pureDM (basisState false)) H
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U *ᵥ basisState false = basisState true := by
  have hV : 0 < energyVariance H (basisState false) := by rw [variance]; norm_num
  simpa [mean, variance, sub_mulVec, swap, normalize_basis] using
    real_shift_unitary_synthesis H hermitian (basisState false) (normalized false) hV 0

/-- The complex-root step uses the prescribed angles for the imaginary root. -/
example :
    qspStep H (thetaOf 0 Complex.I) (sOf 0 1 Complex.I) (basisState false) =
      normalizeState (basisState true - Complex.I • basisState false) := by
  have hV : 0 < energyVariance H (basisState false) := by rw [variance]; norm_num
  simpa [mean, variance, sub_mulVec, smul_mulVec, swap] using
    complex_shift_synthesis H hermitian (basisState false) (normalized false) hV Complex.I

/-- Both steps for the polynomial with two zero roots use the same phase angle. -/
private def angles (_ : ℕ) : ℝ := thetaOf 0 0

/-- Both steps use the duration at zero mean and unit variance. -/
private def durations (_ : ℕ) : ℝ := sOf 0 1 0

/-- The first step reaches the second basis state and supplies the next nondegenerate input. -/
private theorem first :
    qspIter H angles durations (basisState false) 1 = basisState true := by
  have hV : 0 < energyVariance H (basisState false) := by rw [variance]; norm_num
  simpa [qspIter, angles, durations, mean, variance, sub_mulVec, swap, normalize_basis]
    using complex_shift_synthesis H hermitian (basisState false) (normalized false) hV 0

/-- Both input states in the quadratic recursion have mean zero and variance one. -/
private theorem moments (k : ℕ) (hk : k < 2) :
    energy H (qspIter H angles durations (basisState false) k) = 0 ∧
      energyVariance H (qspIter H angles durations (basisState false) k) = 1 := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨mean false, variance false⟩
  · rw [first]
    exact ⟨mean true, variance true⟩

/-- The two-step evolution stays normalized. -/
example : vecInner (qspIter H angles durations (basisState false) 2)
    (qspIter H angles durations (basisState false) 2) = 1 :=
  qsp_iter_normalized H hermitian angles durations (basisState false) (normalized false) 2

/-- The monic quadratic applies the swap twice and returns the first basis state. -/
example : qspIter H angles durations (basisState false) 2 = basisState false := by
  have hv (k : ℕ) (hk : k < 2) : 0 < energyVariance H
      (qspIter H angles durations (basisState false) k) := by
    rw [(moments k hk).2]
    norm_num
  have hm := qsp_iter_monic_synthesis H hermitian angles durations (basisState false)
    (normalized false) (fun _ => 0) 2 hv
    (fun k hk => by simp [angles, (moments k hk).1])
    (fun k hk => by simp [durations, (moments k hk).1, (moments k hk).2])
  simpa [polyProd, ← mulVec_mulVec, swap, normalize_basis] using hm

/-- For the polynomial with leading coefficient i, the normalized action agrees up to phase. -/
example : ∃ phase : ℂ, ‖phase‖ = 1 ∧
    normalizeState (polyEval H Complex.I 2 (fun _ => 0) *ᵥ basisState false) =
      phase • qspIter H angles durations (basisState false) 2 := by
  exact qsp_iter_polynomial_synthesis H hermitian angles durations (basisState false)
    (normalized false) (fun _ => 0) 2
    (fun k hk => by rw [(moments k hk).2]; norm_num)
    (fun k hk => by simp [angles, (moments k hk).1])
    (fun k hk => by simp [durations, (moments k hk).1, (moments k hk).2]) Complex.I Complex.I_ne_zero

#print axioms real_shift_unitary_synthesis
#print axioms complex_shift_synthesis
#print axioms qsp_iter_normalized
#print axioms qsp_iter_monic_synthesis
#print axioms qsp_iter_polynomial_synthesis

end QatlibTests.DoubleBracketPolynomialSynthesis
