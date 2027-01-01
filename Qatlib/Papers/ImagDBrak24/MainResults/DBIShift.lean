/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBIFidelity

@[expose] public section

/-!
# Independence of the energy origin for QITE-DBI

Adding a real scalar to the spectrum leaves the frozen commutator
unchanged. Consequently, the exact unitaries, states, fidelities
and variances are unchanged at the same duration. This justifies the
choice of zero ground energy before Equation (108) of arXiv:2412.04554v2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBIShift

open Matrix
open Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
open Qatlib.Papers.ImagDBrak24.MainResults.DBIFidelity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Changing the energy origin adds a scalar multiple of the identity. -/
theorem shift_diagonal (lam : ι → ℝ) (a : ℝ) :
    diagHam (fun i => lam i + a) = diagHam lam + (a : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [diagHam, h]

/-- The shifted operator has the same commutator with every matrix. -/
theorem shift_commutator (lam : ι → ℝ) (a : ℝ) (P : Matrix ι ι ℂ) :
    commutator P (diagHam (fun i => lam i + a)) = commutator P (diagHam lam) := by
  rw [shift_diagonal, commutator, commutator, mul_add, add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, one_mul, add_sub_add_right_eq_sub]

/-- The exact one-step unitary is unchanged at every real duration. -/
theorem shift_unitary (lam : ι → ℝ) (a : ℝ) (ψ : ι → ℂ) (s : ℝ) :
    realEvolve (generator (fun i => lam i + a) ψ) s = realEvolve (generator lam ψ) s := by
  rw [generator, shift_commutator, generator]

/-- The entire sequence of exact states agrees, with no residual phase. -/
theorem shift_run (lam : ι → ℝ) (a : ℝ) (ψ : ι → ℂ) (s : ℝ) (k : ℕ) :
    run (fun i => lam i + a) s ψ k = run lam s ψ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, run, ih, dbiStep, shift_commutator, dbiStep]

omit [DecidableEq ι] in
/-- The expectation of a unit state shifts by exactly the same scalar. -/
theorem shift_energy (lam : ι → ℝ) (a : ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    expectedEnergy (fun i => lam i + a) ψ = expectedEnergy lam ψ + a := by
  simp only [expectedEnergy, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ i, weight ψ i = 1 from hψ, mul_one]

omit [DecidableEq ι] in
/-- The variance is independent of the energy origin. -/
theorem shift_variance (lam : ι → ℝ) (a : ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) :
    energyVariance (fun i => lam i + a) ψ = energyVariance lam ψ := by
  rw [energyVariance_centered _ hψ, shift_energy lam a hψ, energyVariance_centered lam hψ]
  simp only [add_sub_add_right_eq_sub]

/-- The spectral-gap rate holds directly at arbitrary ground energy.
`L` bounds the shifted spectrum, so the time is independent of the
absolute energy offset. -/
theorem shifted_fidelity {lam : ι → ℝ} {z : ι} {L Δ : ℝ} {ψ : ι → ℂ}
    (hψ : IsState ψ) (hlam : ∀ i, lam i - lam z ∈ Set.Icc 0 L)
    (hd : Δ ∈ Set.Ioc 0 L) (hgap : ∀ i, i ≠ z → Δ ≤ lam i - lam z)
    (hinit : 0 < weight ψ z) (k : ℕ) :
    1 - fidelity (basisVec z) (run lam (duration L (weight ψ z)) ψ k) ≤
      rate L Δ (weight ψ z) ^ k * (1 - weight ψ z) := by
  have hb := (theorem13_fidelity hψ hlam (sub_self _) hd hgap hinit).2.2 k
  rw [fidelity_basisVec, ← shift_run lam (-lam z)]
  exact hb.1

end Qatlib.Papers.ImagDBrak24.MainResults.DBIShift
