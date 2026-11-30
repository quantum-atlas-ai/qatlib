/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.HspRecovery.Reduction.FourierEffectiveRecoveryDefs
public import Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.PureStateMath.Tensor
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.HspRecovery.Reduction.FourierEffectiveRecovery

@[expose] public section

open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.ModularFourierCoreRegression
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasPrepare
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
Strict consumers of the same-data two-resolution word. These consumers do not
certify the unbuilt general-tail, local-synthesis or integer-bit endpoints.
-/
set_option autoImplicit false

namespace ConceptsP2Fourier002

open Matrix
open scoped Classical

/-- A nontrivial off-grid oracle, supplied through explicit controlled access. -/
noncomputable def thirdPhase : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal fun _ => Complex.exp (2 * Real.pi * Complex.I * (1/3 : ℝ))

/-- Verifies the `thirdPhase_eigen` regression under its original hypotheses. -/
private theorem thirdPhase_eigen :
    Qatlib.Foundations.PureStateMath.ApplyGate thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) =
      Complex.exp (2 * Real.pi * Complex.I * (1/3 : ℝ)) • Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1) := by
  ext i
  fin_cases i
  simp [thirdPhase, Qatlib.Foundations.PureStateMath.ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- Verifies the `thirdPhase_unitary` regression under its original hypotheses. -/
private theorem thirdPhase_unitary : thirdPhase ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  have hc : star (Complex.exp (2 * Real.pi * Complex.I * (1/3 : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (1/3 : ℝ)) = 1 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_exp_two_pi_I]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [thirdPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.mul_apply, Pi.star_apply]
      using hc
  · exact (h (Subsingleton.elim _ _)).elim

-- Both phase registers are genuinely off-grid: 1/3 is on neither the /4 nor /8 grid.
example (x : Fin 4) : (1/3 : ℝ) ≠ (x.val : ℝ)/4 := by
  intro h
  have he : (3 : ℝ) * x.val = 4 := by linarith
  have hn : 3 * x.val = 4 := by exact_mod_cast he
  omega

example (y : Fin 8) : (1/3 : ℝ) ≠ (y.val : ℝ)/8 := by
  intro h
  have he : (3 : ℝ) * y.val = 8 := by linarith
  have hn : 3 * y.val = 8 := by exact_mod_cast he
  omega

-- Same actual word, two distinct resolutions, one preserved data eigenvector.
example : Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 4 8 (by decide) (by decide) thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) =
    Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 4 (1/3))
      (Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 8 (1/3)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)))) :=
  Qatlib.Concepts.HspRecovery.ReductionCore.recordRun_eigen 4 8 (by decide) (by decide) thirdPhase _ (1/3) thirdPhase_eigen

example : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 4 8 (by decide) (by decide) thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1))) :=
  Qatlib.Concepts.HspRecovery.ReductionCore.recordRun_normalized 4 8 (by decide) (by decide) thirdPhase thirdPhase_unitary _ (Qatlib.Foundations.PureStateMath.normalized_ket _)

example : (8 / Real.pi^2)^2 ≤
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 4 8 (by decide) (by decide) thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)))
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.phaseWindow 4 (1/3)) (Qatlib.Concepts.HspRecovery.ReductionCore.phaseWindow 8 (1/3))) :=
  Qatlib.Concepts.HspRecovery.ReductionCore.recordRun_joint_window 4 8 (by decide) (by decide) thirdPhase _ (1/3)
    thirdPhase_eigen (Qatlib.Foundations.PureStateMath.normalized_ket _)

-- Actual queries pay 3+7, rather than two uncharged controlled-power macros.
example : Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Fin 1) 4 8) = 10 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Fin 1) 4 8) = 24 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Fin 1) 4 8) := by
  simpa using Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit_resources (I := Fin 1) 4 8 (by decide) (by decide)

-- A finer public tolerance changes the actual word and the original-U bill.
example : Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/4) = 4 ∧ Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/8) = 8 := by norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance]
example : Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/100) = 100 := by norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance]
example : Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance 0 = 2 ∧ Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (-1) = 2 := by norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance]

example :
    (8 / Real.pi^2)^2 ≤ Qatlib.Foundations.PureStateMath.MeasureProb
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun (Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/4)) (Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/8))
        (by norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance]) (by norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance])
        thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)))
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent _ _ (Qatlib.Concepts.HspRecovery.ReductionCore.radiusWindow _ (1/3) (1/4)) (Qatlib.Concepts.HspRecovery.ReductionCore.radiusWindow _ (1/3) (1/8))) ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Fin 1)
      (Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/4)) (Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance (1/8))) = 10 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.rationalTolerance_record (1/4) (1/8) (by norm_num) (by norm_num)
    thirdPhase (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)) (1/3) thirdPhase_eigen (Qatlib.Foundations.PureStateMath.normalized_ket _)
  norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.resolutionForTolerance] at h ⊢
  exact h

-- M=N=1 has no queries, and both preparation/inverse macro pairs remain charged.
example : Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Bool) 1 1) = 0 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit (I := Bool) 1 1) = 4 := by
  obtain ⟨hq,hg,-⟩ := Qatlib.Concepts.HspRecovery.ReductionCore.recordCircuit_resources (I := Bool) 1 1 (by decide) (by decide)
  exact ⟨hq,hg⟩

-- Empty data does not make a normalized physical input: the algebra still works,
-- and no normalized-probability guarantee is claimed for it.
example : Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 2 3 (by decide) (by decide) (1 : Matrix Empty Empty ℂ) 0 = 0 := by
  ext p
  exact p.2.2.2.elim

-- The classifier acts on the same records, leaves their weights intact, and
-- deterministically moves every amplitude to the correct flag sector.
example :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (Qatlib.Concepts.HspRecovery.ReductionCore.recordOracle 4 8 thirdPhase)
      (Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5))
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordInput 4 8 (by decide) (by decide) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)))
        (0,true,3,0) = Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 4 (1/3) 0 * Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 8 (1/3) 3 := by
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.classifiedRun_eigen 4 8 (by decide) (by decide) thirdPhase _ (1/3) thirdPhase_eigen]
  norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel, Qatlib.Foundations.PureStateMath.Ket]

example :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (Qatlib.Concepts.HspRecovery.ReductionCore.recordOracle 4 8 thirdPhase)
      (Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5))
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordInput 4 8 (by decide) (by decide) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1)))
        (0,false,3,0) = 0 := by
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.classifiedRun_eigen 4 8 (by decide) (by decide) thirdPhase _ (1/3) thirdPhase_eigen]
  norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel]

example : Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit (I := Fin 1) 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5)) = 10 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit (I := Fin 1) 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5)) = 25 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit (Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit (I := Fin 1) 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5)) := by
  simpa using Qatlib.Concepts.HspRecovery.ReductionCore.classifiedCircuit_resources (I := Fin 1) 4 8 (by decide) (by decide) (Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 2 5)

example (r : Fin 4 × Fin 8) : Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel 4 8 5 2 r = false := by
  simp [Qatlib.Concepts.HspRecovery.ReductionCore.bandLabel]
  omega

-- Degenerate repeated phases are allowed; no distinct-eigenvalue assumption.
example (c : Bool → ℂ) (x : Fin 3) (y : Fin 5) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 3 5 (by decide) (by decide) (1 : Matrix Bool Bool ℂ)
      (∑ j, c j • Qatlib.Foundations.PureStateMath.Ket j)) (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent 3 5 {x} {y}) =
      ∑ j, ‖c j‖^2 * ‖Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 3 0 x‖^2 * ‖Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 5 0 y‖^2 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.recordRun_spectral_law 3 5 (by decide) (by decide) 1 Qatlib.Foundations.PureStateMath.Ket c (fun _ => 0)
  · intro j k
    cases j <;> cases k <;> norm_num [Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, dotProduct]
  · intro j
    simp [Qatlib.Foundations.PureStateMath.applyGate_one]

-- Different eigenphases remain tied to the SAME branch j. On a two-component
-- superposition the off-diagonal pair (0,2) has zero mass; multiplying the

-- independent one-record marginals would give a spurious positive cross term.

/-- Verifies the `pauliZ_eigen` regression under its original hypotheses. -/
private theorem pauliZ_eigen (j : Bool) :
    Qatlib.Foundations.PureStateMath.ApplyGate Qatlib.Foundations.PureStateMath.PauliZ (Qatlib.Foundations.PureStateMath.Ket j) =
      Complex.exp (2 * Real.pi * Complex.I * (if j then (1/2 : ℝ) else 0)) • Qatlib.Foundations.PureStateMath.Ket j := by
  cases j
  · ext b
    cases b <;> simp [Qatlib.Foundations.PureStateMath.PauliZ, Qatlib.Foundations.PureStateMath.ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  · have he : Complex.exp (2 * Real.pi * Complex.I * (1/2 : ℝ)) = -1 := by
      have ha : (2 : ℂ) * Real.pi * Complex.I * (1/2 : ℝ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [ha, Complex.exp_pi_mul_I]
    simp only [ite_true]
    rw [he]
    ext b
    cases b <;> simp [Qatlib.Foundations.PureStateMath.PauliZ, Qatlib.Foundations.PureStateMath.ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- Verifies the `kernel_grid` regression under its original hypotheses. -/
private theorem kernel_grid (M : ℕ) (hM : 0 < M) (z k : Fin M) :
    Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel M ((k.val : ℝ)/M) z = Qatlib.Foundations.PureStateMath.Ket k z :=
  (Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.offgrid_phase_geometric_and_periodic M 0 z hM).2.2 k

example (c : Bool → ℂ) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 2 4 (by decide) (by decide) Qatlib.Foundations.PureStateMath.PauliZ (∑ j, c j • Qatlib.Foundations.PureStateMath.Ket j))
      (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent 2 4 {0} {2}) = 0 := by
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.recordRun_spectral_law 2 4 (by decide) (by decide) Qatlib.Foundations.PureStateMath.PauliZ Qatlib.Foundations.PureStateMath.Ket c
    (fun j => if j then (1/2 : ℝ) else 0)
    (fun j k => by
      cases j <;> cases k <;> norm_num [Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, dotProduct]) pauliZ_eigen]
  have h0 : Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 4 0 (2 : Fin 4) = 0 := by
    simpa [Qatlib.Foundations.PureStateMath.Ket] using kernel_grid 4 (by decide) 2 0
  have h1 : Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout.qpeKernel 2 (1/2) (0 : Fin 2) = 0 := by
    simpa [Qatlib.Foundations.PureStateMath.Ket] using kernel_grid 2 (by decide) 0 1
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, h0, h1, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]

end ConceptsP2Fourier002

end QatlibTests.ModularFourierCoreRegression
