/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PhaseMatch
public import Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.ActualReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual QPE kernel on a superposition of matched and unmatched states
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout


/-- Exact Born marginal of arbitrary-input phase estimation
in an energy eigenbasis, in turns modulo one. -/
theorem phase_marginal (he : Energies F e u) (t : ℝ) (v : EuclideanSpace ℂ (Fin D))
    (hm : 0 < m) (a : Fin m) :
    MarginalProbLeft (qpeOutput m (HamiltonianEvolution F t) v.ofLp) {a} =
      ∑ j, ‖⟪e j,v⟫_ℂ‖^2*‖qpeKernel m (turns (-t*u j)) a‖^2 := by
  have ho (i j : Fin D) : Inner (e i).ofLp (e j).ofLp = if i = j then 1 else 0 := by
    rw [← inner_euclidean_fromVec]
    exact e.inner_eq_ite i j
  have hh := (offgrid_qpe_eigen_and_spectral_law m (HamiltonianEvolution F t)
    v.ofLp 0 hm).2 (Fin D) (fun j => (e j).ofLp) (fun j => ⟪e j,v⟫_ℂ)
      (fun j => turns (-t*u j)) (by
        intro j k
        rw [ho]
        by_cases h : j = k <;> simp [h]) (energy_turns he t) a
  have hv := congrArg WithLp.ofLp (e.sum_repr' v)
  simp only [WithLp.ofLp_sum,WithLp.ofLp_smul] at hv
  rwa [hv] at hh

/-- For any selected eigenstate the probability of a nearest
grid point is at least its input weight times the usual
phase-estimation constant. This allows spectral aliasing. -/
theorem nearest_output (he : Energies F e u) (t : ℝ) (v : EuclideanSpace ℂ (Fin D))
    (hm : 2 < m) (i : Fin D) :
    ∃ a : Fin m,
      bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*u i)) ≤ 1/(2*(m:ℝ)) ∧
      ‖⟪e i,v⟫_ℂ‖^2*(4/Real.pi^2) ≤
        MarginalProbLeft (qpeOutput m (HamiltonianEvolution F t) v.ofLp) {a} := by
  have hm' : 0 < m := by omega
  obtain ⟨a,ha,hp⟩ := phase_estimation_best_approx_success m (turns (-t*u i)) hm
    (Int.fract_nonneg _) (Int.fract_lt_one _)
  refine ⟨a,ha,?_⟩
  rw [phase_marginal he t v hm']
  rw [← actual_kernel_bhmt m hm'] at hp
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun j => ‖⟪e j,v⟫_ℂ‖^2*‖qpeKernel m (turns (-t*u j)) a‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

/-- The phase-register program of the original library
produces the same off-grid output as the kernel analysis. -/
theorem phase_word_output (n : ℕ) (F : Matrix (Fin D) (Fin D) ℂ) (v : QState (Fin D)) :
    Run 1 (phaseWord n F) (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n))) v) =
      qpeOutput (2^n) F v := by
  have hm : 0 < 2^n := by positivity
  simp only [phaseWord,run_gate,run_nil,applyGate_tensorGate,applyGate_one,
    qftMatrix_ket_zero]
  rfl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
