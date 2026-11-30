/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DetEstimate25.MainResults.ErrorBudget
public import Qatlib.Papers.AmpEstBrass00.OffGridQPE

/-!
# Mixed-state phase sampling for log-determinant estimation

Appendices B and C of arXiv:2504.11049v1 start phase estimation with a
maximally mixed data register. The matrix calculation below derives its
pointer law, including off-grid outcomes, and uses that law directly in
the bias and variance calculation for independent log estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.DetEstimate25.MainResults
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.KrausCompile.BornMoments
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DetEstimate25

/-- Insert the uniform phase register before the controlled powers and
inverse Fourier transform. -/
def clockEmbed (n M : ℕ) : Matrix (Fin M × Fin n) (Fin n) ℂ :=
  fun x j => if x.2 = j then (Real.sqrt (M : ℝ) : ℂ)⁻¹ else 0

/-- The rectangular matrix for the actual phase estimation map with a
prepared zero clock, rolled into the uniform clock embedding. -/
def phaseProcessor {n : ℕ} (M : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin M × Fin n) (Fin n) ℂ :=
  TensorGate (QFTMatrix M)ᴴ (1 : Matrix (Fin n) (Fin n) ℂ) *
    ControlledPowers U M * clockEmbed n M

/-- The processor applies to a vector exactly as the counted phase
estimation circuit's flag-free output. -/
theorem phaseProcessor_mulVec {n : ℕ} (M : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (ψ : QState (Fin n)) : phaseProcessor M U *ᵥ ψ = qpeOutput M U ψ := by
  have hembed : clockEmbed n M *ᵥ ψ =
      TensorState (fun _ : Fin M => (Real.sqrt (M : ℝ) : ℂ)⁻¹) ψ := by
    funext x
    simp [clockEmbed, Matrix.mulVec, dotProduct, TensorState, ite_mul]
  simp only [phaseProcessor, qpeOutput, ApplyGate, ← Matrix.mulVec_mulVec, hembed]

/-- The physical density matrix after phase estimation starts with `I/n`
on the data register. -/
def mixedPhaseOutput {n : ℕ} (M : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ :=
  phaseProcessor M U * ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (phaseProcessor M U)ᴴ

/-- The pointer probability sums the diagonal over the unobserved data. -/
def mixedPointerWeight {n M : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (z : Fin M) : ℝ :=
  ∑ i, (mixedPhaseOutput M U (z, i) (z, i)).re

private theorem phaseProcessor_column {n : ℕ} (M : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (x : Fin M × Fin n) :
    (phaseProcessor M U * V) x j = qpeOutput M U (fun i => V i j) x := by
  rw [← phaseProcessor_mulVec]
  rfl

/-- Starting from the actual maximally mixed state gives uniform mass to
each supplied eigenbasis label, convolved with that label's full QPE law. -/
theorem mixedPointerWeight_eq {n M : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
    (lam : Fin n → ℝ) (hV : V * Vᴴ = 1)
    (heigen : ∀ j, ApplyGate U (fun i => V i j) =
      Complex.exp (2 * Real.pi * Complex.I * lam j) • (fun i => V i j)) (z : Fin M) :
    mixedPointerWeight U z = (n : ℝ)⁻¹ * ∑ j, ‖qpeKernel M (lam j) z‖ ^ 2 := by
  have hu : V ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hV
  have hvleft : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  have hnorm (j : Fin n) : Normalized (fun i => V i j) := by
    have hj := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A j j) hvleft
    change (∑ i, star (V i j) * V i j) = (1 : Matrix (Fin n) (Fin n) ℂ) j j at hj
    have hterm (i : Fin n) : star (V i j) * V i j = ((‖V i j‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.conj_mul' (V i j)
    simp_rw [hterm] at hj
    rw [← Complex.ofReal_sum, Matrix.one_apply, ite_eq_left rfl] at hj
    exact Complex.ofReal_injective (hj.trans Complex.ofReal_one.symm)
  let W := phaseProcessor M U
  have hρ : mixedPhaseOutput M U = ((n : ℂ)⁻¹) • ((W * V) * (W * V)ᴴ) := by
    unfold mixedPhaseOutput
    change W * ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * Wᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_mul]
    congr 1
    rw [Matrix.mul_assoc W V, ← Matrix.mul_assoc V Vᴴ Wᴴ, hV, Matrix.one_mul]
  have hdiag (i : Fin n) : (mixedPhaseOutput M U (z, i) (z, i)).re =
      (n : ℝ)⁻¹ * ∑ j, ‖qpeOutput M U (fun k => V k j) (z, i)‖ ^ 2 := by
    rw [hρ]
    change (((n : ℂ)⁻¹) * ∑ j, (W * V) (z, i) j * star ((W * V) (z, i) j)).re = _
    have hterm (j : Fin n) : (W * V) (z, i) j * star ((W * V) (z, i) j) =
        ((‖qpeOutput M U (fun k => V k j) (z, i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (W * V) (z, i) j = qpeOutput M U (fun k => V k j) (z, i) from
        phaseProcessor_column M U V j (z, i)]
      simpa only [Complex.ofReal_pow, starRingEnd_apply] using
        Complex.mul_conj' (qpeOutput M U (fun k => V k j) (z, i))
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [mixedPointerWeight, hdiag, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [qpeOutput_eigen M U (fun i => V i j) (lam j) (heigen j), TensorState,
    norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hnorm j, mul_one]

/-- The pointer law generated by the maximally mixed input. Its kernel
normalization includes arbitrary off-grid eigenphases. -/
def pointerLaw {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (lam : Fin n → ℝ) : FinDist (Fin M) where
  prob z := (n : ℝ)⁻¹ * ∑ j, ‖qpeKernel M (lam j) z‖ ^ 2
  nonneg _ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [offgrid_phase_total_mass M _ hM]
    simp [Nat.ne_of_gt hn]

/-- The actual Born mass of each pointer outcome is the sampler mass. -/
theorem mixedPointerWeight_ptrLaw {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (U V : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) (hV : V * Vᴴ = 1)
    (heigen : ∀ j, ApplyGate U (fun i => V i j) =
      Complex.exp (2 * Real.pi * Complex.I * lam j) • (fun i => V i j)) (z : Fin M) :
    mixedPointerWeight U z = (pointerLaw hn hM lam).prob z :=
  mixedPointerWeight_eq U V lam hV heigen z

/-- At grid eigenphases the pointer expectation is the average of the
decoded true eigenvalues, with repeated eigenvalues automatically counted. -/
theorem pointerLaw_grid_expect {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (k : Fin n → Fin M) (f : Fin M → ℝ) :
    (pointerLaw hn hM (fun j => (k j).val / (M : ℝ))).expect f =
      (uniformLaw hn).expect (fun j => f (k j)) := by
  have hgrid (j : Fin n) (z : Fin M) : qpeKernel M ((k j).val / (M : ℝ)) z = Ket (k j) z :=
    (offgrid_phase_geometric_and_periodic M 0 z hM).2.2 (k j)
  change (∑ z, ((n : ℝ)⁻¹ * ∑ j, ‖qpeKernel M ((k j).val / (M : ℝ)) z‖ ^ 2) * f z) =
    ∑ j, (n : ℝ)⁻¹ * f (k j)
  simp_rw [hgrid, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (k j)]
  · simp [Ket]
  · intro z _ hz
    simp [Ket, hz]
  · simp

/-- A positive spectral floor keeps every pointer outcome in the log's
physical domain, including the all-zero outcome. -/
def clippedPointerLog {M : ℕ} (floor : ℝ) (z : Fin M) : ℝ :=
  Real.log (max floor (z.val / (M : ℝ)))

/-- In `N` independent runs take the sample mean of the clipped pointer
logs and scale it by the dimension of the data register. -/
def mixedLogEstimate {M N : ℕ} (n : ℕ) (floor : ℝ) (ω : Fin N → Fin M) : ℝ :=
  (n : ℝ) * FinDist.avg (clippedPointerLog floor) ω

private theorem expected_square_shift {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (t : ℝ) :
    p.expect (fun x => (f x - t) ^ 2) = p.variance f + (p.expect f - t) ^ 2 := by
  have hpoint (x : X) : p.prob x * ((f x - t) ^ 2) =
      p.prob x * (f x) ^ 2 - (p.prob x * f x) * (2 * t) + p.prob x * t ^ 2 := by ring
  rw [FinDist.variance_eq_expect_sq_sub]
  unfold FinDist.expect
  rw [Finset.sum_congr rfl fun x _ => hpoint x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, p.sum_one, one_mul]
  ring

/-- The actual clipped estimator's MSE is the pointer-log variance over
the sample count plus the square of its true finite-phase bias. -/
theorem mixedLogEstimate_mse {n M N : ℕ} (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (lam : Fin n → ℝ) (floor : ℝ) :
    let p := pointerLaw hn hM lam
    let f := clippedPointerLog (M := M) floor
    (iidLaw p N).expect (fun ω => (mixedLogEstimate n floor ω - alpha lam) ^ 2) =
      (n : ℝ) ^ 2 * (p.variance f / N + (p.expect f - mu lam) ^ 2) := by
  dsimp only
  let p := pointerLaw hn hM lam
  let f := clippedPointerLog (M := M) floor
  have hscale (ω : Fin N → Fin M) : (mixedLogEstimate n floor ω - alpha lam) ^ 2 =
      (n : ℝ) ^ 2 * (FinDist.avg f ω - mu lam) ^ 2 := by
    rw [alpha_eq hn lam]
    unfold mixedLogEstimate
    change ((n : ℝ) * FinDist.avg f ω - (n : ℝ) * mu lam) ^ 2 = _
    ring
  simp_rw [hscale]
  rw [expect_scale, expected_square_shift, iid_average_variance p N f hN,
    iid_average_mean p N f hN]

/-- When every eigenvalue lies on the clock grid above the positive floor,
the actual mixed-state pointer samples have exactly the paper's log mean. -/
theorem pointerLog_grid_mean {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (k : Fin n → Fin M) (floor : ℝ) (hlow : ∀ j, floor ≤ (k j).val / (M : ℝ)) :
    (pointerLaw hn hM (fun j => (k j).val / (M : ℝ))).expect (clippedPointerLog floor) =
      mu (fun j => (k j).val / (M : ℝ)) := by
  rw [pointerLaw_grid_expect, mu_eq_meanOf hn, ← uniform_expect]
  congr 1
  funext j
  exact congrArg Real.log (max_eq_right (hlow j))

/-- At grid-aligned eigenvalues above the floor, the pointer-log variance
is the source spectral variance from Appendix A. -/
theorem pointerLog_grid_variance {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (k : Fin n → Fin M) (floor : ℝ) (hlow : ∀ j, floor ≤ (k j).val / (M : ℝ)) :
    (pointerLaw hn hM (fun j => (k j).val / (M : ℝ))).variance (clippedPointerLog floor) =
      deltaSq (fun j => (k j).val / (M : ℝ)) := by
  rw [deltaSq_eq_varOf hn, ← uniform_variance hn]
  unfold FinDist.variance
  rw [pointerLog_grid_mean hn hM k floor hlow, pointerLaw_grid_expect,
    uniform_expect hn (fun j => Real.log ((k j).val / (M : ℝ))), ← mu_eq_meanOf hn]
  congr 1
  funext j
  simp [clippedPointerLog, max_eq_right (hlow j)]

/-- Exact grid sampling gives the source's Monte Carlo MSE `n² Δ²/N` for
the actual mixed-state estimator. -/
theorem mixedLogEstimate_grid_mse {n M N : ℕ} (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (k : Fin n → Fin M) (floor : ℝ) (hlow : ∀ j, floor ≤ (k j).val / (M : ℝ)) :
    let lam := fun j => (k j).val / (M : ℝ)
    (iidLaw (pointerLaw hn hM lam) N).expect
        (fun ω => (mixedLogEstimate n floor ω - alpha lam) ^ 2) =
      (n : ℝ) ^ 2 * deltaSq lam / N := by
  dsimp only
  rw [mixedLogEstimate_mse hn hM hN]
  rw [pointerLog_grid_variance hn hM k floor hlow, pointerLog_grid_mean hn hM k floor hlow]
  simp [mul_div_assoc]

/-- The threshold implementation of the phase processor uses one
controlled evolution per nonzero pointer label. The fixed operations
count the two Fourier transforms and the two threshold toggles per query. -/
theorem mixedPhaseCircuit_cost {n : ℕ} (M : ℕ) (hM : 0 < M)
    (U : Matrix (Fin n) (Fin n) ℂ) (ψ : QState (Fin n)) :
    Run (TensorGate (1 : Matrix (Fin M) (Fin M) ℂ)
      (Qatlib.Concepts.LocalMachine.LocalTransport.controlOracle U))
      (countedPhaseCircuit M)
      (TensorState (Ket (⟨0,hM⟩ : Fin M)) (TensorState (Ket false) ψ)) =
        (fun p => if p.2.1 then 0 else (phaseProcessor M U *ᵥ ψ) (p.1,p.2.2)) ∧
    QueryCount (countedPhaseCircuit (I := Fin n) M) = M - 1 ∧
    GateCount (countedPhaseCircuit (I := Fin n) M) = 2 * (M - 1) + 2 := by
  have h := counted_offgrid_qpe_clean_flag M hM U ψ
  rw [phaseProcessor_mulVec]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Summing the actual circuit counts across `N` independent executions
gives the controlled-evolution and fixed-operation budgets in macro units. -/
theorem mixedPhaseCircuit_total_cost (n M N : ℕ) (hM : 0 < M) :
    (∑ _i : Fin N, QueryCount (countedPhaseCircuit (I := Fin n) M)) = N * (M - 1) ∧
      (∑ _i : Fin N, GateCount (countedPhaseCircuit (I := Fin n) M)) = N * (2 * (M - 1) + 2) := by
  have hcount := (mixedPhaseCircuit_cost M hM (1 : Matrix (Fin n) (Fin n) ℂ) 0).2
  simp [hcount.1, hcount.2]

end Qatlib.Papers.DetEstimate25
