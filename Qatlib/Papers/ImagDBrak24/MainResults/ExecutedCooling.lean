/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.Cooling
public import Qatlib.Papers.RiemannQITE25.MainResults.Word
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cooling of the executed DB-QITE circuit

The literal six-factor recursion in Eqs. (13) and (166) of
[GluzaEtAl2024ImagDBrak] is evaluated on a reference basis vector.
A uniform estimate for the normalized energy difference in Eq. (14)
holds at every positive step, with a constant independent of earlier
steps and of the preparation unitary.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix Filter Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open scoped Asymptotics Topology Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The state obtained by executing the level-`k` word on the reference
basis state `x₀`. The input unitary is charged again at every occurrence
in the unfolded word, including adjoints. -/
def dbqiteRun (lam : ι → ℝ) (x₀ : ι) (s : ℕ → ℝ) (U₀ : unitaryGroup ι ℂ)
    (k : ℕ) : ι → ℂ :=
  (execute (diagHam_hermitian lam) x₀ U₀ (prepareWord gcStep s k)).val *ᵥ Pi.single x₀ 1

/-- The squared overlap with the target eigenvector is its spectral weight. -/
theorem fidelity_basisVec (z : ι) (ψ : ι → ℂ) : fidelity (basisVec z) ψ = weight ψ z := by
  simp [fidelity, vdot, basisVec, weight]

omit [Fintype ι] in
private theorem single_eq_basisVec (x₀ : ι) : Pi.single x₀ (1 : ℂ) = basisVec x₀ := by
  ext i
  simp [Pi.single_apply, basisVec]

variable (lam : ι → ℝ) (x₀ : ι) (s : ℕ → ℝ) (U₀ : unitaryGroup ι ℂ)

/-- At depth zero only the supplied warm preparation acts. -/
@[simp] theorem dbqiteRun_zero :
    dbqiteRun lam x₀ s U₀ 0 = U₀.val *ᵥ basisVec x₀ := by
  simp [dbqiteRun, prepareWord, execute, evaluate, Gate.evaluate, single_eq_basisVec]

/-- The executed operator obeys exactly the six-factor definition of Eq. (166). -/
theorem execute_dbqiteUnitaryStep (k : ℕ) :
    let V := execute (diagHam_hermitian lam) x₀ U₀ (prepareWord gcStep s k)
    (execute (diagHam_hermitian lam) x₀ U₀ (prepareWord gcStep s (k + 1))).val =
      dbqiteUnitaryStep lam (basisVec x₀) (s k) V.val := by
  intro V
  rw [prepareWord, execute_gc]
  let t := Real.sqrt (s k)
  change (pulse (diagHam_hermitian lam) t).val * V.val *
    (pulse (reference_hermitian x₀) t).val * V.valᴴ *
    (pulse (diagHam_hermitian lam) (-t)).val * V.val = _
  rw [pulse_matrix, pulse_matrix, pulse_matrix, single_eq_basisVec]
  rfl

/-- Applying the executed operator to the reference vector gives Eq. (12). -/
theorem dbqiteRun_succ (k : ℕ) :
    dbqiteRun lam x₀ s U₀ (k + 1) =
      dbqiteNext lam (s k) (dbqiteRun lam x₀ s U₀ k) := by
  unfold dbqiteNext unitaryEvolve
  rw [Complex.ofReal_neg, neg_mul]
  exact gc_word_state (diagHam_hermitian lam) x₀ U₀ s k

/-- Every executed level is normalized, independently of the step schedule. -/
theorem dbqiteRun_isState (k : ℕ) : IsState (dbqiteRun lam x₀ s U₀ k) := by
  rw [isState_iff_normalized, dbqiteRun, single_eq_basisVec]
  exact normalized_applyGate (execute (diagHam_hermitian lam) x₀ U₀
    (prepareWord gcStep s k)).property (normalized_ket x₀)

/-- The spectral radius is the ℓ² operator norm for this diagonal model. -/
theorem abs_le_diagHam_norm (i : ι) : |lam i| ≤ ‖diagHam lam‖ := by
  rw [diagHam, Matrix.l2_opNorm_diagonal]
  simpa using norm_le_pi_norm (fun i => (lam i : ℂ)) i

/-- The unshifted second moment bounds the variance uniformly over states. -/
theorem energyVariance_le_norm_sq {ψ : ι → ℂ} (hψ : IsState ψ) :
    energyVariance lam ψ ≤ ‖diagHam lam‖^2 := by
  have hle (i : ι) : (lam i)^2 ≤ ‖diagHam lam‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le_diagHam_norm lam i) 2
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hle i) (weight_nonneg ψ i))
  rw [← Finset.mul_sum, sum_weight, show normSq ψ = 1 from hψ, mul_one] at hm
  exact (sub_le_self (secondMoment lam ψ) (sq_nonneg (expectedEnergy lam ψ))).trans hm

/-- Theorem 1 on the unfolded circuit. The error in the energy difference
quotient is bounded by `C(H) sₖ` at every positive step, for an arbitrary
possibly signed spectrum and arbitrary earlier preparation history. -/
theorem dbqiteRun_energy_quotient (k : ℕ) (hs : 0 < s k) :
    let ψ := dbqiteRun lam x₀ s U₀
    let R := ‖diagHam lam‖
    (expectedEnergy lam (ψ (k + 1)) - expectedEnergy lam (ψ k)) / s k +
      2 * energyVariance lam (ψ k) ∈ Set.Icc 0 (5/2 * (max 1 (2*R))^2 * R^2 * s k) := by
  intro ψ R
  let L := max 1 (2*R)
  have hband (i : ι) : lam i ∈ Set.Icc (-R) (-R + L) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_le_diagHam_norm lam i)
    refine ⟨h₁, h₂.trans ?_⟩
    change R ≤ -R + L
    linarith only [show 2*R ≤ L from le_max_right _ _]
  have hψ := dbqiteRun_isState lam x₀ s U₀ k
  have hb := dbqite_energy_remainder hψ hs.le (le_max_left 1 (2*R)) hband
  have hv := mul_le_mul_of_nonneg_left (energyVariance_le_norm_sq lam hψ)
    (show 0 ≤ (s k)^2 * L^2 by positivity)
  unfold ψ
  rw [dbqiteRun_succ, Set.mem_Icc]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hs]
    linarith only [hb.1]
  · rw [← le_sub_iff_add_le, div_le_iff₀ hs]
    unfold L R at *
    linarith only [hb.2, hv]

/-- Eq. (14) in asymptotic form along any eventually positive schedule.
The constant is independent of the step index and the warm start. -/
theorem dbqiteRun_energy_order (hs : ∀ᶠ k in atTop, 0 < s k) :
    let ψ := dbqiteRun lam x₀ s U₀
    (fun k => (expectedEnergy lam (ψ (k + 1)) - expectedEnergy lam (ψ k)) / s k +
      2 * energyVariance lam (ψ k)) =O[atTop] s := by
  intro ψ
  let R := ‖diagHam lam‖
  apply Asymptotics.IsBigO.of_bound (5/2 * (max 1 (2*R))^2 * R^2)
  filter_upwards [hs] with k hk
  have hb := dbqiteRun_energy_quotient lam x₀ s U₀ k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1, abs_of_pos hk]
  exact hb.2

/-- The valid scale-dependent part of Theorem 16 for the same executed
program, with the Hamiltonian norm and infidelity computed from its inputs. -/
theorem dbqiteRun_cooling_of_variance (k : ℕ) (hs : 0 ≤ s k) (z : ι)
    (hz : lam z = 0) (hlam : ∀ i, 0 ≤ lam i) (hL : 1 ≤ ‖diagHam lam‖)
    (hε : weight (dbqiteRun lam x₀ s U₀ k) z < 1)
    (hstep : s k ≤ 2 * energyVariance lam (dbqiteRun lam x₀ s U₀ k) /
      (5 * (1 - weight (dbqiteRun lam x₀ s U₀ k) z) * ‖diagHam lam‖^4)) :
    let ψ := dbqiteRun lam x₀ s U₀
    expectedEnergy lam (ψ (k + 1)) ≤
      expectedEnergy lam (ψ k) - s k * energyVariance lam (ψ k) := by
  dsimp only
  rw [dbqiteRun_succ]
  exact dbqite_cooling_of_variance (dbqiteRun_isState lam x₀ s U₀ k) hs hL z hz
    (fun i => ⟨hlam i, (le_abs_self _).trans (abs_le_diagHam_norm lam i)⟩) hε hstep

end Qatlib.Papers.ImagDBrak24.MainResults
