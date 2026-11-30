/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumPCA14.FeatureReadout.CopyQpca
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# Bounded-copy readout of a grid-isolated principal component

[LloydMohseniRebentrost2014], Eq. (2), samples the label and the corresponding data
state from repeated copy phase estimation. On an exact phase grid, a label associated
with a single eigenvector has ideal mass equal to its eigenvalue. A public lower bound
on that eigenvalue suffices to choose both the exponentiation precision and the size
of a batch of independent trials. The first matching label gives a normalized data state.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open scoped BigOperators

namespace Qatlib.Papers.QuantumPCA14.FeatureReadout

local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket

/-- Copies per propagation step, using a public lower bound on the accepted label mass
and the requested trace-norm error. -/
noncomputable def gridCopiesPerStep (M : ℕ) (mass error : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * (M - 1 : ℕ) * Real.pi ^ 2 / (mass * min error 1)))

/-- Batch size for a desired failure probability, allowing half the mass lower bound
for the finite-copy implementation. -/
noncomputable def gridReadoutTrials (mass failure : ℝ) : ℕ :=
  max 1 (Nat.ceil ((-Real.log failure) / (mass / 2)))

/-- Unnormalized retained output when independent trials stop at the first matching label.
Only the successful branch contributes data. Failure of a trial contributes a scalar
weight before the next fresh run. -/
noncomputable def firstMatchingBranch {D : ℕ} (A : Operator D) : ℕ → Operator D
  | 0 => 0
  | m + 1 => A + ((1 - (trace A).re : ℝ) : ℂ) • firstMatchingBranch A m

/-- A phase on the grid modulo one gives a basis-ket kernel. -/
private theorem grid_kernel_eq {M : ℕ} (hM : 0 < M) (z w : Fin M) (q : ℤ) :
    qpeKernel M ((w.val : ℝ) / M + (q : ℝ)) z = Ket w z := by
  have hp : Function.Periodic (fun x => qpeKernel M x z) 1 :=
    fun x => (offgrid_phase_geometric_and_periodic M x z hM).1
  have hq := hp.int_mul q ((w.val : ℝ) / M)
  rw [mul_one] at hq
  exact hq.trans ((offgrid_phase_geometric_and_periodic M 0 z hM).2.2 w)

/-- On the exact grid, a label hit by just one eigenvector has no ideal contamination. -/
theorem isolated_grid_branch {D M : ℕ} (hM : 0 < M) (eig : Fin D → ℝ)
    (labels : Fin D → Fin M) (i : Fin D)
    (hphase : ∀ j, ∃ q : ℤ, -eig j / 2 = ((labels j).val : ℝ) / M + (q : ℝ))
    (hisolated : ∀ j, labels j = labels i → j = i) :
    branchTotal eig (labels i) = eig i ∧ branchWeight eig (labels i) i = eig i := by
  have hw (j : Fin D) : branchWeight eig (labels i) j = if j = i then eig i else 0 := by
    obtain ⟨q, hq⟩ := hphase j
    rw [branchWeight, hq, grid_kernel_eq hM (labels i) (labels j) q]
    by_cases hj : j = i
    · subst j
      simp [Qatlib.Foundations.PureStateMath.Ket]
    · have hlabel : labels i ≠ labels j := fun h => hj (hisolated j h.symm)
      simp [hj, hlabel, Qatlib.Foundations.PureStateMath.Ket]
  constructor
  · simp [branchTotal, hw]
  · simp [hw]

/-- When the requested error and the public mass bound are positive, the copy schedule makes
the full state error at most their product, clipped at the mass bound. -/
private theorem grid_copy_budget (M : ℕ) (mass error : ℝ) (hmass : 0 < mass) (herr : 0 < error) :
    0 < gridCopiesPerStep M mass error ∧
      8 * (M - 1 : ℕ) * Real.pi ^ 2 / (gridCopiesPerStep M mass error : ℝ) ≤
        mass * min error 1 := by
  have hn : 0 < gridCopiesPerStep M mass error :=
    (by omega : 0 < 1).trans_le (le_max_left _ _)
  have hden : 0 < mass * min error 1 := by positivity
  have hceil : Nat.ceil (8 * (M - 1 : ℕ) * Real.pi ^ 2 / (mass * min error 1)) ≤
      gridCopiesPerStep M mass error := le_max_right _ _
  have hc : (Nat.ceil (8 * (M - 1 : ℕ) * Real.pi ^ 2 / (mass * min error 1)) : ℝ) ≤
      (gridCopiesPerStep M mass error : ℝ) := by exact_mod_cast hceil
  have h := (Nat.le_ceil (8 * (M - 1 : ℕ) * Real.pi ^ 2 / (mass * min error 1))).trans hc
  refine ⟨hn, ?_⟩
  have hn' : (0 : ℝ) < gridCopiesPerStep M mass error := by exact_mod_cast hn
  apply (div_le_iff₀ hn').mpr
  simpa only [mul_comm] using (div_le_iff₀ hden).mp h

/-- With a matching-label probability at least half the public mass bound, the probability
of an entirely unsuccessful batch is at most the requested failure tolerance. -/
private theorem grid_trial_budget (mass failure p : ℝ) (hmass : 0 < mass)
    (hfailure : 0 < failure) (hp : mass / 2 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ gridReadoutTrials mass failure ≤ failure := by
  let m := gridReadoutTrials mass failure
  have hceil : Nat.ceil ((-Real.log failure) / (mass / 2)) ≤ m := le_max_right _ _
  have ht : (-Real.log failure) / (mass / 2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlog := (div_le_iff₀ (by positivity : 0 < mass / 2)).mp ht
  have hm : -(m : ℝ) * p ≤ Real.log failure := by
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)]
  calc
    (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) m
    _ = Real.exp (-(m : ℝ) * p) := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]
    _ ≤ failure := by rw [← Real.exp_log hfailure]; exact Real.exp_le_exp.mpr hm

/-- All successful trials have the same data branch. The aggregate carries the geometric
acceptance weight and retains the single-trial state when normalized. -/
theorem first_matching_branch_spec {D : ℕ} (A : Operator D) (m : ℕ)
    (hp : 0 < (trace A).re) (haccept : 0 < 1 - (1 - (trace A).re) ^ m) :
    (trace (firstMatchingBranch A m)).re = 1 - (1 - (trace A).re) ^ m ∧
      normalizedPositiveBranch (firstMatchingBranch A m) = normalizedPositiveBranch A := by
  let p := (trace A).re
  have hp0 : p ≠ 0 := hp.ne'
  have hscale (k : ℕ) : firstMatchingBranch A k = (((1 - (1 - p) ^ k) / p : ℝ) : ℂ) • A := by
    induction k with
    | zero => simp [firstMatchingBranch]
    | succ k ih =>
      rw [firstMatchingBranch, ih, smul_smul]
      change A + (((1 - p : ℝ) : ℂ) * (((1 - (1 - p) ^ k) / p : ℝ) : ℂ)) • A = _
      calc
        _ = ((1 : ℂ) + ((1 - p : ℝ) : ℂ) * (((1 - (1 - p) ^ k) / p : ℝ) : ℂ)) • A := by
          rw [add_smul, one_smul]
        _ = _ := by
          congr 1
          rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1
          rw [pow_succ]
          field_simp
          ring
  have htrace : (trace (firstMatchingBranch A m)).re = 1 - (1 - p) ^ m := by
    rw [hscale, trace_smul]
    simp only [smul_eq_mul, Complex.re_ofReal_mul]
    change (1 - (1 - p) ^ m) / p * p = _
    exact div_mul_cancel₀ _ hp0
  refine ⟨htrace, ?_⟩
  rw [normalizedPositiveBranch, htrace, ite_eq_left haccept, normalizedPositiveBranch,
    ite_eq_left hp, hscale, smul_smul]
  have hcancel : (1 - (1 - p) ^ m)⁻¹ * ((1 - (1 - p) ^ m) / p) = p⁻¹ := by
    have hacc : 0 < 1 - (1 - p) ^ m := haccept
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hacc.ne', one_mul]
  exact congrArg (fun c : ℂ => c • A) (by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv] using congrArg Complex.ofReal hcancel)

/-- Eq. (2) on an isolated grid label. The batch produces that eigenvector within the
requested trace-norm tolerance except with the requested failure probability. Its fixed
budget includes the input copy as well as all exponentiation copies in each trial. -/
theorem grid_isolated_readout {D M : ℕ} (hM : 2 ≤ M) (ρ V : Operator D)
    (eig : Fin D → ℝ) (hρ : IsDensityOperator ρ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hs : ρ = spectralState V eig) (labels : Fin D → Fin M) (i : Fin D)
    (hphase : ∀ j, ∃ q : ℤ, -eig j / 2 = ((labels j).val : ℝ) / M + (q : ℝ))
    (hisolated : ∀ j, labels j = labels i → j = i)
    (mass error failure : ℝ) (hmass : 0 < mass) (hweight : mass ≤ eig i) (herr : 0 < error)
    (hfailure : 0 < failure) (hfailure1 : failure < 1) :
    let n := gridCopiesPerStep M mass error
    let m := gridReadoutTrials mass failure
    let A := dataBlock (labels i) (copyQPEOutput D M n ρ)
    let B := firstMatchingBranch A m
    1 - failure ≤ (trace B).re ∧ 0 < (trace B).re ∧
      IsDensityOperator (normalizedPositiveBranch B) ∧
      (normalizedPositiveBranch B - outerProduct (fun j => V j i)).traceNorm ≤ error ∧
      batchSourceUses n (countedPhaseCircuit (I := Fin D) M) m = m * (1 + (M - 1) * n) := by
  dsimp only
  let n := gridCopiesPerStep M mass error
  let m := gridReadoutTrials mass failure
  let z := labels i
  let X := copyQPEOutput D M n ρ
  let Y := copyQPEIdealOutput D M ρ
  let A := dataBlock z X
  let p := (trace A).re
  let η := 8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ)
  obtain ⟨hn, hη⟩ := grid_copy_budget M mass error hmass herr
  have hηmass : η ≤ mass := hη.trans (by nlinarith [min_le_right error (1 : ℝ)])
  have hηerror : η ≤ mass * error :=
    hη.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hmass.le)
  obtain ⟨htotal, htarget⟩ := isolated_grid_branch (show 0 < M by omega) eig labels i hphase hisolated
  have hmassIdeal : copyQPELabelMass D M Y z = eig i := by
    rw [← dataBlock_mass, ideal_dataBlock (by omega) ρ V eig hV hs, offgridBranch_spectral,
      spectralState_trace V _ hV]
    simpa [branchTotal, Complex.ofReal_re] using htotal
  have hX := copyQPEOutput_density D M n (by omega) ρ hρ
  have hY := standard_ideal_density hM ρ V eig hρ hV hs
  have hdiff := copyQPELabelMass_event_error_of_trace_eq D M {z} X Y (hX.2.trans hY.2.symm)
  simp only [Finset.sum_singleton, hmassIdeal, ← dataBlock_mass z X] at hdiff
  change |p - eig i| ≤ (X - Y).traceNorm / 2 at hdiff
  have hglobal : (X - Y).traceNorm ≤ η :=
    (copy_qpe_actual_program_state_error D M n hM hn ρ hρ).2.2
  have hp : mass / 2 ≤ p := by linarith [(abs_le.mp hdiff).1]
  have hp1 : p ≤ 1 := by
    rw [show p = copyQPELabelMass D M X z from dataBlock_mass z X, ← show
      (∑ w, copyQPELabelMass D M X w) = 1 by rw [copyQPELabelMass_sum, hX.2]; simp]
    exact Finset.single_le_sum (fun w _ => copyQPELabelMass_nonneg D M X hX.1 w) (Finset.mem_univ z)
  have hp0 : 0 < p := (by positivity : 0 < mass / 2).trans_le hp
  have hf : (1 - p) ^ m ≤ failure := grid_trial_budget mass failure p hmass hfailure hp hp1
  have hb := first_matching_branch_spec A m hp0 (by linarith)
  have hbranch : η / 2 < branchTotal eig z := by change _ < branchTotal eig (labels i); rw [htotal]; linarith
  have hstate := actual_conditional_state hM hn ρ V eig hρ hV hs z hbranch
  have hbad : branchTotal eig z - branchWeight eig z i ≤ 0 * branchTotal eig z := by
    change branchTotal eig (labels i) - branchWeight eig (labels i) i ≤ _
    rw [htotal, htarget]
    simp
  have hvec := conditional_eigenvector_error hM hn ρ V eig hρ hV hs z i 0 hbranch hbad
  have hbound : η / branchTotal eig z + 2 * (0 : ℝ) ≤ error := by
    change η / branchTotal eig (labels i) + 2 * (0 : ℝ) ≤ error
    rw [htotal, mul_zero, add_zero]
    apply (div_le_iff₀ (hmass.trans_le hweight)).mpr
    exact hηerror.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hweight herr.le)
  change 1 - failure ≤ (trace (firstMatchingBranch A m)).re ∧ _
  refine ⟨by rw [hb.1]; linarith, by rw [hb.1]; linarith, ?_, ?_, ?_⟩
  · rw [hb.2]
    exact hstate.2.1
  · rw [hb.2]
    exact hvec.trans hbound
  · rw [batchSourceUses_eq, (counted_offgrid_qpe_clean_flag M (by omega)
      (1 : Operator D) (0 : QState (Fin D))).2.1]

end Qatlib.Papers.QuantumPCA14.FeatureReadout
