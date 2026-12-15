/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.WaveMatrixProgram
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupEntropy
import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.CopyExponentialPrecision
import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.PhyslibBridge
import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-jump wave matrix simulation

[PatelWilde2023WaveMatrixI], Algorithm 1 and Appendix B, in
[arXiv:2307.14932v1](https://arxiv.org/abs/2307.14932v1).

The simulator appends one normalized program, applies the joint GKSL
semigroup, and discards both program registers. The shared reduced
dissipator identities make the first-order terms agree. The tail bound
uses the GKSL Taylor remainder and a finite-dimensional conversion from
operator norm to trace norm. The trace-norm hybrid bound sums the errors
of successive fresh programs.
-/

@[expose] public section

namespace Qatlib.Papers.WaveLindblad23

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.LindbladFlow.WaveMatrixProgram
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N r d : ℕ}

/-- A single jump with no Hamiltonian term, padded by zero jumps. -/
noncomputable def singleJumpGenerator (L : Operator N) : GKSL N where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps k := if k.val = 0 then L else 0

/-- In a nonempty space the padded generator is the dissipator of its single nonzero jump. -/
theorem single_jump_apply (hN : 0 < N) (L ρ : Operator N) :
    lindbladApply (singleJumpGenerator L) ρ = dissipator L ρ := by
  let z : Fin (N * N) := ⟨0, Nat.mul_pos hN hN⟩
  simp only [lindbladApply, singleJumpGenerator, Matrix.zero_mul, Matrix.mul_zero,
    sub_self, smul_zero, zero_add]
  rw [Finset.sum_eq_single z]
  · simp [z, dissipator]
  · intro j _ hj
    have hz : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hz]
  · simp

/-- Relabel a finite matrix by a bijection. -/
def pack {N : ℕ} (e : I ≃ Fin N) (A : Matrix I I ℂ) : Operator N :=
  A.submatrix e.symm e.symm

omit [DecidableEq I] in
private theorem pack_dissipator (e : I ≃ Fin N) (L ρ : Matrix I I ℂ) :
    pack e (dissipator L ρ) = dissipator (pack e L) (pack e ρ) := by
  simp [pack, dissipator, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

/-- Evolve a single jump on a labelled space via the finite GKSL semigroup. -/
noncomputable def jumpEvolution {N : ℕ} (e : I ≃ Fin N) (L : Matrix I I ℂ)
    (t : ℝ) (ht : 0 ≤ t) : CPTPMap I I :=
  (CPTPMap.ofEquiv e.symm).compose
    ((lindbladCPTPMap (singleJumpGenerator (pack e L)) t ht).compose (CPTPMap.ofEquiv e))

/-- Matrix action of the relabelled semigroup. -/
theorem jump_evolution_apply (e : I ≃ Fin N) (L : Matrix I I ℂ)
    (t : ℝ) (ht : 0 ≤ t) (ρ : Matrix I I ℂ) :
    (jumpEvolution e L t ht).map ρ =
      (lindbladSemigroup (singleJumpGenerator (pack e L)) t (pack e ρ)).submatrix e e := rfl

omit [Fintype I] [DecidableEq I] in
private theorem packed_submatrix (e : I ≃ Fin N) (X : Operator N) :
    pack e (X.submatrix e e) = X := by
  ext i j
  simp [pack, Matrix.submatrix_apply]

/-- The ideal flow has the semigroup law at the labelled system. -/
theorem jump_evolution_add (e : I ≃ Fin N) (L : Matrix I I ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : Matrix I I ℂ) :
    (jumpEvolution e L (s + t) (add_nonneg hs ht)).map ρ =
      (jumpEvolution e L s hs).map ((jumpEvolution e L t ht).map ρ) := by
  rw [jump_evolution_apply, jump_evolution_apply, jump_evolution_apply, packed_submatrix,
    lindbladSemigroup_add]

/-- At time zero the ideal flow is the identity. -/
theorem jump_evolution_zero (e : I ≃ Fin N) (L ρ : Matrix I I ℂ) :
    (jumpEvolution e L 0 le_rfl).map ρ = ρ := by
  rw [jump_evolution_apply, lindbladSemigroup_zero_apply]
  ext i j
  simp [pack, Matrix.submatrix_apply]

private theorem jump_evolution_time_eq (e : I ≃ Fin N) (L ρ : Matrix I I ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s = t) :
    (jumpEvolution e L s hs).map ρ = (jumpEvolution e L t ht).map ρ := by
  subst t
  rfl

/-- The GKSL bound used by the exponential-series estimate. -/
noncomputable def generatorBound (G : GKSL N) : ℝ :=
  2 * ‖G.ham‖ + 2 * ∑ j, ‖G.jumps j‖ ^ 2

/-- An explicit trace-norm Taylor coefficient in the finite labelled space. -/
noncomputable def taylorCost (e : I ≃ Fin N) (L : Matrix I I ℂ) : ℝ :=
  let b := generatorBound (singleJumpGenerator (pack e L))
  (N : ℝ) * b ^ 2 * Real.exp b

private theorem trace_norm_le_dimension_mul {N : ℕ} (A : Operator N) :
    A.traceNorm ≤ (N : ℝ) * ‖A‖ := by
  rw [Matrix.traceNorm_eq_sum_singularValues]
  calc
    _ ≤ ∑ _ : Fin N, ‖A‖ :=
      Finset.sum_le_sum fun i _ => Matrix.singularValues_le_opNorm A i
    _ = _ := by simp [nsmul_eq_mul]

/-- The actual semigroup has a quadratic first-order trace-norm remainder on states. -/
theorem jump_taylor_le (hN : 0 < N) (e : I ≃ Fin N) (L ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((jumpEvolution e L t ht).map ρ - ρ - t • dissipator L ρ).traceNorm ≤
      taylorCost e L * t ^ 2 := by
  let G := singleJumpGenerator (pack e L)
  have hpacked : IsDensityOperator (pack e ρ) := by
    refine ⟨hρ.1.submatrix e.symm, ?_⟩
    exact ((CPTPMap.ofEquiv e).TP ρ).trans hρ.2
  have hnorm : ‖pack e ρ‖ ≤ 1 :=
    Qatlib.Concepts.CopyEvolution.Discriminate.density_l2_opNorm_le_one _ hpacked
  have htaylor := lindbladSemigroup_taylor_one_le G t ht ht₁ (pack e ρ)
  change ‖lindbladSemigroup G t (pack e ρ) - pack e ρ - t • lindbladApply G (pack e ρ)‖ ≤
    (generatorBound G)^2 * Real.exp (generatorBound G) * t ^ 2 * ‖pack e ρ‖ at htaylor
  let A := lindbladSemigroup G t (pack e ρ) - pack e ρ - t • lindbladApply G (pack e ρ)
  have hsame :
      (jumpEvolution e L t ht).map ρ - ρ - t • dissipator L ρ = A.submatrix e e := by
    rw [jump_evolution_apply]
    have hgen : lindbladApply G (pack e ρ) = pack e (dissipator L ρ) := by
      change lindbladApply (singleJumpGenerator (pack e L)) (pack e ρ) = _
      rw [single_jump_apply hN, pack_dissipator]
    change (lindbladSemigroup G t (pack e ρ)).submatrix e e - ρ - t • dissipator L ρ =
      (lindbladSemigroup G t (pack e ρ) - pack e ρ - t • lindbladApply G (pack e ρ)).submatrix e e
    rw [hgen]
    ext i j
    simp [pack, Matrix.submatrix_apply]
  rw [hsame, Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_submatrix_equiv]
  refine (trace_norm_le_dimension_mul A).trans ?_
  have hT : ‖A‖ ≤ (generatorBound G)^2 * Real.exp (generatorBound G) * t ^ 2 :=
    htaylor.trans (mul_le_of_le_one_right (by positivity) hnorm)
  have h := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ (N : ℝ))
  simpa only [taylorCost, G, mul_assoc] using h

/-- Append a normalized program as an actual channel. -/
noncomputable def prepareProgram (r : ℕ) (L : Operator d) (hL : Matrix.trace (Lᴴ * L) = 1) :
    CPTPMap (Fin r × Fin d) (Register (Fin r) d) where
  toLinearMap := MatrixMap.conj (appendVector (programVector L))
  cp := MatrixMap.congruence_CP _
  TP := by
    intro ρ
    change Matrix.trace (waveInput L ρ) = Matrix.trace ρ
    rw [← Matrix.traceRight_trace (waveInput L ρ), reduced_wave_input L hL]

/-- The finite encoding of the system and its reference. -/
def systemIndex (r d : ℕ) : (Fin r × Fin d) ≃ Fin (r * d) :=
  finProdFinEquiv

/-- The finite encoding of the joint simulator and program registers. -/
def simulatorIndex (r d : ℕ) : Register (Fin r) d ≃ Fin ((r * d) * (d * d)) :=
  ((systemIndex r d).prodCongr (systemIndex d d)).trans finProdFinEquiv

/-- One sample is appended, evolved under the joint simulator jump, and discarded. -/
noncomputable def sampleChannel (r : ℕ) (L : Operator d) (hL : Matrix.trace (Lᴴ * L) = 1)
    (t : ℝ) (ht : 0 ≤ t) : CPTPMap (Fin r × Fin d) (Fin r × Fin d) :=
  CPTPMap.traceRight.compose
    ((jumpEvolution (simulatorIndex r d) (waveJump (Fin r) d) t ht).compose
      (prepareProgram r L hL))

/-- The target evolution acts with the wave jump and the identity on the reference. -/
noncomputable def targetChannel (r : ℕ) (L : Operator d) (t : ℝ) (ht : 0 ≤ t) :
    CPTPMap (Fin r × Fin d) (Fin r × Fin d) :=
  jumpEvolution (systemIndex r d) (liftJump L) t ht

/-- One step costs half the sum of the joint and target quadratic trace-norm coefficients. -/
noncomputable def sampleCost (r : ℕ) (L : Operator d) : ℝ :=
  (taylorCost (simulatorIndex r d) (waveJump (Fin r) d) +
    taylorCost (systemIndex r d) (liftJump L)) / 2

omit [DecidableEq J] in
private theorem channel_preserves_state (C : CPTPMap I J) {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) :
    (C.map ρ).PosSemidef ∧ Matrix.trace (C.map ρ) = 1 :=
  ⟨C.cp.IsPositive hρ.1, (C.TP ρ).trans hρ.2⟩

omit [DecidableEq I] in
private theorem dissipator_hermitian (L X : Matrix I I ℂ) (hX : X.IsHermitian) :
    (dissipator L X).IsHermitian := by
  change (dissipator L X)ᴴ = dissipator L X
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  simp only [dissipator, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, hhalf, Matrix.mul_assoc]
  rw [add_comm (X * (Lᴴ * L)) (Lᴴ * (L * X))]

/-- Half the trace norm of the difference on a labelled reference-system pair. -/
noncomputable def matrixDistance (A B : Matrix I I ℂ) : ℝ := (A - B).traceNorm / 2

omit [DecidableEq I] in
private theorem matrix_distance_triangle (X Y Z : Matrix I I ℂ) :
    matrixDistance X Z ≤ matrixDistance X Y + matrixDistance Y Z := by
  have h := Matrix.traceNorm_add_le (X - Y) (Y - Z)
  rw [sub_add_sub_cancel] at h
  unfold matrixDistance
  linarith

private theorem matrix_distance_contract (C : CPTPMap I I) {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    matrixDistance (C.map X) (C.map Y) ≤ matrixDistance X Y := by
  have h := positive_trace_preserving_hermitian_trace_contraction
    C.map C.cp.IsPositive C.TP (hX.isHermitian.sub hY.isHermitian)
  rw [map_sub] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- For any finite reference and density input, one sample has at most the stated quadratic
trace-distance error. -/
theorem one_sample_error {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (L : Operator d)
    (hL : Matrix.trace (Lᴴ * L) = 1) (ρ : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    matrixDistance ((sampleChannel r L hL t ht).map ρ) ((targetChannel r L t ht).map ρ) ≤
      sampleCost r L * t ^ 2 := by
  let C := jumpEvolution (simulatorIndex r d) (waveJump (Fin r) d) t ht
  let T := targetChannel r L t ht
  let X := waveInput L ρ
  have hX : X.PosSemidef ∧ Matrix.trace X = 1 := channel_preserves_state (prepareProgram r L hL) hρ
  let E := C.map X - X - t • dissipator (waveJump (Fin r) d) X
  let F := T.map ρ - ρ - t • dissipator (liftJump L) ρ
  have hE : E.IsHermitian := by
    refine ((channel_preserves_state C hX).1.isHermitian.sub hX.1.isHermitian).sub ?_
    exact (dissipator_hermitian _ _ hX.1.isHermitian).smul (R := ℝ) (IsSelfAdjoint.all t)
  have hdiff : (sampleChannel r L hL t ht).map ρ - (targetChannel r L t ht).map ρ =
      E.traceRight - F := by
    change (C.map X).traceRight - T.map ρ =
      (C.map X - X - t • dissipator (waveJump (Fin r) d) X).traceRight - F
    rw [Matrix.traceRight_sub, Matrix.traceRight_sub, Matrix.traceRight_smul]
    change _ = ((C.map X).traceRight - (waveInput L ρ).traceRight -
      t • (dissipator (waveJump (Fin r) d) (waveInput L ρ)).traceRight) - F
    rw [reduced_wave_input L hL, reduced_wave_dissipator hd]
    dsimp only [F]
    abel
  have hJ := jump_taylor_le (Nat.mul_pos (Nat.mul_pos hr hd) (Nat.mul_pos hd hd))
    (simulatorIndex r d) (waveJump (Fin r) d) X hX ht ht₁
  have hT := jump_taylor_le (Nat.mul_pos hr hd)
    (systemIndex r d) (liftJump L) ρ hρ ht ht₁
  have hTrace : E.traceRight.traceNorm ≤ E.traceNorm :=
    traceRight_hermitian_trace_contraction E hE
  have hTri : (E.traceRight - F).traceNorm ≤ E.traceRight.traceNorm + F.traceNorm := by
    simpa only [sub_eq_add_neg, Matrix.traceNorm_neg] using Matrix.traceNorm_add_le E.traceRight (-F)
  rw [matrixDistance, hdiff, sampleCost]
  exact (div_le_div_of_nonneg_right (hTri.trans (add_le_add (hTrace.trans hJ) hT))
    (by norm_num)).trans_eq (by ring)

/-- Compose one more fresh-sample channel at each step. -/
noncomputable def repeatChannel (C : CPTPMap I I) : ℕ → CPTPMap I I
  | 0 => CPTPMap.id
  | n + 1 => C.compose (repeatChannel C n)

private theorem repeat_channel_zero_apply (C : CPTPMap I I) (ρ : Matrix I I ℂ) :
    (repeatChannel C 0).map ρ = ρ := rfl

private theorem repeat_channel_succ_apply (C : CPTPMap I I) (n : ℕ) (ρ : Matrix I I ℂ) :
    (repeatChannel C (n + 1)).map ρ = C.map ((repeatChannel C n).map ρ) := rfl

private theorem repeat_channel_error (C T : CPTPMap I I) (ε : ℝ)
    (hε : ∀ X : Matrix I I ℂ, X.PosSemidef ∧ Matrix.trace X = 1 →
      matrixDistance (C.map X) (T.map X) ≤ ε)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) (n : ℕ) :
    matrixDistance ((repeatChannel C n).map ρ) ((repeatChannel T n).map ρ) ≤ (n : ℝ) * ε := by
  induction n with
  | zero =>
    rw [repeat_channel_zero_apply, repeat_channel_zero_apply, Nat.cast_zero]
    simp [matrixDistance, Matrix.traceNorm_zero]
  | succ n ih =>
    let X := (repeatChannel C n).map ρ
    let Y := (repeatChannel T n).map ρ
    have hX := channel_preserves_state (repeatChannel C n) hρ
    have hY := channel_preserves_state (repeatChannel T n) hρ
    change matrixDistance (C.map X) (T.map Y) ≤ ((n + 1 : ℕ) : ℝ) * ε
    have hTri := matrix_distance_triangle (C.map X) (T.map X) (T.map Y)
    rw [Nat.cast_succ]
    linarith [hε X hX, matrix_distance_contract T hX.1 hY.1, ih]

private theorem repeat_target (r : ℕ) (L : Operator d) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (ρ : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    (repeatChannel (targetChannel r L t ht) n).map ρ =
      (targetChannel r L ((n : ℝ) * t) (by positivity)).map ρ := by
  induction n with
  | zero =>
    rw [repeat_channel_zero_apply]
    exact (jump_evolution_zero (systemIndex r d) (liftJump L) ρ).symm.trans
      (jump_evolution_time_eq (systemIndex r d) (liftJump L) ρ le_rfl (by positivity) (by simp))
  | succ n ih =>
    rw [repeat_channel_succ_apply, ih]
    have hn : 0 ≤ (n : ℝ) * t := by positivity
    have heq : t + (n : ℝ) * t = ((n + 1 : ℕ) : ℝ) * t := by push_cast; ring
    exact (jump_evolution_add (systemIndex r d) (liftJump L) ht hn ρ).symm.trans
      (jump_evolution_time_eq (systemIndex r d) (liftJump L) ρ (add_nonneg ht hn)
        (by positivity) heq)

/-- Run a sequence of fresh programs for total time `t`. -/
noncomputable def sampleRun (r : ℕ) (L : Operator d) (hL : Matrix.trace (Lᴴ * L) = 1)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : CPTPMap (Fin r × Fin d) (Fin r × Fin d) :=
  repeatChannel (sampleChannel r L hL (t / n) (by positivity)) n

/-- Taking `n` fresh samples gives a trace-distance error at most `C t² / n`. -/
theorem sample_run_error {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (L : Operator d)
    (hL : Matrix.trace (Lᴴ * L) = 1) (ρ : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hn : 0 < n) (htn : t ≤ (n : ℝ)) :
    matrixDistance ((sampleRun r L hL t ht n).map ρ) ((targetChannel r L t ht).map ρ) ≤
      sampleCost r L * t ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdt : 0 ≤ t / (n : ℝ) := by positivity
  have hdt₁ : t / (n : ℝ) ≤ 1 := (div_le_iff₀ hnR).2 (by simpa using htn)
  have h := repeat_channel_error (sampleChannel r L hL (t / n) hdt)
    (targetChannel r L (t / n) hdt) (sampleCost r L * (t / n) ^ 2)
    (fun X hX => one_sample_error hr hd L hL X hX hdt hdt₁) hρ n
  have htEq : (n : ℝ) * (t / n) = t := by field_simp
  rw [repeat_target] at h
  have hTarget :
      (targetChannel r L ((n : ℝ) * (t / n)) (by positivity)).map ρ =
        (targetChannel r L t ht).map ρ :=
    jump_evolution_time_eq (systemIndex r d) (liftJump L) ρ (by positivity) ht htEq
  have hbudget : (n : ℝ) * (sampleCost r L * (t / n) ^ 2) =
      sampleCost r L * t ^ 2 / n := by field_simp
  rw [hTarget, hbudget] at h
  exact h

/-- A sufficient number of fresh copies for the requested tolerance and step-size cap. -/
noncomputable def sufficientSamples (r : ℕ) (L : Operator d) (t ε : ℝ) : ℕ :=
  ⌈max 1 (max t (sampleCost r L * t ^ 2 / ε))⌉₊

/-- The explicit rounded sample budget achieves the requested positive tolerance. -/
theorem sufficient_samples_error {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (L : Operator d)
    (hL : Matrix.trace (Lᴴ * L) = 1) (ρ : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    matrixDistance ((sampleRun r L hL t ht (sufficientSamples r L t ε)).map ρ)
      ((targetChannel r L t ht).map ρ) ≤ ε := by
  let n := sufficientSamples r L t ε
  let b := sampleCost r L * t ^ 2 / ε
  have hceil : max 1 (max t b) ≤ (n : ℝ) := Nat.le_ceil _
  have hnR : (0 : ℝ) < n := zero_lt_one.trans_le ((le_max_left _ _).trans hceil)
  have hn : 0 < n := by exact_mod_cast hnR
  have htn : t ≤ (n : ℝ) := (le_max_left t b).trans ((le_max_right _ _).trans hceil)
  have hbn : b ≤ (n : ℝ) := (le_max_right t b).trans ((le_max_right _ _).trans hceil)
  refine (sample_run_error hr hd L hL ρ hρ ht hn htn).trans ((div_le_iff₀ hnR).2 ?_)
  exact ((div_le_iff₀ hε).1 hbn).trans_eq (mul_comm _ _)

/-- At fixed reference dimension, an approximate append–evolve–discard step adds
its uniform implementation tolerance once per fresh program. Choosing the sample
budget for half the requested tolerance leaves half for implementation error. -/
theorem implemented_sample_budget {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (L : Operator d)
    (hL : Matrix.trace (Lᴴ * L) = 1) (ρ : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ Matrix.trace ρ = 1) {t ε δ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (C : CPTPMap (Fin r × Fin d) (Fin r × Fin d))
    (hstep : ∀ X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ,
      X.PosSemidef ∧ Matrix.trace X = 1 →
        matrixDistance (C.map X)
          ((sampleChannel r L hL (t / sufficientSamples r L t (ε / 2)) (by positivity)).map X) ≤ δ)
    (himplementation : (sufficientSamples r L t (ε / 2) : ℝ) * δ ≤ ε / 2) :
    matrixDistance ((repeatChannel C (sufficientSamples r L t (ε / 2))).map ρ)
      ((targetChannel r L t ht).map ρ) ≤ ε := by
  let n := sufficientSamples r L t (ε / 2)
  have hdigital : matrixDistance ((repeatChannel C n).map ρ)
      ((sampleRun r L hL t ht n).map ρ) ≤ (n : ℝ) * δ :=
    repeat_channel_error C (sampleChannel r L hL (t / n) (by positivity)) δ hstep hρ n
  have hsamples := sufficient_samples_error hr hd L hL ρ hρ ht (half_pos hε)
  have htriangle := matrix_distance_triangle ((repeatChannel C n).map ρ)
    ((sampleRun r L hL t ht n).map ρ) ((targetChannel r L t ht).map ρ)
  exact htriangle.trans ((add_le_add (hdigital.trans himplementation) hsamples).trans_eq (by ring))

end Qatlib.Papers.WaveLindblad23
