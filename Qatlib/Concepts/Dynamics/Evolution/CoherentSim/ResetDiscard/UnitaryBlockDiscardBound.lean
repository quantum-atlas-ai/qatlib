/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.AncillaSwapBridge
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary block-discard trace-norm bound and heterogeneous segment accumulation (`Q = 11`)

Provides a thin (`Q = 11`, `P = 1`), representation-agnostic interface for reset-and-discard
simulation steps whose unitary dilation `W` approximates a target unitary `U` in its initialized
ancilla block `K_z = J_zᴴ W J_z`:

* `rightDiscardChannel`, `leftDiscardChannel`, `rightDiscardChannel_eq_leftDiscardChannel_swap`:
  unitary block-discard channels for right-ancilla (`I × A`) and left-ancilla (`A × I`) registers.
* `traceNorm_rightDiscardChannel_sub_unitary_le_four_mul` &
  `traceNorm_leftDiscardChannel_sub_unitary_le_four_mul`: linear `4 * η` trace-norm error bound
  for any density matrix `ρ` and any `η ≥ 0` with `‖K_z - U‖ ≤ η`.
* `schattenOne_partialTrace_unitary_block_discard_le_four_mul`: specialization to `SchattenOne`
  and `PartialTrace` on `Fin n × Fin a`.
* `traceNorm_heterogeneous_stepList_le` &
  `traceNorm_full_and_remainder_discard_segments_le`: heterogeneous multi-segment telescoping
  error accumulation covering both uniform `r`-segment schedules and `q` full segments plus one
  shorter final remainder segment with fresh ancilla reset at each step.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Qatlib.Concepts.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace
open Qatlib.Foundations.PureStateMath.AncillaSwapBridge
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

private theorem posSemidef_finset_sum {I α : Type*} [Fintype I] [DecidableEq I]
    {s : Finset α} {f : α → Matrix I I ℂ} (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-! ## Section 1: Right-ancilla and left-ancilla unitary block-discard channels -/

/-- Prepare right ancilla in `|z⟩`, apply `W`, and trace out the right ancilla. -/
def rightDiscardChannel {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z : A)
    (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  partialTraceRight (W * rightFiberInit (I := I) z * ρ * (rightFiberInit (I := I) z)ᴴ * Wᴴ)

/-- Prepare left ancilla in `|z⟩`, apply `W`, and trace out the left ancilla. -/
def leftDiscardChannel {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (W : Matrix (A × I) (A × I) ℂ) (z : A)
    (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  partialTraceLeft (W * leftFiberInit (I := I) z * ρ * (leftFiberInit (I := I) z)ᴴ * Wᴴ)

/-- Right-ancilla discard equals left-ancilla discard after swapping subsystems. -/
theorem rightDiscardChannel_eq_leftDiscardChannel_swap {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    rightDiscardChannel W z ρ = leftDiscardChannel (swapMatrix W) z ρ := by
  rw [rightDiscardChannel, leftDiscardChannel,
    partialTraceRight_init_eq_kraus_sum, partialTraceLeft_init_eq_kraus_sum]
  rfl

/-- Left-ancilla discard equals right-ancilla discard after swapping subsystems. -/
theorem leftDiscardChannel_eq_rightDiscardChannel_swap {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (W : Matrix (A × I) (A × I) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    leftDiscardChannel W z ρ = rightDiscardChannel (swapMatrix W) z ρ := by
  rw [leftDiscardChannel, rightDiscardChannel,
    partialTraceLeft_init_eq_kraus_sum, partialTraceRight_init_eq_kraus_sum]
  rfl

/-- Right-ancilla unitary discard preserves positive semidefiniteness. -/
theorem rightDiscardChannel_posSemidef {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z : A)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) :
    (rightDiscardChannel W z ρ).PosSemidef := by
  rw [rightDiscardChannel, partialTraceRight_init_eq_kraus_sum]
  exact posSemidef_finset_sum fun y _ => hρ.mul_mul_conjTranspose_same (rightKraus W z y)

/-- Right-ancilla unitary discard preserves trace. -/
theorem rightDiscardChannel_trace {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {W : Matrix (I × A) (I × A) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    Matrix.trace (rightDiscardChannel W z ρ) = Matrix.trace ρ := by
  rw [rightDiscardChannel, partialTraceRight_init_eq_kraus_sum, Matrix.trace_sum]
  have hterm : ∀ y : A,
      Matrix.trace (rightKraus W z y * ρ * (rightKraus W z y)ᴴ) =
        Matrix.trace (((rightKraus W z y)ᴴ * rightKraus W z y) * ρ) := fun y => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul,
    rightKraus_sum_conjTranspose_mul_eq_one hW z, Matrix.one_mul]

/-- Left-ancilla unitary discard preserves positive semidefiniteness. -/
theorem leftDiscardChannel_posSemidef {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (W : Matrix (A × I) (A × I) ℂ) (z : A)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) :
    (leftDiscardChannel W z ρ).PosSemidef := by
  rw [leftDiscardChannel_eq_rightDiscardChannel_swap]
  exact rightDiscardChannel_posSemidef (swapMatrix W) z hρ

/-- Left-ancilla unitary discard preserves trace. -/
theorem leftDiscardChannel_trace {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {W : Matrix (A × I) (A × I) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (A × I) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    Matrix.trace (leftDiscardChannel W z ρ) = Matrix.trace ρ := by
  rw [leftDiscardChannel_eq_rightDiscardChannel_swap]
  exact rightDiscardChannel_trace (swapMatrix_mem_unitaryGroup hW) z ρ

/-! ## Section 2: Single-step `4 * η` trace-norm discard bound -/

private theorem l2_norm_unitary_le_one {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U‖ ≤ 1 := by
  have hu : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hu] at h
  have h₁ : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  nlinarith [norm_nonneg U]

/-- Trace-norm conjugation perturbation bound for contractions `C, U`:
`‖C ρ Cᴴ - U ρ Uᴴ‖₁ ≤ 2 ‖ρ‖₁ ‖C - U‖`. -/
theorem traceNorm_conjugation_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (C U ρ : Matrix I I ℂ) (hC : ‖C‖ ≤ 1) (hU : ‖U‖ ≤ 1) :
    Matrix.traceNorm (C * ρ * Cᴴ - U * ρ * Uᴴ) ≤ 2 * Matrix.traceNorm ρ * ‖C - U‖ := by
  have hsplit : C * ρ * Cᴴ - U * ρ * Uᴴ = (C - U) * ρ * Cᴴ + U * ρ * (C - U)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hsplit]
  have h1 : Matrix.traceNorm ((C - U) * ρ * Cᴴ) ≤ Matrix.traceNorm ρ * ‖C - U‖ := by
    calc
      Matrix.traceNorm ((C - U) * ρ * Cᴴ)
          ≤ Matrix.traceNorm ((C - U) * ρ) * ‖Cᴴ‖ :=
            Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (‖C - U‖ * Matrix.traceNorm ρ) * ‖Cᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
      _ ≤ (‖C - U‖ * Matrix.traceNorm ρ) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul_of_nonneg_left hC (mul_nonneg (norm_nonneg _) (Matrix.traceNorm_nonneg _))
      _ = Matrix.traceNorm ρ * ‖C - U‖ := by ring
  have h2 : Matrix.traceNorm (U * ρ * (C - U)ᴴ) ≤ Matrix.traceNorm ρ * ‖C - U‖ := by
    calc
      Matrix.traceNorm (U * ρ * (C - U)ᴴ)
          ≤ Matrix.traceNorm (U * ρ) * ‖(C - U)ᴴ‖ :=
            Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (‖U‖ * Matrix.traceNorm ρ) * ‖(C - U)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
      _ ≤ (1 * Matrix.traceNorm ρ) * ‖(C - U)ᴴ‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hU (Matrix.traceNorm_nonneg _)) (norm_nonneg _)
      _ = Matrix.traceNorm ρ * ‖C - U‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            ring
  exact (Matrix.traceNorm_add_le _ _).trans (by linarith)

/-- Leakage-doubling bound: the trace-norm error of discarding the ancilla is at most twice the
trace-norm error of the kept block `K_z ρ K_zᴴ`. -/
theorem traceNorm_rightDiscardChannel_sub_unitary_le_two_mul_block
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {W : Matrix (I × A) (I × A) ℂ} {U : Matrix I I ℂ} (z : A)
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) :
    Matrix.traceNorm (rightDiscardChannel W z ρ - U * ρ * Uᴴ) ≤
      2 * Matrix.traceNorm (rightKraus W z z * ρ * (rightKraus W z z)ᴴ - U * ρ * Uᴴ) := by
  let C : Matrix I I ℂ := rightKraus W z z
  let F : Matrix I I ℂ := ∑ y ∈ Finset.univ.erase z, rightKraus W z y * ρ * (rightKraus W z y)ᴴ
  have hsplit : rightDiscardChannel W z ρ = C * ρ * Cᴴ + F := by
    rw [rightDiscardChannel, partialTraceRight_init_eq_kraus_sum]
    simpa only [C, F] using (Finset.add_sum_erase Finset.univ
      (fun y : A => rightKraus W z y * ρ * (rightKraus W z y)ᴴ) (Finset.mem_univ z)).symm
  have hF : F.PosSemidef :=
    posSemidef_finset_sum fun y _ => hρ.mul_mul_conjTranspose_same (rightKraus W z y)
  have htr : Matrix.trace (C * ρ * Cᴴ) + Matrix.trace F = Matrix.trace ρ := by
    rw [← Matrix.trace_add, ← hsplit]
    exact rightDiscardChannel_trace hW z ρ
  have htu : Matrix.trace (U * ρ * Uᴴ) = Matrix.trace ρ := by
    have hu : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have htf : Matrix.trace F = -Matrix.trace (C * ρ * Cᴴ - U * ρ * Uᴴ) := by
    rw [Matrix.trace_sub, htu]
    linear_combination htr
  have hfn : Matrix.traceNorm F = ‖Matrix.trace F‖ := by
    rw [← hF.traceNorm_eq_trace, RCLike.norm_ofReal,
      abs_of_nonneg (Matrix.traceNorm_nonneg F)]
  have hfbound : Matrix.traceNorm F ≤ Matrix.traceNorm (C * ρ * Cᴴ - U * ρ * Uᴴ) := by
    rw [hfn, htf, norm_neg]
    exact Matrix.abs_trace_le_traceNorm _
  rw [hsplit]
  have he : C * ρ * Cᴴ + F - U * ρ * Uᴴ = (C * ρ * Cᴴ - U * ρ * Uᴴ) + F := by abel
  rw [he]
  exact (Matrix.traceNorm_add_le _ _).trans (by linarith only [hfbound])

/-- Linear `4 * η` unitary block-discard error bound on right-ancilla registers (`I × A`):
if `W` is unitary, `U` is unitary, `‖rightKraus W z z - U‖ ≤ η`, and `ρ` is a density matrix,
then discarding the right ancilla yields trace-norm error at most `4 * η` for every `η ≥ 0`. -/
theorem traceNorm_rightDiscardChannel_sub_unitary_le_four_mul
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {W : Matrix (I × A) (I × A) ℂ} {U : Matrix I I ℂ} {η : ℝ} (z : A)
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (herr : ‖rightKraus W z z - U‖ ≤ η)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm (rightDiscardChannel W z ρ - U * ρ * Uᴴ) ≤ 4 * η := by
  have hρnorm : Matrix.traceNorm ρ = 1 := by
    have hh := hρ.traceNorm_eq_trace
    rw [htr] at hh
    have hr := congrArg RCLike.re hh
    simpa using hr
  have hC : ‖rightKraus W z z‖ ≤ 1 := norm_rightKraus_le_one hW z z
  have hU1 : ‖U‖ ≤ 1 := l2_norm_unitary_le_one hU
  have hblock : Matrix.traceNorm (rightKraus W z z * ρ * (rightKraus W z z)ᴴ - U * ρ * Uᴴ) ≤
      2 * η := by
    have hc := traceNorm_conjugation_sub_le (rightKraus W z z) U ρ hC hU1
    rw [hρnorm, mul_one] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left herr (by norm_num))
  exact (traceNorm_rightDiscardChannel_sub_unitary_le_two_mul_block z hW hU hρ).trans
    (by linarith only [hblock])

/-- Linear `4 * η` unitary block-discard error bound on left-ancilla registers (`A × I`). -/
theorem traceNorm_leftDiscardChannel_sub_unitary_le_four_mul
    {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {W : Matrix (A × I) (A × I) ℂ} {U : Matrix I I ℂ} {η : ℝ} (z : A)
    (hW : W ∈ Matrix.unitaryGroup (A × I) ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (herr : ‖leftKraus W z z - U‖ ≤ η)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm (leftDiscardChannel W z ρ - U * ρ * Uᴴ) ≤ 4 * η := by
  rw [leftDiscardChannel_eq_rightDiscardChannel_swap]
  exact traceNorm_rightDiscardChannel_sub_unitary_le_four_mul z
    (swapMatrix_mem_unitaryGroup hW) hU (by simpa only [rightKraus_swapMatrix] using herr) hρ htr

/-- Specialization to Qatlib's `SchattenOne` and `PartialTrace` on `Fin n × Fin a` (`P18_discard`). -/
theorem schattenOne_partialTrace_unitary_block_discard_le_four_mul
    {n a : ℕ} {W : Matrix (Fin n × Fin a) (Fin n × Fin a) ℂ}
    {U : Matrix (Fin n) (Fin n) ℂ} {η : ℝ} (z : Fin a)
    (hW : W ∈ Matrix.unitaryGroup (Fin n × Fin a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (herr : ‖rightKraus W z z - U‖ ≤ η)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    SchattenOne (PartialTrace (W * rightFiberInit (I := Fin n) z * ρ *
      (rightFiberInit (I := Fin n) z)ᴴ * Wᴴ) - U * ρ * Uᴴ) ≤ 4 * η := by
  rw [schattenOne_eq_physlib_traceNorm]
  exact traceNorm_rightDiscardChannel_sub_unitary_le_four_mul z hW hU herr hρ htr

/-! ## Section 3: Heterogeneous multi-segment telescoping and remainder-segment accumulation -/

/-- Apply a chronological list of quantum channels `Φ₁, Φ₂, ..., Φₘ` to an initial state `ρ`
(first element of the list acts first). -/
def applyChannelList {I : Type*} :
    List (Matrix I I ℂ → Matrix I I ℂ) → Matrix I I ℂ → Matrix I I ℂ
  | [], ρ => ρ
  | Φ :: rest, ρ => applyChannelList rest (Φ ρ)

/-- Compose the chronological list of target unitaries `U₁, U₂, ..., Uₘ` so that `U₁` acts first
(`Uₘ * ... * U₂ * U₁`). -/
def composeUnitaryList {I : Type*} [Fintype I] [DecidableEq I] :
    List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | U :: rest => composeUnitaryList rest * U

/-- `composeUnitaryList` is unitary whenever every factor is unitary. -/
theorem composeUnitaryList_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    {Us : List (Matrix I I ℂ)} (hUs : ∀ U ∈ Us, U ∈ Matrix.unitaryGroup I ℂ) :
    composeUnitaryList Us ∈ Matrix.unitaryGroup I ℂ := by
  induction Us with
  | nil => exact one_mem _
  | cons U rest ih =>
      exact (Matrix.unitaryGroup I ℂ).mul_mem
        (ih fun V hV => hUs V (List.mem_cons_of_mem U hV))
        (hUs U (List.mem_cons_self ..))

/-- `composeUnitaryList` reverses order across list append: `compose(l₁ ++ l₂) = compose l₂ * compose l₁`. -/
theorem composeUnitaryList_append {I : Type*} [Fintype I] [DecidableEq I]
    (l₁ l₂ : List (Matrix I I ℂ)) :
    composeUnitaryList (l₁ ++ l₂) = composeUnitaryList l₂ * composeUnitaryList l₁ := by
  induction l₁ with
  | nil => simp [composeUnitaryList]
  | cons U rest ih =>
      simp only [List.cons_append, composeUnitaryList, ih, Matrix.mul_assoc]

/-- `applyChannelList` composes across list append. -/
theorem applyChannelList_append {I : Type*}
    (l₁ l₂ : List (Matrix I I ℂ → Matrix I I ℂ)) (ρ : Matrix I I ℂ) :
    applyChannelList (l₁ ++ l₂) ρ = applyChannelList l₂ (applyChannelList l₁ ρ) := by
  induction l₁ generalizing ρ with
  | nil => rfl
  | cons Φ rest ih => exact ih (Φ ρ)

/-- `applyChannelList` on `List.replicate q Φ` equals `Φ^[q]`. -/
theorem applyChannelList_replicate {I : Type*}
    (q : ℕ) (Φ : Matrix I I ℂ → Matrix I I ℂ) (ρ : Matrix I I ℂ) :
    applyChannelList (List.replicate q Φ) ρ = Φ^[q] ρ := by
  induction q generalizing ρ with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, applyChannelList, Function.iterate_succ_apply, ih]

/-- `composeUnitaryList` on `List.replicate q U` equals `U ^ q`. -/
theorem composeUnitaryList_replicate {I : Type*} [Fintype I] [DecidableEq I]
    (q : ℕ) (U : Matrix I I ℂ) :
    composeUnitaryList (List.replicate q U) = U ^ q := by
  induction q with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, composeUnitaryList, ih, pow_succ]

/-- Single heterogeneous simulation segment specification: a density-preserving channel `Φ`,
target unitary `U`, and per-step trace-norm error budget `ε`. -/
structure SegmentStep (I : Type*) [Fintype I] [DecidableEq I] where
  channel : Matrix I I ℂ → Matrix I I ℂ
  target : Matrix I I ℂ
  err : ℝ
  target_unitary : target ∈ Matrix.unitaryGroup I ℂ
  preserves_density : ∀ ρ : Matrix I I ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
    (channel ρ).PosSemidef ∧ Matrix.trace (channel ρ) = 1
  step_error : ∀ ρ : Matrix I I ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
    Matrix.traceNorm (channel ρ - target * ρ * targetᴴ) ≤ err

/-- Heterogeneous multi-segment telescoping error accumulation:
for any chronological list of density-preserving simulation segments `(Φⱼ, Uⱼ, εⱼ)` (which may
have different ancilla dimensions, segment durations, or polynomial degrees), the total
trace-norm error is at most `∑ⱼ εⱼ`. -/
theorem traceNorm_heterogeneous_stepList_le {I : Type*} [Fintype I] [DecidableEq I]
    (steps : List (SegmentStep I)) {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      (applyChannelList (steps.map SegmentStep.channel) ρ -
        composeUnitaryList (steps.map SegmentStep.target) * ρ *
          (composeUnitaryList (steps.map SegmentStep.target))ᴴ) ≤
      (steps.map SegmentStep.err).sum := by
  induction steps using List.reverseRecOn with
  | nil =>
      simp [applyChannelList, composeUnitaryList]
  | append_singleton init last ih =>
      have hdens : ∀ (l : List (SegmentStep I)) (σ : Matrix I I ℂ),
          σ.PosSemidef → Matrix.trace σ = 1 →
          (applyChannelList (l.map SegmentStep.channel) σ).PosSemidef ∧
            Matrix.trace (applyChannelList (l.map SegmentStep.channel) σ) = 1 := by
        intro l
        induction l with
        | nil => intro σ h1 h2; exact ⟨h1, h2⟩
        | cons s rest ihd =>
            intro σ h1 h2
            have hs := s.preserves_density σ h1 h2
            exact ihd (s.channel σ) hs.1 hs.2
      let ν : Matrix I I ℂ := applyChannelList (init.map SegmentStep.channel) ρ
      let V : Matrix I I ℂ := composeUnitaryList (init.map SegmentStep.target)
      let μ : Matrix I I ℂ := V * ρ * Vᴴ
      have hν : ν.PosSemidef ∧ Matrix.trace ν = 1 := hdens init ρ hρ htr
      have hch : applyChannelList ((init ++ [last]).map SegmentStep.channel) ρ = last.channel ν := by
        simp only [List.map_append, List.map_singleton, applyChannelList_append, applyChannelList, ν]
      have hu : composeUnitaryList ((init ++ [last]).map SegmentStep.target) = last.target * V := by
        simp only [List.map_append, List.map_singleton, composeUnitaryList_append,
          composeUnitaryList, Matrix.one_mul, V]
      have hsplit : last.channel ν - (last.target * V) * ρ * (last.target * V)ᴴ =
          (last.channel ν - last.target * ν * last.targetᴴ) +
            last.target * (ν - μ) * last.targetᴴ := by
        rw [Matrix.conjTranspose_mul]
        dsimp only [μ]
        noncomm_ring
      rw [hch, hu, hsplit, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hlast : Matrix.traceNorm (last.channel ν - last.target * ν * last.targetᴴ) ≤ last.err :=
        last.step_error ν hν.1 hν.2
      have hsand : Matrix.traceNorm (last.target * (ν - μ) * last.targetᴴ) ≤
          Matrix.traceNorm (ν - μ) :=
        Matrix.traceNorm_sandwich_le (l2_norm_unitary_le_one last.target_unitary)
          (by rw [Matrix.l2_opNorm_conjTranspose]; exact l2_norm_unitary_le_one last.target_unitary)
      have htri := Matrix.traceNorm_add_le
        (last.channel ν - last.target * ν * last.targetᴴ)
        (last.target * (ν - μ) * last.targetᴴ)
      linarith only [htri, hlast, hsand, ih]

/-- Construct a `SegmentStep` from a right-ancilla unitary block-discard dilation `W`. -/
def rightDiscardSegmentStep {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A]
    (W : Matrix (I × A) (I × A) ℂ) (z : A) (U : Matrix I I ℂ) (η : ℝ)
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (herr : ‖rightKraus W z z - U‖ ≤ η) : SegmentStep I where
  channel := rightDiscardChannel W z
  target := U
  err := 4 * η
  target_unitary := hU
  preserves_density := fun _ hρ htr =>
    ⟨rightDiscardChannel_posSemidef W z hρ, by rw [rightDiscardChannel_trace hW z, htr]⟩
  step_error := fun _ hρ htr =>
    traceNorm_rightDiscardChannel_sub_unitary_le_four_mul z hW hU herr hρ htr

/-- Uniform `r`-segment reset-and-discard accumulation (`4 * r * η`). -/
theorem traceNorm_uniform_discard_segments_le
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {W : Matrix (I × A) (I × A) ℂ} {U : Matrix I I ℂ} {η : ℝ} (z : A) (r : ℕ)
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (herr : ‖rightKraus W z z - U‖ ≤ η)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm ((rightDiscardChannel W z)^[r] ρ - U ^ r * ρ * (U ^ r)ᴴ) ≤
      4 * (r : ℝ) * η := by
  let s := rightDiscardSegmentStep W z U η hW hU herr
  have h := traceNorm_heterogeneous_stepList_le (List.replicate r s) hρ htr
  simp only [List.map_replicate, applyChannelList_replicate, composeUnitaryList_replicate,
    List.sum_replicate, nsmul_eq_mul, s, rightDiscardSegmentStep] at h
  linarith

/-- Full-segments plus shorter final remainder segment (`P18 c007`):
`q` identical full segments `(W_full, z_full, U_full, η_full)` followed by one shorter remainder
segment `(W_rem, z_rem, U_rem, η_rem)` (allowing distinct ancilla types `A_full` and `A_rem` and
fresh ancilla reset at every step) accumulate total trace-norm error at most
`4 * q * η_full + 4 * η_rem` against `(U_rem * U_full ^ q) ρ (U_rem * U_full ^ q)ᴴ`. -/
theorem traceNorm_full_and_remainder_discard_segments_le
    {I A_full A_rem : Type*} [Fintype I] [DecidableEq I]
    [Fintype A_full] [DecidableEq A_full] [Fintype A_rem] [DecidableEq A_rem]
    {W_full : Matrix (I × A_full) (I × A_full) ℂ} {U_full : Matrix I I ℂ} {η_full : ℝ}
    (z_full : A_full) (q : ℕ)
    (hW_full : W_full ∈ Matrix.unitaryGroup (I × A_full) ℂ)
    (hU_full : U_full ∈ Matrix.unitaryGroup I ℂ)
    (herr_full : ‖rightKraus W_full z_full z_full - U_full‖ ≤ η_full)
    {W_rem : Matrix (I × A_rem) (I × A_rem) ℂ} {U_rem : Matrix I I ℂ} {η_rem : ℝ}
    (z_rem : A_rem)
    (hW_rem : W_rem ∈ Matrix.unitaryGroup (I × A_rem) ℂ)
    (hU_rem : U_rem ∈ Matrix.unitaryGroup I ℂ)
    (herr_rem : ‖rightKraus W_rem z_rem z_rem - U_rem‖ ≤ η_rem)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      (rightDiscardChannel W_rem z_rem ((rightDiscardChannel W_full z_full)^[q] ρ) -
        (U_rem * U_full ^ q) * ρ * (U_rem * U_full ^ q)ᴴ) ≤
      4 * (q : ℝ) * η_full + 4 * η_rem := by
  let s_full := rightDiscardSegmentStep W_full z_full U_full η_full hW_full hU_full herr_full
  let s_rem := rightDiscardSegmentStep W_rem z_rem U_rem η_rem hW_rem hU_rem herr_rem
  have h := traceNorm_heterogeneous_stepList_le (List.replicate q s_full ++ [s_rem]) hρ htr
  simp only [List.map_append, List.map_replicate, List.map_singleton,
    applyChannelList_append, applyChannelList_replicate, applyChannelList,
    composeUnitaryList_append, composeUnitaryList_replicate, composeUnitaryList, Matrix.one_mul,
    List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul,
    s_full, s_rem, rightDiscardSegmentStep] at h
  linarith

/-- `SchattenOne` specialization of `traceNorm_full_and_remainder_discard_segments_le` on `Fin n`. -/
theorem schattenOne_full_and_remainder_discard_segments_le
    {n a_full a_rem : ℕ}
    {W_full : Matrix (Fin n × Fin a_full) (Fin n × Fin a_full) ℂ}
    {U_full : Matrix (Fin n) (Fin n) ℂ} {η_full : ℝ}
    (z_full : Fin a_full) (q : ℕ)
    (hW_full : W_full ∈ Matrix.unitaryGroup (Fin n × Fin a_full) ℂ)
    (hU_full : U_full ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (herr_full : ‖rightKraus W_full z_full z_full - U_full‖ ≤ η_full)
    {W_rem : Matrix (Fin n × Fin a_rem) (Fin n × Fin a_rem) ℂ}
    {U_rem : Matrix (Fin n) (Fin n) ℂ} {η_rem : ℝ}
    (z_rem : Fin a_rem)
    (hW_rem : W_rem ∈ Matrix.unitaryGroup (Fin n × Fin a_rem) ℂ)
    (hU_rem : U_rem ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (herr_rem : ‖rightKraus W_rem z_rem z_rem - U_rem‖ ≤ η_rem)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    SchattenOne
      (rightDiscardChannel W_rem z_rem ((rightDiscardChannel W_full z_full)^[q] ρ) -
        (U_rem * U_full ^ q) * ρ * (U_rem * U_full ^ q)ᴴ) ≤
      4 * (q : ℝ) * η_full + 4 * η_rem := by
  rw [schattenOne_eq_physlib_traceNorm]
  exact traceNorm_full_and_remainder_discard_segments_le z_full q hW_full hU_full herr_full
    z_rem hW_rem hU_rem herr_rem hρ htr

end Qatlib.Concepts.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound
