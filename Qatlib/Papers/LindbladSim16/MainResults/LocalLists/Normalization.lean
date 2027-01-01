/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalLists.Build

@[expose] public section

/-!
# Two exact reductions of arbitrary local input in the original norm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalLists

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
  (Supported dictionary width combine represent)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D n k m p q r : ℕ} {v : Fin D ≃ Reg n}

/-- Polynomial in n at fixed k, independent of both input lengths. -/
def overhead (n k : ℕ) : ℕ := 4^k+width n k*(4^k)^2

theorem overhead_real (n k : ℕ) :
    (overhead n k:ℝ) = (4:ℝ)^k + width n k*((4:ℝ)^k)^2 := by
  unfold overhead
  push_cast
  rfl

namespace Data

variable (L : Data v k p m)

/-- Keep every original jump label. Even with an unbounded number
of Hamiltonian terms, the common width depends only on n and k,
and the factor on the local norm depends only on k. -/
theorem original :
    ∃ R : Lists D m (width n k), Form v R ∧ R.spec = L.spec ∧
      R.scale ≤ ((4:ℝ)^k)^2 * L.size := by
  obtain ⟨c,hc,hb⟩ := L.energy_row
  obtain ⟨C,hC,ha⟩ := L.jump_rows
  have hh : (combine (dictionary v k) c).IsHermitian := hc.symm ▸ L.spec.hermitian
  refine ⟨build v k c hh C,form _ _ _ _ _,spec_eq ((hamiltonian _ _ _ _ _).trans hc)
    ((jumps _ _ _ _ _).trans hC),?_⟩
  rw [scale,size,mul_add]
  refine add_le_add (hb.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))) ha
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)

/-- Compress also the jumps. Their positive gain, full generator
and exact flow are all preserved. The list sizes and the scale
overhead are independent of both original term counts. -/
theorem compressed :
    ∃ R : Lists D (width n k) (width n k), Form v R ∧ R.spec.ham = L.spec.ham ∧
      gain R.spec.jump = gain L.jump ∧ R.spec.generator = L.spec.generator ∧
      (∀ t (ht : 0 ≤ t), R.spec.flow t ht = L.spec.flow t ht) ∧
      R.scale ≤ overhead n k * L.size := by
  obtain ⟨c,hc,hb⟩ := L.energy_row
  obtain ⟨C,hC,ha⟩ := L.reduced_jumps
  have hh : (combine (dictionary v k) c).IsHermitian := hc.symm ▸ L.spec.hermitian
  let R := build v k c hh C
  have he : R.spec.ham = L.spec.ham := (hamiltonian _ _ _ _ _).trans hc
  have hg : gain R.spec.jump = gain L.spec.jump :=
    (congrArg gain (jumps _ _ _ _ _)).trans hC
  refine ⟨R,form _ _ _ _ _,he,hg,JumpFactor.generator_eq he hg,
    fun _ ht => JumpFactor.flow_eq he hg ht,?_⟩
  unfold R
  rw [scale,size,overhead_real,mul_add]
  apply add_le_add
  · exact hb.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · rw [←mul_assoc] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Data

end Qatlib.Papers.LindbladSim16.MainResults.LocalLists
