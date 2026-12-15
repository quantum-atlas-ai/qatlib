/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.QSVT
public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.ParallelQSVT

@[expose] public section

/-!
# Boolean control of an alternating phase sequence

The parity rule in [Gilyén et al.](https://arxiv.org/pdf/1806.01838v1), Lemma 19,
uses one controlled data operation only when the alternating sequence has odd length.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.LCU

namespace Qatlib.Papers.QSingValue19.MainResults

variable {H : Type} [Fintype H] [DecidableEq H]

/-- With every phase disabled, the alternating oracle sequence reduces to the identity
at even length and the initial oracle at odd length. -/
theorem trivial_phase_alternation (U P Q : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (n : ℕ) :
    phasedAlternating U P Q 1 (List.replicate n 1) =
      if n % 2 = 0 then 1 else U := by
  induction n generalizing U P Q with
  | zero => simp [phasedAlternating]
  | succ n ih =>
    have adj : Uᴴ ∈ Matrix.unitaryGroup H ℂ := by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        using (Matrix.mem_unitaryGroup_iff.mp hU)
    have cancel : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [List.replicate_succ, phasedAlternating, phaseRotation_one, Matrix.one_mul,
        ih Uᴴ Q P adj]
    by_cases hn : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hn, hs, cancel]

/-- At the projected-phase macro level, control the rotations and control only the first data
operation when the sequence length is odd. The tail retains alternating data operations. -/
noncomputable def controlledPhaseSequence (U P Q : Matrix H H ℂ) :
    List ℂ → Matrix (Bool × H) (Bool × H) ℂ
  | [] => 1
  | z :: zs =>
      select (fun b : Bool => phaseRotation Q (if b then z else 1)) *
        select (fun b : Bool => if b = true ∨ (zs.length + 1) % 2 = 0 then U else 1) *
        select (fun b : Bool => phasedAlternating Uᴴ Q P 1
          (if b then zs else List.replicate zs.length 1))

/-- The additional control construction of Lemma 19 implements the original alternating
phase operator on the enabled branch and the identity on the disabled branch. -/
theorem controlled_phase_sequence_eq (U P Q : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (zs : List ℂ) :
    controlledPhaseSequence U P Q zs =
      select (fun b : Bool => if b then phasedAlternating U P Q 1 zs else 1) := by
  cases zs with
  | nil => simp [controlledPhaseSequence, phasedAlternating, parallel_select_one]
  | cons z zs =>
    rw [controlledPhaseSequence, parallel_select_mul, parallel_select_mul]
    congr 1
    funext b
    cases b
    · have adj : Uᴴ ∈ Matrix.unitaryGroup H ℂ := by
        apply Matrix.mem_unitaryGroup_iff'.mpr
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          using (Matrix.mem_unitaryGroup_iff.mp hU)
      have cancel : U * Uᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
      simp only [Bool.false_eq_true, false_or, ite_false, phaseRotation_one, Matrix.one_mul]
      rw [trivial_phase_alternation Uᴴ Q P adj]
      by_cases hn : zs.length % 2 = 0
      · have hs : (zs.length + 1) % 2 ≠ 0 := by omega
        simp [hn, hs]
      · have hs : (zs.length + 1) % 2 = 0 := by omega
        simp [hn, hs, cancel]
    · simp [phasedAlternating]

end Qatlib.Papers.QSingValue19.MainResults
