/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.IdleRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All initialized branches remain scalar throughout the dilation

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}
variable {D : ℕ} {A B : Type} {F G : Gate A D}


namespace Indication

variable [Fintype A] [DecidableEq A]

/-- Two disjoint ancillary frames preserve the scalar property of the initialized blocks. -/
theorem blank_pair [Fintype B] [DecidableEq B] {K : Gate B D} {z : A} {w : B}
    (h : BlankIdle F z) (k : BlankIdle K w) : BlankIdle (fresh F K) (z,w) := by
  rintro ⟨a,b⟩
  obtain ⟨p,hp⟩ := h a
  obtain ⟨q,hq⟩ := k b
  exact ⟨q*p,by rw [fresh_entry,hp,hq,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul]⟩

/-- The property holds at arbitrary repetition count with every possible record retained. -/
theorem blank_series {z : A} (h : BlankIdle F z) (n : ℕ) :
    BlankIdle (series F n) (fun _ => z) := by
  induction n with
  | zero =>
    rw [series]
    exact fun a => idle_one _ _ a _
  | succ n ih =>
    intro a
    exact blank_pair h ih (a 0,fun i => a i.succ)

set_option synthInstance.maxSize 4096

/-- The additional dilution qubit has no controlled action on the data. -/
theorem blank_batch (t : ℝ) (n : ℕ) :
    BlankIdle (batch (scalarLists.rows t) none (zeroLabel 1 1) n)
      (initial none (zeroLabel 1 1) n) := by
  apply blank_pair (blank_series (blank_row t) n)
  intro a
  exact idle_tensor _ _ a false

/-- Every block of the output column remains scalar after the two reflections. -/
theorem idle_amplified {z : A} {ok : A → Bool}
    {Z : Matrix (A × Fin D) (Fin D) ℂ}
    (h : Prepared F (encodingFiber z) Z (indicator D ok))
    (hg : Zᴴ * Z = (c : ℂ) • (1 : Operator D)) (hb : BlankIdle F z) :
    BlankIdle (full F z ok) z := by
  have he : Z = (2:ℂ) • (indicator D ok * (F * encodingFiber (I := Fin D) z)) := by
    rw [h.half,smul_smul]
    norm_num
  have hd : 1 - Zᴴ * Z = (1-(c:ℂ)) • (1 : Operator D) := by
    rw [hg,sub_smul,one_smul]
  have hu := amplify_columns h.unitary h.initial h.test h.half
  rw [hd,he,Matrix.mul_smul,Matrix.mul_one] at hu
  intro a
  obtain ⟨w,hw⟩ := hb a
  let k : ℂ := (if ok a then 2 else 0) + (1-(c:ℂ))
  refine ⟨k*w,?_⟩
  rw [← smul_smul,← hw]
  ext x y
  have heq := congrFun (congrFun hu (a,x)) y
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,indicator_mul,
    fiber_action] at heq
  simp only [entry,full,Matrix.smul_apply,smul_eq_mul,heq,k]
  split <;> ring

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
