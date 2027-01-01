/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagPulse
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound

@[expose] public section

/-!
# An isolated join with general measured erasure

In arXiv:2504.01065v1, pp. 5–6, the measured count includes
classically selected operations only on their active records.
Here the forward circuit writes a fresh binary AND. Its recovery
may use general recorded local measurements, with unit cost for
each two-wire interaction. The phase gate itself is single-wire.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagLedger

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace (instrumentProb)
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout
open Qatlib.Papers.RiemannQITE25.MainResults.FlagPulse
open Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound (compute three_le)

/-- A forward word and fine erasure records for one isolated binary
join. No measurement basis or branch probability is specified. -/
structure Join (J : Type*) [Fintype J] where
  /-- The forward two-wire layers. -/
  writer : List Layer
  /-- Allowed phase per address of the data. -/
  phase : Pair → ℂ
  /-- The operations actually executed in each record. -/
  records : J → List Step
  /-- The writer preserves the magnitude of each address. -/
  unit : ∀ x, ‖phase x‖ = 1
  /-- A zero target is written with the conjunction of the two inputs. -/
  forward : ∀ x y t, slices (compute writer) t y x =
    if y = x ∧ t = (x.1 && x.2) then phase x else 0
  /-- No postselection is allowed, even off the code. -/
  complete : ∑ j, (branch (records j))ᴴ * branch (records j) = 1
  /-- The channel after ignoring the records restores the data. -/
  erases : Erases (fun j => branch (records j)) phase

variable {J : Type*} [Fintype J] (p : Join J)

/-- The forward word on a fresh zero is exactly the code embedding. -/
theorem clean :
    (compute p.writer).submatrix id (fun x => (x,false)) = code p.phase := by
  ext ⟨y,t⟩ x
  simpa only [slices,Matrix.of_apply,code,Matrix.submatrix_apply,id_eq,Prod.mk.injEq] using
    p.forward x y t

/-- The actual writer, one phase and the executed record induce the
desired logical operation times a record scalar, on every input. -/
theorem action (r : ℝ) (j : J) :
    branch (p.records j) * (TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) *
      (compute p.writer).submatrix id (fun x => (x,false))) =
        amplitude (branch (p.records j)) p.phase • logical r := by
  rw [clean]
  exact branch_pulse p.erases r j

/-- Forward interaction count plus the expected count on recovery. -/
def cost : ℝ :=
  p.writer.length + ∑ j, ‖amplitude (branch (p.records j)) p.phase‖ ^ 2 *
    (interactions (p.records j) : ℝ)

/-- The same cost from the instrument trace probabilities after the
forward word and the pulse of any real angle. -/
theorem charged (r : ℝ) (a : Fin 4 ≃ Pair) (b : Fin 8 ≃ Pair × Bool)
    {ρ : Matrix Pair Pair ℂ} (hρ : ρ.trace = 1) :
    let V := TensorGate (1 : Matrix Pair Pair ℂ) (Rz r) *
      (compute p.writer).submatrix id (fun x => (x,false))
    p.writer.length + ∑ j, instrumentProb (instrument p.complete a b)
      ((V * ρ * Vᴴ).submatrix b b) j * (interactions (p.records j) : ℝ) = cost p := by
  intro V
  have ht : (logical r * ρ * (logical r)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle,← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp (FlagPulse.unitary r),Matrix.one_mul,hρ]
  have hv : V * ρ * Vᴴ = code p.phase * (logical r * ρ * (logical r)ᴴ) * (code p.phase)ᴴ := by
    simp only [V,clean,transfer,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hv,probability p.complete p.erases a b _ ht,cost]

/-- Three forward interactions and a further half interaction in
expectation, irrespective of the local measurement scheme. -/
theorem minimum : 7/2 ≤ cost p := by
  have hw : Writes (slices (compute p.writer)) :=
    fun x => ⟨p.phase x, norm_ne_zero_iff.mp ((p.unit x).trans_ne one_ne_zero), p.forward x⟩
  have h₁ : (3:ℝ) ≤ p.writer.length := by exact_mod_cast three_le p.writer hw
  have h₂ := lower p.complete p.erases p.unit
  unfold cost
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.FlagLedger
