/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.RouteTransport
public import Qatlib.Papers.BndErrSearch03.MainResults.Flag

@[expose] public section

/-!
# Substitution of query algorithms for bounded-error tests

The recursive cost in [HoyerMoscaDeWolf2003, p. 8] uses a single
coherent invocation of a selected child. Here the substitution
operates on every primitive of the actual verifier circuit, including
inverse calls and all fresh tensor-product repetitions.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {L R S T : Type} [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- A fixed Boolean readout may be written reversibly at no query cost. -/
theorem Routes.write {q : ℕ} {U : (L → Bool) → Gate R} (h : Routes q U)
    (b : R → Bool) : Routes q (fun x => writeGate b (U x)) := by
  have hk := h.onLeft Bool
  have hp : Routes 0 (fun _ : L → Bool => permMatrix (writeBit b)) :=
    free _ (permMatrix_unitary (writeBit_involutive b))
  simpa only [writeGate, zero_add] using hp.mul hk

/-- Replace all oracle tests, including adjoints and fresh repetitions,
by equal-length padded child algorithms. The resulting operator on the
full workspace costs the product of the two query counts. -/
theorem Uses.routes {I W : Type} [Fintype W] [DecidableEq W]
    {V : Verifier (L → Bool) I W} {U : (L → Bool) → Gate R} {q n : ℕ}
    (h : Uses V U n) (hv : ∀ i, Routes q (fun x => V.gate x i)) :
    Routes (n * q) U := by
  induction h with
  | free A ha =>
    rw [zero_mul]
    exact Routes.free A ha
  | lookup a =>
    rw [one_mul]
    exact Routes.select (fun i x => V.gate x (a i)) fun i => hv (a i)
  | batch a m =>
    exact Routes.select (fun i x => parallelCheck m (V.gate x (a i)))
      fun i => (hv (a i)).copies m
  | adjoint _ ih => exact ih.adjoint
  | mul _ _ ih ik =>
    rw [add_mul]
    exact ih.mul ik
  | tensor _ _ ih ik =>
    rw [add_mul]
    exact ih.tensor ik
  | copies m _ ih =>
    rw [mul_assoc]
    exact ih.copies m

/-- Appending a fresh output bit does not alter the probability of any
event read through that bit. -/
theorem write_measure (U : Gate R) (seed : R) (b : R → Bool) (g : Bool → Bool) :
    mass (fun z => writeGate b U z (seed,false)) (fun z => g z.2) =
    mass (fun r => U r seed) (fun r => g (b r)) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_bool, write_entry]
  cases hb : b r <;> simp

omit [DecidableEq R] in
/-- A circuit preserving a spectator register has the original event law
on the active register, independently of the spectator basis label. -/
theorem spectator_measure (U : Gate R) (seed : R) (y : S) (g : R → Bool) :
    mass (fun z => TensorGate U (1 : Gate S) z (seed,y)) (fun z => g z.1) =
    mass (fun r => U r seed) g := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single y]
  · simp [tensorGate_apply]
  · intro s _ hs
    simp [tensorGate_apply, hs]
  simp

end Qatlib.Papers.BndErrSearch03.MainResults.Search
