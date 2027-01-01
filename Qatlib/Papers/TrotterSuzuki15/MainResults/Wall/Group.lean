/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Connection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The specified unitary groups and their common Lie restrictions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}

/-- A strongly continuous unitary group realizing a specified
operator on the dense common test space. Invariance of that
test space under the group is an independent condition. -/
def Realizes (A : Operator (Test δ)) (U : ℝ → Gate Ambient) :=
  (∀ z, Continuous (fun t => U t z)) ∧ (∀ z, U 0 z = z) ∧
    (∀ s t z, U (s+t) z = U s (U t z)) ∧
    ∀ w : Test δ, HasDerivAt (fun t => U t (w.val : Ambient)) ((A w).val : Ambient) 0

/-- A specified ambient flow realizes every restriction of
its generator to the common test space. -/
theorem realization {A : Operator (Test δ)} (F : Flow Packet)
    (h : ∀ w : Test δ, F.gen w.val = (A w).val) :
    Realizes A (fun s => extend (F.act s)) := by
  refine ⟨F.generated.continuous,F.generated.zero,F.generated.add,fun w => ?_⟩
  rw [← h]
  exact F.generated.origin _

/-- The forward physical translation on the ambient space. -/
def right (s : ℝ) : Gate Ambient := extend (translation s)

/-- The inverse translation after the prescribed change of gauge. -/
def left (hd : 0 < δ) (s : ℝ) : Gate Ambient :=
  ((wrap hd).symm.trans (right (-s))).trans (wrap hd)

/-- Exact evolution multiplies by exp(itx). -/
def target (s : ℝ) : Gate Ambient := extend (evolve id contDiff_id s)

/-- The central direction exponentiates to a uniform phase. -/
def commonPhase (s : ℝ) : Gate Ambient := extend (evolve (fun _ => 1) contDiff_const s)

/-- The global shift realizes the first active derivative. -/
theorem right_realizes (δ : ℝ) : Realizes (forward δ) right :=
  realization drift (fun _ => rfl)

/-- The global multiplier realizes the sum. -/
theorem target_realizes (δ : ℝ) : Realizes (forward δ + backward δ) target := by
  rw [sum]
  exact realization (scalarFlow id contDiff_id) (fun _ => rfl)

/-- The central unitary realizes the third basis element. -/
theorem global_realizes (δ : ℝ) : Realizes (central δ) commonPhase := by
  refine realization (scalarFlow (fun _ => 1) contDiff_const) (fun w => ?_)
  apply Packet.ext
  intro x
  change ((1:ℝ):ℂ)*Complex.I*w.val x = Complex.I*w.val x
  rw [Complex.ofReal_one,one_mul]

/-- On all ambient states the second pulse is a conjugate of
the inverse translation by the same fixed unitary. -/
theorem left_apply (hd : 0 < δ) (s : ℝ) (z : Ambient) :
    left hd s z = wrap hd (right (-s) ((wrap hd).symm z)) := rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
