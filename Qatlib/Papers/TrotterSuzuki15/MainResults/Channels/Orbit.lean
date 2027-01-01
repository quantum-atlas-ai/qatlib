/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ClosedSum
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attained heights for the actual input sequence
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- The whole family of normalized states belongs to one fixed
Hilbert space. Only the selected test channel depends on n. -/
def state (n : ℕ) := channel n (inputState (pos n) (small n))

/-- A common-domain representative of each exact trajectory. -/
def path (n : ℕ) (s : ℝ) : Domain :=
  DFinsupp.single n (orbit (initial (pos n) (small n)) s)

/-- The physical inputs are normalized. -/
theorem unit (n : ℕ) : ‖state n‖ = 1 := by rw [state,channel_norm,state_norm]

/-- Exact evolution of every input in the fixed representation
stays inside the common algebraic domain for all real times. -/
theorem on_path (n : ℕ) (s : ℝ) : evolution s (state n) = embed (path n s) := by
  rw [state,evolution,action_one,inputState,target_test,path,embed_one]
  rfl

/-- The initial point belongs to the common domain as well. -/
theorem start (n : ℕ) : state n = embed (path n 0) := by
  rw [← on_path,target_data.1.2.1]

/-- On a single channel the fixed generator has precisely that
component's physical image norm. -/
theorem image_norm (i : Fin 3) (n : ℕ) (s : ℝ) :
    ‖embed (generator i (path n s))‖ =
    ‖basis (width n) i (orbit (initial (pos n) (small n)) s)‖ := by
  rw [generator,path,stack_one,embed_one,channel_norm]
  exact UniformSpace.Completion.norm_coe _

/-- All exact trajectory measurements used in the height y.
Taking m=2 or m=3 gives the active and full-basis readings. -/
def measured (n m : ℕ) : Set ℝ :=
  ⋃ i ∈ {i : Fin 3 | i.val < m}, (fun s => ‖embed (generator i (path n s))‖) '' Icc 0 clock

/-- The full measurement set agrees with the component
measurement set before taking any supremum. -/
theorem measured_eq (n m : ℕ) :
    measured n m = measurements (initial (pos n) (small n)) m := by
  simp only [measured,measurements,image_norm]

/-- The true maximum y on the nth state and chosen index set. -/
def heightAt (n m : ℕ) := sSup (measured n m)

/-- Both readings of y are genuine attained maxima in the
same fixed representation. -/
theorem attained (n : ℕ) (hm : 0 < m) : IsGreatest (measured n m) (heightAt n m) := by
  rw [heightAt,measured_eq]
  exact height_greatest _ hm

/-- The exact values of y are those of the nth packet problem. -/
theorem height_eq (n m : ℕ) :
    heightAt n m = height (initial (pos n) (small n)) m := by
  rw [heightAt,measured_eq]
  rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
