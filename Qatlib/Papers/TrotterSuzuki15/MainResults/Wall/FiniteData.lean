/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A complete finite Lie presentation and the specified ambient groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- A presentation of the source problem on a common dense
operator domain. The active groups are specified individually.
This predicate deliberately separates the algebraic restrictions
from invariance under the exponentials. -/
def Presented (hd : 0 < δ) (hb : δ ≤ 1) :=
  DenseRange (includeTest δ) ∧ LinearIndependent ℝ (basis δ) ∧
  (∀ i : Fin 3, Skew (basis δ i) ∧ Realizes (basis δ i) (groups hd i)) ∧
  (∀ i j, ad (basis δ i) (basis δ j) = ∑ k, rows i j k • basis δ k) ∧
  Trajectory.rowMax rows = 1 ∧
  (∀ G, Factor hd G ↔ ∃ i : Fin 2, ∃ s : ℝ, G = groups hd i.castSucc s) ∧
  (basis δ 0 + basis δ 1 = fieldOp δ) ∧
  Realizes (basis δ 0 + basis δ 1) target ∧
  (∀ U, Realizes (basis δ 0 + basis δ 1) U → U = target) ∧
  ‖inputState hd hb‖ = 1 ∧
  (∀ s : ℝ, target s (inputState hd hb) = includeTest δ (orbit (initial hd hb) s)) ∧
  (∀ s : ℝ, ‖ad (basis δ 0) (basis δ 1) (orbit (initial hd hb) s)‖ = 1) ∧
  (∀ j : ℕ, 2 ≤ j → IsGreatest (readings (initial hd hb) j) 0) ∧
  (∀ n : ℕ, 0 < n → IsGreatest (measurements (initial hd hb) n) (height (initial hd hb) n))

/-- The real-duration physical factors come from exactly the
first two specified basis groups. -/
theorem active_iff (hd : 0 < δ) (G : Gate Ambient) :
    Factor hd G ↔ ∃ i : Fin 2, ∃ s : ℝ, G = groups hd i.castSucc s := by
  rw [factor_iff]
  constructor
  · rintro ⟨s,h|h⟩
    · exact ⟨0,s,h⟩
    exact ⟨1,s,h⟩
  rintro ⟨i,s,h⟩
  fin_cases i
  · exact ⟨s,.inl h⟩
  exact ⟨s,.inr h⟩

/-- All finite Lie, orbit, measurement and input conditions hold
for the same specified two active physical groups. -/
theorem presented (hd : 0 < δ) (hb : δ ≤ 1) : Presented hd hb :=
  ⟨ambient_dense hd,independent hd hb,fun i => ⟨basis_skew δ i,basis_realized hd i⟩,
   table δ,beta,active_iff hd,sum δ,target_realizes δ,fun _ => unique_target hd,
   state_norm hd hb,target_test _,
   nontrivial _ (initial_norm hd hb),fun _ => attained_zero _,fun _ => height_greatest _⟩

/-- Any list that is too short fails on the same normalized
input, independently of all signed durations and global phase. -/
theorem impossible (hd : 0 < δ) (hb : δ ≤ 1) (xs : List (Gate Ambient))
    (hw : ∀ G ∈ xs, Factor hd G) (hl : (xs.length:ℝ)*δ < 1/8)
    (c : ℂ) (hc : ‖c‖ = 1) :
    1/16 < ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖ :=
  lt_of_not_ge fun h => hl.not_ge (necessary hd hb xs hw hc h)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
