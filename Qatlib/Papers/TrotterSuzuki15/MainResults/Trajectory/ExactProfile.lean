/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Diagonal
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Nested
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact trajectory profile at each finite order of the number expansion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The exact trajectory stays in the same low subspace. Each order
thus has the geometric majorant as soon as the cutoff contains all
the intermediate levels. -/
theorem beta_low {m D : ℕ} {v : State} (hv : Low m v) (hn : ‖v‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (hd : m+2*j+2 ≤ D) :
    beta (oscillatorGenerators D) (cut D v) t j ≤ (2:ℝ)^j * ((m:ℝ)+2) := by
  have hl : 0 < (oscillatorGenerators D).length := by rw [generators]; simp
  obtain ⟨w,⟨hw,hm⟩,s,_,he⟩ := mem_iUnion₂.mp
    (beta_attained (oscillatorGenerators D) (cut D v) j hl ht)
  rw [← he]
  cases w with
  | nil => simp at hw
  | cons B w =>
    have hlen := Nat.succ.inj hw
    rw [← hlen]
    refine nested_finite (m := m) ?_ ?_ (hm B List.mem_cons_self) w
      (fun Y hy => hm Y (List.mem_cons_of_mem _ hy)) (by omega)
    · rw [target_pad hv (by omega)]
      exact hv.diagonal s
    rw [← norm_pad D,target_pad hv (by omega),(target s).norm_map]
    exact hn

/-- For the two normalized oscillator generators each norm is bounded by
the cutoff dimension. The measured height bound remains independent of D. -/
theorem active_norm {D : ℕ} {X : Op D} (hx : X ∈ oscillatorGenerators D) : ‖X‖ ≤ D := by
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact potential_norm D
  exact kinetic_norm D

/-- The same bound holds for the scaled, signed recursive letters. -/
theorem letter_norm {D : ℕ} {X : Op D} (hx : Letter (oscillatorGenerators D) X) :
    ‖X‖ ≤ D := by
  obtain ⟨Y,hy,a,ha,rfl⟩ := hx
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans (active_norm hy)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
