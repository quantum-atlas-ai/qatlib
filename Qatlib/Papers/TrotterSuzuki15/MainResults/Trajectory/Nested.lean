/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Symplectic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured nested brackets on the interior of the oscillator cutoff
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


variable {m D : ℕ} {v : State}

/-- Any active generator can enlarge the support by at most two. -/
theorem active_low {X : Op D} (hx : X ∈ oscillatorGenerators D)
    (hv : Low m v) (hd : m+2 ≤ D) : Low (m+2) (lift X v) := by
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact local_potential.low hv hd
  exact local_kinetic.low hv hd

/-- Replacing a seed in a nested word requires equality on the
enlarged core containing every intermediate action to its right. -/
theorem substitute (w : List (Op D)) (hw : ∀ X ∈ w, X ∈ oscillatorGenerators D)
    (hv : Low m v) (hd : m+2*w.length ≤ D) (A B : Op D) (c : ℂ)
    (h : ∀ z : State, Low (m+2*w.length) z → lift A z = c • lift B z) :
    lift (pfNestedCommList (A::w)) v = c • lift (pfNestedCommList (B::w)) v := by
  induction w generalizing A B with
  | nil => exact h v hv
  | cons X xs ih =>
    have hx := hw X List.mem_cons_self
    have hl : m + 2 * (X::xs).length = m + 2*xs.length + 2 := by
      rw [List.length_cons]; omega
    rw [hl] at h hd
    change lift (pfNestedCommList (pfComm X A::xs)) v =
      c • lift (pfNestedCommList (pfComm X B::xs)) v
    refine ih (fun Y hy => hw Y (List.mem_cons_of_mem _ hy)) (by omega) _ _ ?_
    intro z hz
    have ht := active_low hx hz hd
    rw [pfComm,pfComm,lift_sub,lift_sub,lift_mul,lift_mul,lift_mul,lift_mul,
      h z (hz.mono (by omega)),h _ ht,map_smul,smul_sub]

/-- The state bound 2^j (m+2) on all j-bracket words holds uniformly
over every larger dimension when m+2j+2 levels are retained. -/
theorem nested_action (w : List (Op D)) (hw : ∀ X ∈ w, X ∈ oscillatorGenerators D)
    (hv : Low m v) (hn : ‖v‖ ≤ 1) (hd : m+2*w.length+2 ≤ D)
    {B : Op D} (hb : B ∈ directions D) :
    ‖lift (pfNestedCommList (B::w)) v‖ ≤ 2^w.length * ((m:ℝ)+2) := by
  induction w generalizing B with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul]
    exact direction_action hv hn (by simpa using hd) hb
  | cons X xs ih =>
    rw [List.length_cons] at hd
    have hx := hw X List.mem_cons_self
    have hm : ∀ Y ∈ xs, Y ∈ oscillatorGenerators D :=
      fun Y hy => hw Y (List.mem_cons_of_mem _ hy)
    obtain ⟨Z,hz,c,hc,he⟩ := bracket_rule hx hb
    have hsub := substitute xs hm hv (by omega) (pfComm X B) Z c
      (fun z h => he h (by omega))
    change ‖lift (pfNestedCommList (pfComm X B::xs)) v‖ ≤ 2^(xs.length+1) * ((m:ℝ)+2)
    rw [hsub,norm_smul,pow_succ',mul_assoc]
    exact mul_le_mul hc (ih hm (by omega) hz) (norm_nonneg _) (by norm_num)

/-- The stated bound in the finite-dimensional physical coordinates. -/
theorem nested_finite {z : Space (Fin D)} (hv : Low m (pad D z)) (hn : ‖z‖ ≤ 1)
    {B : Op D} (hb : B ∈ oscillatorGenerators D)
    (w : List (Op D)) (hw : ∀ X ∈ w, X ∈ oscillatorGenerators D)
    (hd : m+2*w.length+2 ≤ D) :
    ‖onState z (pfNestedCommList (B::w))‖ ≤ 2^w.length * ((m:ℝ)+2) := by
  have hy : B ∈ directions D := by
    simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> simp [directions]
  have h := nested_action w hw hv (by rwa [norm_pad]) hd hy
  rwa [norm_lift,cut_pad] at h

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
