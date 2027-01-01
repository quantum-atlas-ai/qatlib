/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The recursive generators and unscaled commutator words
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- One input generator multiplied by a possibly negative fractional
duration. Zero terms and repeated generators are allowed. -/
def Letter (hs : List (Matrix I I ℂ)) (X : Matrix I I ℂ) :=
  ∃ Y ∈ hs, ∃ a : ℝ, |a| < 1 ∧ X = a • Y

omit [Fintype I] [DecidableEq I] in
/-- Rescaling by an absolute value at most one preserves admissibility. -/
theorem Letter.scale {hs : List (Matrix I I ℂ)} {X : Matrix I I ℂ}
    (h : Letter hs X) {u : ℝ} (hu : |u| ≤ 1) : Letter hs (u • X) := by
  obtain ⟨Y,hy,a,ha,rfl⟩ := h
  exact ⟨Y,hy,u*a,by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans_lt ha,
    (mul_smul u a Y).symm⟩

/-- Every generator in the five-block recursion is an admissible
input generator, including the middle negative-time block. -/
theorem letters (hs : List (Matrix I I ℂ)) (k : ℕ) :
    ∀ X ∈ recursiveSuzukiGenerators hs k, Letter hs X := by
  induction k with
  | zero =>
    intro X hx
    rw [recursiveSuzukiGenerators,List.mem_append] at hx
    rcases hx with hx|hx <;> obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hx
    · exact ⟨Y,hy,1/2,by norm_num,rfl⟩
    exact ⟨Y,List.mem_reverse.mp hy,1/2,by norm_num,rfl⟩
  | succ k ih =>
    obtain ⟨hl,hr⟩ := recursiveSuzukiScale_bounds k
    have mapBound {u : ℝ} (hu : |u| ≤ 1) {X : Matrix I I ℂ}
        (hx : X ∈ (recursiveSuzukiGenerators hs k).map (fun Y => u • Y)) : Letter hs X := by
      obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hx
      exact (ih Y hy).scale hu
    have ha : |recursiveSuzukiScale k| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hb : |1-4*recursiveSuzukiScale k| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    intro X hx
    simp only [recursiveSuzukiGenerators,List.mem_append] at hx
    rcases hx with (((h|h)|h)|h)|h
    · exact mapBound ha h
    · exact mapBound ha h
    · exact mapBound hb h
    · exact mapBound ha h
    exact mapBound ha h

omit [DecidableEq I] in
/-- Ratios from all the pulses in a nested commutator multiply to
one scalar of absolute value at most one. Its unscaled word uses
exactly as many brackets and only inputs from the original sum. -/
theorem strip_scales (hs w : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    {a : ℝ} (ha : |a| ≤ 1) (h : ∀ X ∈ w, Letter hs X) :
    ∃ z : List (Matrix I I ℂ), z.length = w.length ∧ (∀ Y ∈ z, Y ∈ hs) ∧
    ∃ b : ℝ, |b| ≤ 1 ∧
      pfNestedCommList ((a • B)::w) = b • pfNestedCommList (B::z) := by
  induction w generalizing a B with
  | nil => exact ⟨[],rfl,by simp,a,ha,rfl⟩
  | cons X xs ih =>
    obtain ⟨Y,hy,u,hu,rfl⟩ := h X List.mem_cons_self
    have hmul : |u*a| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.le).trans ha
    obtain ⟨z,hz,hm,b,hb,he⟩ := ih (pfComm Y B) hmul fun A hA =>
      h _ (List.mem_cons_of_mem _ hA)
    refine ⟨Y::z,by simp [hz],?_,b,hb,?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl|hA
      · exact hy
      exact hm _ hA
    change pfNestedCommList (pfComm (u • Y) (a • B) :: xs) =
      b • pfNestedCommList (pfComm Y B :: z)
    have hc : pfComm (u • Y) (a • B) = (u*a) • pfComm Y B := by
      simp only [pfComm,mul_smul_comm,smul_mul_assoc,smul_sub,mul_smul]
      rw [smul_comm a u]
    rw [hc,he]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
