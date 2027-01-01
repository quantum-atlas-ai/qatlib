/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Regular
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise commutator measurements and removal of signed pulse scales
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Starting with Y, apply the specified outer brackets in order.
The number of additional letters is the number of brackets. -/
def nested (Y : Operator D) (xs : List (Flow D)) :=
  xs.foldl (fun Z g => ad g.gen Z) Y

/-- Appending copies of a letter acts by a power of its adjoint
derivation. -/
theorem nested_append (Y : Operator D) (xs : List (Flow D)) (g : Flow D) (n : ℕ) :
    nested Y (xs ++ List.replicate n g) = iterate g.gen n (nested Y xs) := by
  induction n with
  | zero => simp only [List.replicate_zero,List.append_nil]; rfl
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,iterate_succ,← ih]
    simp only [nested,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- A pointwise bound on every nested commutator of unscaled
summands, indexed by the number of brackets. -/
def Measured (hs : List (Flow D)) (v : D) (b : ℕ → ℝ) : Prop :=
  ∀ g ∈ hs, ∀ w : List (Flow D), (∀ f ∈ w, f ∈ hs) →
    ‖nested g.gen w v‖ ≤ b w.length

/-- Scaling the input terms neither changes the bracket count
nor introduces a multiplier of absolute value greater than one. -/
theorem remove_scales (hs xs : List (Flow D)) (Y : Operator D) {a : ℝ} (ha : |a| ≤ 1)
    (h : ∀ g ∈ xs, Fraction hs g) :
    ∃ ys : List (Flow D), ys.length = xs.length ∧ (∀ g ∈ ys, g ∈ hs) ∧
      ∃ c : ℝ, |c| ≤ 1 ∧ nested (a • Y) xs = c • nested Y ys := by
  induction xs generalizing Y a with
  | nil => exact ⟨[],rfl,by simp,a,ha,rfl⟩
  | cons g xs ih =>
    obtain ⟨f,hf,u,hu,rfl⟩ := h g List.mem_cons_self
    have hu' : |u*a| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.le).trans ha
    obtain ⟨ys,hl,hy,c,hc,e⟩ := ih (ad f.gen Y) hu' fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨f::ys,by simp [hl],?_,c,hc,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hf
      exact hy x hx
    change nested (ad (u • f.gen) (a • Y)) xs = c • nested (ad f.gen Y) ys
    rw [ad_scale,map_smul,← mul_smul,e]

/-- Profile estimates on unscaled input terms hold also for all
fractional pulses and all signed time coefficients. -/
theorem Measured.fraction {hs : List (Flow D)} {v : D} {b : ℕ → ℝ}
    (h : Measured hs v b) {g : Flow D} (hg : Fraction hs g)
    (w : List (Flow D)) (hw : ∀ f ∈ w, Fraction hs f) :
    ‖nested g.gen w v‖ ≤ b w.length := by
  obtain ⟨f,hf,a,ha,rfl⟩ := hg
  obtain ⟨ys,hl,hy,c,hc,e⟩ := remove_scales hs w f.gen ha.le hw
  change ‖nested (a • f.gen) w v‖ ≤ _
  rw [e,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,← hl]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h f hf ys hy)

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
