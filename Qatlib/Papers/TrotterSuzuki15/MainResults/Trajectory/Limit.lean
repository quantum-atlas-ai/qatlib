/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of all prefix expansions at finite physical time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- A uniform finite Taylor remainder estimate for a product of
skew-Hermitian conjugations. It implies convergence for every time,
regardless of the dimensions or sizes of the matrix entries. -/
theorem remainder (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ) (t : ℝ)
    {M : ℝ} (h : ∀ X ∈ xs, Xᴴ = -X ∧ ‖X‖ ≤ M) :
    ‖pfConjWord xs B t - pfConjTrunc xs B n t‖ ≤
      weight (xs.length*(2*M*|t|)) n * ‖B‖ := by
  induction xs with
  | nil =>
    cases n with
    | zero => simp [pfConjWord,pfConjTrunc,weight]
    | succ n =>
      have e : pfConjTrunc [] B (n+1) t = B := by
        rw [pfConjTrunc,Fin.sum_univ_succ]
        simp [pfConjCoeff]
      simp [e,pfConjWord,weight]
  | cons X xs ih =>
    obtain ⟨ha,hb⟩ := h X List.mem_cons_self
    have ht : ∀ Y ∈ xs, Yᴴ = -Y ∧ ‖Y‖ ≤ M := fun Y hy =>
      h _ (List.mem_cons_of_mem X hy)
    rw [pfConjWord_remainder_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,← split_weight,add_mul,Finset.sum_mul]
    refine (norm_add_le _ _).trans <| add_le_add
      ((pfConjExp_norm_skew _ _ _ ha).trans (ih ht)) ?_
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_
    exact split_bound xs X B ha hb (fun Y hy => (ht Y hy).2) j (n-j.val) t

/-- Any letter norm is bounded by the total word mass. -/
theorem letter_le_mass (xs : List (Matrix I I ℂ)) {X : Matrix I I ℂ} (hx : X ∈ xs) :
    ‖X‖ ≤ suzukiMass xs := by
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨X,hx,rfl⟩)
  intro y hy
  obtain ⟨Z,_,rfl⟩ := List.mem_map.mp hy
  exact norm_nonneg Z

/-- The prefix polynomial converges to the actual conjugation word
at all real times. No analyticity assumption is imposed on the state. -/
theorem trunc_limit (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (t : ℝ)
    (h : ∀ X ∈ xs, Xᴴ = -X) :
    Tendsto (fun n => pfConjTrunc xs B n t) atTop (𝓝 (pfConjWord xs B t)) := by
  let M := suzukiMass xs
  have hm (X) (hx : X ∈ xs) : ‖X‖ ≤ M :=
    letter_le_mass xs hx
  have hw := (weight_zero (xs.length*(2*M*|t|))).mul_const ‖B‖
  rw [zero_mul] at hw
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hw
  rw [norm_sub_rev]
  exact remainder xs B n t fun X hx => ⟨h X hx,hm _ hx⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
