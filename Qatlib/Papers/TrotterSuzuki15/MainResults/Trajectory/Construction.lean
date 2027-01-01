/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The individual pulses and the source recursion are part of the witness
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- A concatenation of generators concatenates the actual
exponential products in the indicated order. -/
theorem append_words (xs ys : List (Matrix I I ℂ)) (u : ℝ) :
    suzukiExponentialWord (xs ++ ys) u =
      suzukiExponentialWord xs u * suzukiExponentialWord ys u := by
  simp only [suzukiExponentialWord,List.map_append,List.prod_append]

/-- Scaling each generator is the same as scaling the common duration. -/
theorem scale_word (xs : List (Matrix I I ℂ)) (a u : ℝ) :
    suzukiExponentialWord (xs.map fun X => a • X) u =
      suzukiExponentialWord xs (a*u) := by
  simp only [suzukiExponentialWord,List.map_map,Function.comp_def,smul_smul,mul_comm u a]

/-- The level-zero block is the forward and reverse product of
half-time exponentials W₂ from page 2. -/
theorem base_word (hs : List (Matrix I I ℂ)) (u : ℝ) :
    suzukiExponentialWord (recursiveSuzukiGenerators hs 0) u =
      suzukiExponentialWord hs (u/2) * suzukiExponentialWord hs.reverse (u/2) := by
  rw [recursiveSuzukiGenerators,append_words,scale_word,scale_word,
    show (1/2 : ℝ)*u = u/2 by ring]

/-- The very same blocks satisfy the displayed five-part recursion
on page 2 with p = k+1, including the middle negative time. -/
theorem step_word (hs : List (Matrix I I ℂ)) (k : ℕ) (u : ℝ) :
    let W := suzukiExponentialWord (recursiveSuzukiGenerators hs k)
    let a := recursiveSuzukiScale k
    suzukiExponentialWord (recursiveSuzukiGenerators hs (k+1)) u =
      W (a*u)^2 * W ((1-4*a)*u) * W (a*u)^2 := by
  simp only [recursiveSuzukiGenerators,append_words,scale_word,sq,mul_assoc]

/-- The segment coefficient agrees with the source parameter sₚ. -/
theorem source_scale (k : ℕ) :
    recursiveSuzukiScale k = 1 / (4 - (4:ℝ)^(1/(2*((k:ℝ)+1)+1))) := by
  simp only [recursiveSuzukiScale,show 2*((k:ℝ)+1)+1 = 2*k+3 by ring,one_div]

/-- All factors of the final product are unitaries at real times
on individual input summands. The absolute pulse fraction is strictly
below one even in the innermost signed block. -/
theorem pulses (hs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ) (r : ℕ)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) :
    ∀ U ∈ recursiveSuzukiWord hs k t r, U ∈ Matrix.unitaryGroup I ℂ ∧
      ∃ X ∈ hs, ∃ a : ℝ, |a| < 1 ∧ U = NormedSpace.exp (((t/r)*a) • X) := by
  intro U hu
  obtain ⟨ys,hy,hu⟩ := List.mem_flatten.mp hu
  rw [(List.mem_replicate.mp hy).2] at hu
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hu
  obtain ⟨X,hx,a,ha,rfl⟩ := letters hs k _ hb
  rw [smul_smul]
  exact ⟨general_trotter_exp_unitary _ _ (hskew _ hx),X,hx,a,ha,rfl⟩

/-- Joint error, implementation and exact cost conditions of Eqs. (2)
and (3), for the single segmented recursive exponential list. -/
def Simulates (hs : List (Matrix I I ℂ)) (v : Space I) (k r : ℕ) (t ε : ℝ) : Prop :=
  let w := recursiveSuzukiWord hs k t r
  w.prod ∈ Matrix.unitaryGroup I ℂ ∧ w.length = r*(2*hs.length*5^k) ∧
  (∀ U ∈ w, U ∈ Matrix.unitaryGroup I ℂ ∧
    ∃ X ∈ hs, ∃ a : ℝ, |a| < 1 ∧ U = NormedSpace.exp (((t/r)*a) • X)) ∧
  ‖onState v (NormedSpace.exp (t • hs.sum) - w.prod)‖ ≤ ε

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
