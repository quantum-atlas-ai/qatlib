/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regrouping the finite homogeneous terms of a product

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The triangular sum may be grouped by the degree contributed by
the rightmost word, even for a noncommutative coefficient product. -/
theorem triangle {E : Type} [AddCommMonoid E] (n : ℕ) (f : ℕ → ℕ → E) :
    ∑ m ∈ Finset.range n, ∑ ij ∈ Finset.antidiagonal m, f ij.1 ij.2 =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (n-j), f i j := by
  rw [← Finset.sum_range_diag_flip n (fun i j => f j i)]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f j i) m

/-- The finite jet of an empty word acts as the identity at all
positive truncation lengths. -/
theorem empty_polynomial (n : ℕ) (t : ℝ) (v : D) :
    polynomial (jets []) (n+1) t v = v := by
  simp [polynomial,Finset.sum_range_succ',jets]

/-- Peel off the first physical pulse and keep precisely the number
of remaining terms at each degree of the inner word. -/
theorem split (A : Operator D) (xs : List (Operator D)) (n : ℕ) (t : ℝ) (v : D) :
    polynomial (jets (A::xs)) n t v =
      ∑ j ∈ Finset.range n, t^j • polynomial (letter A) (n-j) t (jets xs j v) := by
  let f := fun i j : ℕ => t^j • t^i • (letter A i (jets xs j v) : Completion D)
  change _ = ∑ j ∈ Finset.range n, t^j • (∑ i ∈ Finset.range (n-j),
    t^i • (letter A i (jets xs j v) : Completion D))
  simp only [Finset.smul_sum]
  rw [← triangle n f]
  apply Finset.sum_congr rfl
  intro m _
  let L := (Completion.toComplL : D →L[ℝ] Completion D)
  change t^m • L (jets (A::xs) m v) = _
  rw [jets, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : ij.2 + ij.1 = m := (Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp hij)
  dsimp only [f]
  rw [smul_smul, ← pow_add, he]
  rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
