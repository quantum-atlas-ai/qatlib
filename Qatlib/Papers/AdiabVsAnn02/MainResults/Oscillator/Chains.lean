/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Weights
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TerminalBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact physical quadratic form in two real chains
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}

/-- Squared Euclidean norm of one layer. -/
def mass₂ (v : ℝ × ℝ) := v.1^2+v.2^2

/-- Scalar product of two layers. -/
def pair₂ (v w : ℝ × ℝ) := v.1*w.1+v.2*w.2

/-- A real sequence of layers as a physical two-chain vector. -/
def vector (n : ℕ) (F : ℕ → ℝ × ℝ) (z : Site n) :=
  if z.1 = 0 then (F z.2).1 else (F z.2).2

/-- The squared norm of the two chains, through layer n inclusive. -/
def total (n : ℕ) (F : ℕ → ℝ × ℝ) := ∑ i ∈ range (n+1), mass₂ (F i)

/-- The squared layer norm cannot be negative. -/
theorem mass₂_nonneg (v : ℝ × ℝ) : 0 ≤ mass₂ v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Every physical real vector is the restriction of a layer sequence. -/
theorem represent (v : Site n → ℝ) : ∃ F, vector n F = v := by
  let F (i : ℕ) := if h : i ≤ n then
    (v (0,⟨i,by omega⟩),v (1,⟨i,by omega⟩)) else (0,0)
  refine ⟨F,?_⟩
  funext z
  rcases z with ⟨b,i⟩
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl|rfl <;> simp [vector,F,Nat.le_of_lt_succ i.isLt]

/-- Restriction commutes with real linear combinations. -/
theorem vector_linear (n : ℕ) (F G : ℕ → ℝ × ℝ) (a b : ℝ) :
    vector n (a • F+b • G) = a • vector n F+b • vector n G := by
  funext z
  by_cases h : z.1 = 0 <;> simp [vector,h]

/-- The chain norm is the physical norm. -/
theorem vector_total (n : ℕ) (F : ℕ → ℝ × ℝ) :
    (∑ z, vector n F z^2) = total n F := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib,total,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => rfl

/-- The physical transverse spin on both chains becomes a weighted sum
of the scalar products of successive layers. -/
theorem transverse (n : ℕ) (F : ℕ → ℝ × ℝ) :
    mean (branch (vector n F) 0) (spinSx n)+mean (branch (vector n F) 1) (spinSx n) =
      ∑ i ∈ range n, edge n i*pair₂ (F i) (F (i+1)) := by
  rw [Inertia.transverse,Inertia.transverse,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [pair₂,branch,vector,Fin.val_succ]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
