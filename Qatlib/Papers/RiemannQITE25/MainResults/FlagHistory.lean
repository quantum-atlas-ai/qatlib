/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagProbe
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit

@[expose] public section

/-!
# Resolved histories and the cost of erasing a computed flag

A record lists the operations actually executed, with each local
measurement replaced by the Kraus matrix of its recorded result. Later
operations may depend on all earlier results. We allow any such family
whose final readouts form a complete instrument and recover the input.
This relaxation avoids assuming any particular classical control tree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout
open Qatlib.Papers.RiemannQITE25.MainResults.FlagProbe

/-- Each local operation can include measurement, reset or feedback.
A joint gate uses one of the three possible wire pairs. -/
inductive Step where
  | single (A B C : Matrix Bool Bool ℂ)
  | joint (g : Layer)

/-- The linear operator of a recorded history in chronological order. -/
def run : List Step → Operator
  | [] => 1
  | .single A B C :: w => run w * TensorGate (TensorGate A B) C
  | .joint g :: w => run w * layer g

/-- Count interactions along the actual record, including any feedback. -/
def interactions : List Step → ℕ
  | [] => 0
  | .single _ _ _ :: w => interactions w
  | .joint _ :: w => interactions w + 1

/-- Retain the data wires after reset. A terminal local projection can
resolve any discarded flag into fine outcomes with this convention. -/
def branch (w : List Step) : Readout :=
  (run w).submatrix (fun y => (y,false)) id

private theorem tensor (w : List Step) (h : interactions w = 0) :
    ∃ A B C : Matrix Bool Bool ℂ, run w = TensorGate (TensorGate A B) C := by
  induction w with
  | nil => exact ⟨1,1,1,by rw [run,tensorGate_one,tensorGate_one]⟩
  | cons a w ih =>
    cases a with
    | joint => simp [interactions] at h
    | single A B C =>
      obtain ⟨D,E,F,hf⟩ := ih h
      rw [run,hf,tensorGate_mul,tensorGate_mul]
      exact ⟨_,_,_,rfl⟩

/-- Free histories have product readouts even with intermediate local
measurements and record-dependent single-wire operations. -/
theorem free_product {w : List Step} (h : interactions w = 0) :
    Product (branch w) := by
  obtain ⟨A,B,C,hf⟩ := tensor w h
  refine ⟨A,B,C false,?_⟩
  rintro ⟨a,b⟩ ⟨x,y⟩ t
  simp only [branch,hf,Matrix.submatrix_apply,id_eq,tensorGate_apply]

variable {J : Type*} [Fintype J] {K : J → Readout} {d : Pair → ℂ}

/-- A lower bound for any accounting in which every zero-cost fine
record factors over the three wires. Even the nonzero-cost records
need not have any special form. -/
theorem half (hc : ∑ j, (K j)ᴴ * K j = 1) (he : Erases K d)
    (hd : ∀ x, ‖d x‖ = 1) (fee : J → ℕ) (hf : ∀ j, fee j = 0 → Product (K j)) :
    1/2 ≤ ∑ j, ‖amplitude (K j) d‖ ^ 2 * (fee j : ℝ) := by
  let F := Finset.univ.filter (fun j => fee j = 0)
  let p (j : J) := ‖amplitude (K j) d‖ ^ 2
  have h₀ : ∑ j ∈ F, p j ≤ 1/2 :=
    free_mass hc he hd F fun j hj => hf j (Finset.mem_filter.mp hj).2
  have h₁ : (1:ℝ) ≤ (∑ j ∈ F, p j) + ∑ j, p j * (fee j : ℝ) := by
    unfold F
    rw [← unit_mass he,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    change p j ≤ (if fee j = 0 then p j else 0) + p j * (fee j : ℝ)
    split
    · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    · rename_i h
      rw [zero_add]
      exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  change 1/2 ≤ ∑ j, p j * (fee j : ℝ)
  linarith

/-- In particular the expected number of interactions in any complete
family of exact erasure histories is at least a half. -/
theorem lower {w : J → List Step} (hc : ∑ j, (branch (w j))ᴴ * branch (w j) = 1)
    (he : Erases (fun j => branch (w j)) d) (hd : ∀ x, ‖d x‖ = 1) :
    1/2 ≤ ∑ j, ‖amplitude (branch (w j)) d‖ ^ 2 * (interactions (w j) : ℝ) :=
  half hc he hd _ fun _ h => free_product h

end Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory
