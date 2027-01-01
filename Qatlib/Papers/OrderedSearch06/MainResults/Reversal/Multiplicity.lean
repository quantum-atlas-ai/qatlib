/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Exact dimensions of the two reversal eigenspaces
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- Eigenspaces of the same counteridentity used in the SDP. -/
abbrev Space (n : ℕ) (c : ℂ) := Module.End.eigenspace (counteridentity n).toLin' c

/-- Coordinate form of the reversal eigenvalue equation. -/
theorem member (v : Fin n → ℂ) (c : ℂ) :
    v ∈ Space n c ↔ ∀ i, v (revFin n i) = c * v i := by
  rw [Space,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply,funext_iff]
  simp [Matrix.mulVec,dotProduct,counteridentity]

/-- The lower endpoint of the reversal pair, including a possible singleton. -/
def fold (i : Fin n) : Fin ((n+1)/2) :=
  ⟨min i.val (n-1-i.val),by omega⟩

/-- The positive eigenspace has one free complex coordinate per orbit. -/
def positive (n : ℕ) : Space n 1 ≃ₗ[ℂ] (Fin ((n+1)/2) → ℂ) where
  toFun x i := x.val ⟨i.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i => f (fold i),(member _ _).mpr (by
    intro i
    have he : fold (revFin n i) = fold i := Fin.ext (by simp only [fold,revFin_val];omega)
    simp only [he,one_mul])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val ⟨(fold i).val,_⟩ = x.val i
    by_cases h : i.val ≤ n-1-i.val
    · exact congrArg x.val (Fin.ext (min_eq_left h))
    · have he := (member _ _).mp x.property i
      rw [one_mul] at he
      exact (congrArg x.val (Fin.ext (min_eq_right (le_of_not_ge h)))).trans he
  right_inv f := by
    funext i
    exact congrArg f (Fin.ext (min_eq_left (by simp only;omega)))

/-- Antisymmetric extension annihilates the center when n is odd. -/
def extend (f : Fin (n/2) → ℂ) (i : Fin n) : ℂ :=
  if h : i.val < n/2 then f ⟨i.val,h⟩
  else if h : (revFin n i).val < n/2 then -f ⟨(revFin n i).val,h⟩ else 0

/-- Reflected coordinates have opposite signs for the negative mode. -/
theorem extend_neg (f : Fin (n/2) → ℂ) (i : Fin n) :
    extend f (revFin n i) = -extend f i := by
  have hv := revFin_val n i
  simp only [extend,revFin_involutive]
  split_ifs <;> first | omega | simp

/-- The negative eigenspace has no free coordinate at a fixed point. -/
def negative (n : ℕ) : Space n (-1) ≃ₗ[ℂ] (Fin (n/2) → ℂ) where
  toFun x i := x.val ⟨i.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨extend f,(member _ _).mpr (fun i => by rw [neg_one_mul,extend_neg])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have he := (member _ _).mp x.property i
    rw [neg_one_mul] at he
    change extend (fun j => x.val ⟨j.val,by omega⟩) i = x.val i
    unfold extend
    split
    · rfl
    · split
      · exact (congrArg Neg.neg he).trans (neg_neg _)
      · have e : revFin n i = i := Fin.ext (by rw [revFin_val];simp only [revFin_val] at *;omega)
        rw [e] at he
        linear_combination -he/2
  right_inv f := by
    funext i
    change extend f ⟨i.val,by omega⟩ = f i
    rw [extend,dite_eq_left (show i.val < n/2 from i.isLt)]

/-- The two multiplicities are the ceiling and floor of half the list size. -/
theorem multiplicities (n : ℕ) :
    Module.finrank ℂ (Space n 1) = (n+1)/2 ∧
    Module.finrank ℂ (Space n (-1)) = n/2 := by
  rw [(positive n).finrank_eq,(negative n).finrank_eq]
  simp

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
