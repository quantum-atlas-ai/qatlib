/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Each of the four layers enumerates precisely its intended terms

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Characterize the members of a triple layer. -/
theorem in_row {b : Bool} {w : Tag a} :
    w ∈ row a b ↔ ∃ p : Triple a, Sum.inl (b,p) = w := by
  simp [row]

/-- Characterize the last, diagonal layer. -/
theorem in_edge {w : Tag a} : w ∈ edge a ↔ ∃ j : Fin (size a), Sum.inr (some j) = w := by
  simp [edge]

/-- All labels occur once and their supports consequently occur once. -/
theorem once (a : ℕ) :
    (groups a).flatten.Nodup ∧ ((groups a).flatten.map wires).Nodup ∧
      ∀ w : Tag a, w ∈ (groups a).flatten := by
  have hr (b : Bool) : (row a b).Nodup := (Finset.nodup_toList _).map (by simp [Function.Injective])
  have he : (edge a).Nodup := (Finset.nodup_toList _).map (by simp [Function.Injective])
  have hn : (groups a).flatten.Nodup := by
    simp only [groups,List.flatten_cons,List.flatten_nil,List.append_nil]
    refine List.nodup_append.mpr ⟨hr false,List.nodup_append.mpr
      ⟨by simp,List.nodup_append.mpr ⟨hr true,he,?_⟩,?_⟩,?_⟩
    all_goals
      intro p hp q hq hh
      subst q
      simp only [List.mem_append,List.mem_singleton,in_row,in_edge] at hp hq
      grind
  refine ⟨hn,hn.map (distinct a),?_⟩
  rintro (⟨b,p⟩|(_|j)) <;> simp [groups,in_row,in_edge]

/-- Counts of sites and terms are different in this family. -/
theorem term_count (a : ℕ) :
    (groups a).length = 4 ∧ (groups a).flatten.length = 2*a^3+1+size a := by
  constructor
  · rfl
  simp [groups,row,edge]
  omega

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
