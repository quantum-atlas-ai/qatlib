/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinct supports of size at most four in the echo formula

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


/-- Term labels consist of triples in either bank, a central field and the individual leaves. -/
abbrev Tag (a : ℕ) := (Bool × Triple a) ⊕ Option (Fin (size a))

/-- The spectator part of a term's support. -/
def leaves : Tag a → Finset (Fin (size a))
  | .inl (b,p) => tags b p
  | .inr none => ∅
  | .inr (some i) => {i}

/-- Two terms can never have the same spectator support. -/
theorem leaves_inj (a : ℕ) : Function.Injective (leaves (a:=a)) := by
  rintro (⟨b,p⟩|(_|i)) (⟨c,q⟩|(_|j)) h
  · have hh : tags b p = tags c q := h
    obtain ⟨rfl,rfl⟩ := tags_subset.mp hh.subset
    rfl
  all_goals
    solve
    | rfl
    | have he := congrArg Finset.card h
      simp [leaves,tags_card] at he
    | simpa [leaves] using h

/-- All triple terms and the central field use the central qubit.
Exactly the first one-leaf term includes the second central field. -/
def central : Tag a → Bool
  | .inl _ => true
  | .inr none => true
  | .inr (some i) => decide (i.val=0)

/-- Place the central qubit before all the spectator labels. -/
def wires (w : Tag a) : Finset (Fin (size a + 1)) :=
  let h := (leaves w).image Fin.succ
  if central w then insert 0 h else h

/-- The central wire is present precisely in the indicated terms. -/
theorem mem_zero (w : Tag a) : 0 ∈ wires w ↔ central w = true := by
  unfold wires
  split <;> simp_all

/-- Each spectator wire is present precisely when its label occurs. -/
theorem mem_succ (w : Tag a) (i : Fin (size a)) : i.succ ∈ wires w ↔ i ∈ leaves w := by
  simp [wires,apply_ite (fun S => i.succ ∈ S)]

/-- No repeated support among any two summands in any layer. -/
theorem distinct (a : ℕ) : Function.Injective (wires (a:=a)) := by
  intro x y h
  apply leaves_inj
  ext i
  rw [← mem_succ,← mem_succ,h]

/-- Every term has at least one physical site. -/
theorem populated (w : Tag a) : (wires w).Nonempty := by
  rcases w with (⟨b,p⟩|(_|i))
  · exact ⟨0,(mem_zero _).mpr rfl⟩
  · exact ⟨0,(mem_zero _).mpr rfl⟩
  exact ⟨i.succ,(mem_succ _ _).mpr (Finset.mem_singleton_self _)⟩

/-- The locality parameter is independent of both the number of sites and the layer size. -/
theorem arity (w : Tag a) : (wires w).card ≤ 4 := by
  have hl : (leaves w).card ≤ 3 := by
    rcases w with (⟨b,p⟩|(_|i)) <;> simp [leaves,tags_card]
  have ht := (Finset.card_image_le (s:=leaves w) (f:=Fin.succ)).trans hl
  unfold wires
  split
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht)
  exact ht.trans (by decide)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
