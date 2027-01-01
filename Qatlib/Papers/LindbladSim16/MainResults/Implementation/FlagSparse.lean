/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The identity sector does not consume an extra sparse slot

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}


namespace Padding

/-- Every entry within the active sector is unchanged. -/
theorem active_entry (A : Operator D) (i j : Fin D) :
    pad A (address 0 i) (address 0 j) = A i j := by
  simp [pad,entry_sector]

/-- The dummy sector has exactly one nonzero per row and column. -/
theorem dummy_entry (A : Operator D) (i j : Fin D) :
    pad A (address 1 i) (address 1 j) = if i = j then 1 else 0 := by
  simp [pad,entry_sector,Matrix.one_apply]

/-- Opposite flags are never adjacent in a sparse input list. -/
theorem different {b c : Fin 2} (h : b ≠ c) (A : Operator D) (i j : Fin D) :
    pad A (address b i) (address c j) = 0 := by
  fin_cases b <;> fin_cases c <;> first | exact (h rfl).elim | simp [pad,entry_sector]

private theorem line {V : Fin (2*D) → ℂ} {v : Fin D → ℂ}
    (hd : 0 < d) (hv : (Finset.univ.filter fun j => v j ≠ 0).card ≤ d)
    (b : Fin 2) (x : Fin D)
    (hi : ∀ j, V (address b j) = if b = 0 then v j else if x = j then 1 else 0)
    (ho : ∀ c j, b ≠ c → V (address c j) = 0) :
    (Finset.univ.filter fun j => V j ≠ 0).card ≤ d := by
  let S := if b = 0 then Finset.univ.filter fun j => v j ≠ 0 else {x}
  have hc : S.card ≤ d := by
    by_cases h : b = 0
    · simpa only [S,h,ite_true] using hv
    · simpa [S,h] using (show 1 ≤ d from hd)
  refine (Finset.card_le_card (t := S.image (address b)) ?_).trans
    (Finset.card_image_le.trans hc)
  intro i h
  obtain ⟨c,j,rfl⟩ := address_surjective i
  have hn := (Finset.mem_filter.mp h).2
  have eq : b = c := by by_contra h'; exact hn (ho c j h')
  subst c
  refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
  rw [hi] at hn
  by_cases h₀ : b = 0
  · simpa [S,h₀] using hn
  · simpa [S,h₀,eq_comm] using hn

/-- Both sparse promises survive flagging at the original positive degree. -/
theorem sparse (hd : 0 < d) (h : Sparse d A) : Sparse d (pad A) := by
  constructor
  · intro i
    obtain ⟨b,x,rfl⟩ := address_surjective i
    refine line hd (h.1 x) b x ?_ (fun _ _ k => different k A _ _)
    intro j
    fin_cases b <;> simp [active_entry,dummy_entry]
  · intro i
    obtain ⟨b,x,rfl⟩ := address_surjective i
    refine line hd (h.2 x) b x ?_ (fun _ _ k => different (Ne.symm k) A _ _)
    intro j
    fin_cases b <;> simp [active_entry,dummy_entry,eq_comm]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
