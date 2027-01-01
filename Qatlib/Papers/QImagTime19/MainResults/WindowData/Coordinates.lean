/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowData.Factor

@[expose] public section

/-!
# Input-only matrix entries on the chosen window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowData

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters endpoint endpoint_zero endpoint_succ pairSum pairSum_eq
   embedded filterTable embedded_filter sequence normalized_readout tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor tensor_amp)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {a : Fin N → State Bool} {τ β : ℝ}
    {p : Fin N ↪ (Fin d → ℤ)}

/-- The only bit strings enumerated by the local state-vector routine. -/
abbrev Space (T : Finset (Fin N)) := T → Bool

/-- Evaluate one enlarged entry by reading only the selected register
and its local matrix. The remaining bits inside T are spectators. -/
def place (h : S ⊆ T) (M : Matrix (Space S) (Space S) ℂ) :
    Matrix (Space T) (Space T) ℂ :=
  Matrix.of fun x y =>
    if (fun j : {i : T // i.val ∉ S} => x j.val) = (fun j : {i : T // i.val ∉ S} => y j.val)
    then M (fun i => x ⟨i.val,h i.property⟩) (fun i => y ⟨i.val,h i.property⟩) else 0

theorem place_eq (h : S ⊆ T) (M : Matrix (Space S) (Space S) ℂ) :
    lift (splitSites T) (place h M) = lift (splitSites S) M := by
  ext x y
  let off (A : Finset (Fin N)) (u : Bits N) := fun i : {i // i ∉ A} => u i.val
  let extra (u : Bits N) := fun i : {i : T // i.val ∉ S} => u i.val.val
  have he : off S x = off S y ↔ off T x = off T y ∧ extra x = extra y := by
    constructor
    · intro hh
      exact ⟨funext fun i => congrFun hh ⟨i.val,fun hi => i.property (h hi)⟩,
        funext fun i => congrFun hh ⟨i.val.val,i.property⟩⟩
    · rintro ⟨ht,hx⟩
      funext i
      by_cases hi : i.val ∈ T
      · exact congrFun hx ⟨⟨i.val,hi⟩,i.property⟩
      · exact congrFun ht ⟨i.val,hi⟩
  let z := M (fun i => x i.val) (fun i => y i.val)
  change (if off T x = off T y then if extra x = extra y then z else 0 else 0) =
    if off S x = off S y then z else 0
  simp only [he,ite_and]

/-- One local transition from the supplied filter block. A term that
straddles the window is skipped, including all its inside factors. -/
def transition (T : Finset (Fin N)) (K : Filters F) (j : Fin m) :
    Matrix (Space T) (Space T) ℂ :=
  if h : F j ⊆ T then place h (K j) else 1

theorem transition_eq (T : Finset (Fin N)) (A : Filters F) (τ : ℝ) (j : Fin m) :
    FilterScale.filterOp (FilterWindow.restrict F T (embedded A) j) τ =
      lift (splitSites T) (transition T (filterTable A τ) j) := by
  by_cases h : F j ⊆ T
  · rw [FilterWindow.restrict,ite_eq_left h,embedded_filter,transition,dite_eq_left h,place_eq]
  · simp [FilterWindow.restrict,h,FilterScale.filterOp,transition,lift_one]

variable [NeZero m]

def transitions (T : Finset (Fin N)) (K : Filters F) (l : ℕ) := transition T K (index m l)

theorem sequence_eq (T : Finset (Fin N)) (A : Filters F) (τ : ℝ) (l : ℕ) :
    sequence (FilterWindow.restrict F T (embedded A)) τ l =
      lift (splitSites T) (transitions T (filterTable A τ) l) :=
  transition_eq T A τ (index m l)

end Qatlib.Papers.QImagTime19.MainResults.WindowData
