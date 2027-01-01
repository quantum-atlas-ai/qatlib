/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Directed
public import Qatlib.Papers.WongMultimark16.Search.Physical.Undirected
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three cyclic markings in Figures 6a, 7a and 7b

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- A positive step read modulo M+1. -/
def step (m j : ℕ) : Label m := ⟨j%(m+1),Nat.mod_lt _ (by omega)⟩

/-- Figure 6a uses the forward cycle. -/
def forward (m : ℕ) : Finset (Label m) := {step m 1}

/-- Figure 7a marks both orientations of the cycle. -/
def symmetric (m : ℕ) : Finset (Label m) := {step m 1,-step m 1}

/-- Figure 7b marks the forward step and the backward two-step arc. -/
def asymmetric (m : ℕ) : Finset (Label m) := {step m 1,-step m 2}

/-- The representative of a short positive step. -/
theorem step_val (h : k ≤ m) : (step m k).val = k :=
  Nat.mod_eq_of_lt (by omega : k < m+1)

/-- The representative of its reverse. -/
theorem reverse_val (h : k ≤ m) (hp : 0 < k) : (-step m k).val = m+1-k := by
  have hn : step m k ≠ 0 := by rw [Ne,Fin.ext_iff,step_val h,Fin.val_zero]; omega
  rw [Fin.val_neg,ite_eq_right hn,step_val h]

/-- Exact offset conditions, including nonempty blue and yellow classes. -/
theorem forward_size (hm : 3 ≤ m) :
    0 ∉ forward m ∧ (forward m).card = 1 ∧ Directed.Separated (forward m) := by
  have h : 1 ≤ m := by omega
  refine ⟨?_,Finset.card_singleton _,?_⟩
  · rw [forward,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero,step_val h]
    decide
  intro a ha
  rw [forward,Finset.mem_singleton] at ha
  rw [ha,forward,Finset.mem_singleton,Fin.ext_iff,reverse_val h (by decide),step_val h]
  omega

/-- The two opposite offsets are distinct and both are marked. -/
theorem symmetric_size (hm : 3 ≤ m) :
    0 ∉ symmetric m ∧ (symmetric m).card = 2 ∧ (∀ a, -a ∈ symmetric m ↔ a ∈ symmetric m) := by
  have h : 1 ≤ m := by omega
  have he : step m 1 ≠ -step m 1 := by
    rw [Ne,Fin.ext_iff,step_val h,reverse_val h (by decide)]
    omega
  refine ⟨?_,?_,?_⟩
  · simp only [symmetric,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero,
      step_val h,reverse_val h (by decide)]
    omega
  · simp [symmetric,he]
  intro a
  simp only [symmetric,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg,neg_neg]
  exact or_comm

/-- In the last layout the two chosen offsets and their reversals
are four distinct nonzero residues. -/
theorem asymmetric_size (hm : 5 ≤ m) :
    0 ∉ asymmetric m ∧ (asymmetric m).card = 2 ∧ Directed.Separated (asymmetric m) := by
  have h : 1 ≤ m := by omega
  have g : 2 ≤ m := by omega
  have he : step m 1 ≠ -step m 2 := by
    rw [Ne,Fin.ext_iff,step_val h,reverse_val g (by decide)]
    omega
  refine ⟨?_,?_,?_⟩
  · simp only [asymmetric,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero,
      step_val h,reverse_val g (by decide)]
    omega
  · simp [asymmetric,he]
  intro a ha
  simp only [asymmetric,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl <;>
    simp only [asymmetric,Finset.mem_insert,Finset.mem_singleton,neg_neg,Fin.ext_iff,
      step_val h,step_val g,reverse_val h (by decide),reverse_val g (by decide)] <;> omega

end Qatlib.Papers.WongMultimark16.Search.Physical
