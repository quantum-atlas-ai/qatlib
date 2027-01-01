/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Simultaneous
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Edge operations in a nearest-neighbor chain

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- Endpoints of the edge numbered i in a path on n+1 sites. -/
def ends (i : Fin n) : Finset (Fin (n+1)) := {i.castSucc, i.succ}

/-- Adjacent transposition at edge i. -/
def exchange (i : Fin n) := Equiv.swap i.castSucc i.succ

/-- This permutation acts on computational labels by interchanging two bits. -/
def swapBits (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :=
  σ.symm (σ x ∘ exchange i)

/-- Occupancy is one when at least one of the two bits is set. -/
def occupied (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) : ℝ :=
  if σ x i.castSucc = true ∨ σ x i.succ = true then 1 else 0

/-- The support contains exactly two qubits even at the boundary. -/
theorem ends_size (i : Fin n) : (ends i).Nonempty ∧ (ends i).card = 2 := by
  have h : i.castSucc ≠ i.succ := by
    intro he
    have hx := congrArg Fin.val he
    simp at hx
  simp [ends, h]

/-- Two identical site exchanges cancel. -/
theorem exchange_twice (i : Fin n) (j : Fin (n+1)) :
    exchange i (exchange i j) = j := by simp [exchange]

/-- A site outside the support remains in place. -/
theorem outside (h : j ∉ ends i) : exchange i j = j := by
  simp only [ends, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

/-- Each exchange can move a site forward by at most one place. -/
theorem speed (i : Fin n) (j : Fin (n+1)) : (exchange i j).val ≤ j.val + 1 := by
  by_cases h : j ∈ ends i
  · simp only [ends, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [exchange]
    omega
  rw [outside h]
  omega

/-- Action of the computational permutation on each coordinate. -/
theorem swap_bits (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D)
    (j : Fin (n+1)) : σ (swapBits σ i x) j = σ x (exchange i j) := by
  simp [swapBits]

/-- Applying the computational permutation twice recovers the input string. -/
theorem swap_twice (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    swapBits σ i (swapBits σ i x) = x := by
  apply σ.injective
  funext j
  simp only [swap_bits, exchange_twice]

/-- Move the computational permutation across an equality. -/
theorem swap_iff : swapBits σ i x = y ↔ x = swapBits σ i y :=
  ⟨fun h => by rw [← h, swap_twice], fun h => by rw [h, swap_twice]⟩

/-- Occupancy is invariant under the edge's own exchange. -/
theorem occupied_swap (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    occupied σ i (swapBits σ i x) = occupied σ i x := by
  simp [occupied, swap_bits, exchange, or_comm]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
