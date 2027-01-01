/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The vacuum label and positivity away from it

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

/-- The computational label of the empty chain. -/
def vacuum (σ : Fin D ≃ (Fin (n+1) → Bool)) : Fin D :=
  σ.symm (fun _ => false)

/-- A swap fixes the vacuum. -/
theorem swap_vacuum (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) :
    swapBits σ i (vacuum σ) = vacuum σ := by
  apply σ.injective
  funext j
  rw [swap_bits]
  simp [vacuum]

/-- The vacuum is the only string that can swap to the vacuum. -/
theorem swap_ne (i : Fin n) (h : x ≠ vacuum σ) :
    swapBits σ i x ≠ vacuum σ := by
  rwa [Ne, swap_iff, swap_vacuum]

/-- The sum counts all edges with at least one occupied endpoint. -/
def penalty (σ : Fin D ≃ (Fin (n+1) → Bool)) (x : Fin D) :=
  ∑ i : Fin n, occupied σ i x

/-- Every site belongs to an edge, including both endpoints of the chain. -/
theorem covered (hn : 0 < n) (j : Fin (n+1)) : ∃ i : Fin n, j ∈ ends i := by
  cases j using Fin.cases with
  | zero => exact ⟨⟨0, hn⟩, Finset.mem_insert_self _ _⟩
  | succ i => exact ⟨i, by simp [ends]⟩

/-- An occupied chain pays at least unit total diagonal penalty. -/
theorem nonempty_penalty (hn : 0 < n) (h : x ≠ vacuum σ) : 1 ≤ penalty σ x := by
  have hx : ∃ j, σ x j = true := by
    by_contra! hh
    apply h
    apply σ.injective
    funext j
    simpa [vacuum] using hh j
  obtain ⟨j, hj⟩ := hx
  obtain ⟨i, hi⟩ := covered hn j
  have he : occupied σ i x = 1 := by
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [occupied, hj]
  rw [← he]
  exact Finset.single_le_sum (f := fun a => occupied σ a x)
    (fun a _ => by unfold occupied; split <;> norm_num) (Finset.mem_univ i)

/-- The diagonal before subtracting the swap is in the interval [1,3]. -/
theorem price_bounds (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    1 ≤ price σ i x ∧ price σ i x ≤ 3 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hv : 1/(n:ℝ) ≤ 1 := by rwa [div_le_iff₀ (by linarith : 0 < (n:ℝ)), one_mul]
  have hu : 0 ≤ 1/(n:ℝ) := by positivity
  unfold price occupied
  split <;> constructor <;> linarith

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
