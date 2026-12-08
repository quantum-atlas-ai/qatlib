/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogSimCode24.MainResults.GadgetModel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Tensor-product code in the Bell basis

[CaoEtAl2024], Eqs. (8)–(11), chooses two opposite Bell labels within each
four-qubit block. The selected tensor-product basis spans a 2^(2n)-dimensional
complex subspace for n blocks. That subspace is contained in the zero-energy
space even when cancellations between different blocks enlarge the full kernel.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnalogSimCode24.MainResults

open Qatlib.Papers.AnalogSimCode24.MainResults.GadgetModel
open scoped BigOperators Matrix

/-- In every block the two signs of the second Bell pair are opposite to the
corresponding signs of the first pair. -/
def Paired {n : ℕ} (ω : State (Fin n)) : Prop :=
  ∀ b j, ω (b,1,j) = Sign.flip (ω (b,0,j))

/-- An independent choice of the two signs on each first pair. -/
def fromLogical {n : ℕ} (x : Fin n × Fin 2 → Sign) : State (Fin n) := fun c =>
  if c.2.1 = 0 then x (c.1,c.2.2) else Sign.flip (x (c.1,c.2.2))

/-- Read the first pair of each block and reconstruct the second by flipping its two signs. -/
private def logicalEquiv (n : ℕ) : {ω : State (Fin n) // Paired ω} ≃ (Fin n × Fin 2 → Sign) where
  toFun ω p := ω.val (p.1,0,p.2)
  invFun x := ⟨fromLogical x,by intro b j; simp [fromLogical]⟩
  left_inv ω := by
    apply Subtype.ext; funext c
    rcases c with ⟨b,r,j⟩
    fin_cases r <;> simp [fromLogical,ω.property b j]
  right_inv x := by funext p; simp [fromLogical]

/-- There are two Bell signs on each of the two pairs of every physical block. -/
theorem full_bell_basis_count (n : ℕ) : Fintype.card (State (Fin n)) = 2 ^ (4 * n) := by
  have hsign : Fintype.card Sign = 2 := by decide
  have hcoord : Fintype.card (Coord (Fin n)) = 4 * n := by simp [Coord, Nat.mul_comm]
  change Fintype.card (Coord (Fin n) → Sign) = _
  rw [Fintype.card_fun, hsign, hcoord]

/-- The source's block product has two independent logical signs per block. -/
theorem paired_label_count (n : ℕ) :
    Nat.card {ω : State (Fin n) // Paired ω} = 2^(2*n) := by
  rw [Nat.card_congr (logicalEquiv n),Nat.card_eq_fintype_card]
  simp [show Fintype.card Sign = 2 by decide,Nat.mul_comm]

/-- Embed the logical amplitudes into the full physical Bell-label state space. -/
def encodeBlocks (n : ℕ) :
    ({ω : State (Fin n) // Paired ω} → ℂ) →ₗ[ℂ] (State (Fin n) → ℂ) := by
  classical
  exact
    { toFun := fun v ω => if h : Paired ω then v ⟨ω,h⟩ else 0
      map_add' := fun u v => by ext ω; by_cases h : Paired ω <;> simp [h]
      map_smul' := fun z v => by ext ω; by_cases h : Paired ω <;> simp [h] }

/-- The subspace actually spanned by the selected Bell-label basis vectors has
complex dimension 2^(2n). -/
theorem encoded_block_dimension (n : ℕ) :
    Module.finrank ℂ (LinearMap.range (encodeBlocks n)) = 2^(2*n) := by
  classical
  have hi : Function.Injective (encodeBlocks n) := by
    intro x y h
    funext ω
    have eq := congrFun h ω.val
    simpa [encodeBlocks,ω.property] using eq
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
  simpa only [Nat.card_eq_fintype_card] using paired_label_count n

/-- The two Bell pairs cancel both energy components independently in each block. -/
theorem paired_energy_zero {n : ℕ} (gx gz : Fin n → ℝ) (ω : State (Fin n)) (h : Paired ω) :
    energy gx gz ω = 0 := by
  unfold energy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro b _
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,coordWeight,h b,Sign.sgn_flip]
  ring

/-- The actual diagonal penalty annihilates every encoded amplitude vector. -/
theorem penalty_kills_encoding {n : ℕ} (gx gz : Fin n → ℝ)
    (v : {ω : State (Fin n) // Paired ω} → ℂ) :
    Hpen gx gz *ᵥ (encodeBlocks n v) = 0 := by
  classical
  funext ω
  have hd : Hpen gx gz = Matrix.diagonal (fun l => (energy gx gz l : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Hpen,mono,h,Ne.symm]
  rw [hd,Matrix.mulVec_diagonal]
  by_cases h : Paired ω
  · simp [paired_energy_zero gx gz ω h]
  · simp [encodeBlocks,h]

/-- Flipping either one Bell sign on either pair leaves the encoded sector. -/
theorem one_sign_flip_exits {n : ℕ} (ω : State (Fin n)) (h : Paired ω) (c : Coord (Fin n)) :
    ¬ Paired (flipAt c ω) := by
  rcases c with ⟨b,r,j⟩
  intro h'
  have bad := h' b j
  by_cases hr : r = 0
  · subst r
    have hd : (b,(1 : Fin 2),j) ≠ (b,(0 : Fin 2),j) := by simp
    rw [flipAt_of_ne hd,flipAt_self,h b j,Sign.flip_flip] at bad
    exact Sign.flip_ne _ bad
  · obtain rfl : r = 1 := by omega
    have hd : (b,(0 : Fin 2),j) ≠ (b,(1 : Fin 2),j) := by simp
    rw [flipAt_self,flipAt_of_ne hd,h b j,Sign.flip_flip] at bad
    exact Sign.flip_ne _ bad.symm

end Qatlib.Papers.AnalogSimCode24.MainResults
