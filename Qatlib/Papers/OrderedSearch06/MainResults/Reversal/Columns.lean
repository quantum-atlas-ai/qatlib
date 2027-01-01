/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.SdpForm.Commutant
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common real change of basis at both even and odd sizes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- One positive column for each reversal orbit, and one negative
column for each two-element orbit. -/
abbrev Label (n : ℕ) := Fin ((n+1)/2) ⊕ Fin (n/2)

/-- Representatives in the first half, with the middle point on the
positive side in the odd case. -/
def place : Label n → Fin n
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => ⟨i.val,by omega⟩

/-- Reversal acts by +1 on the left summand and −1 on the right one. -/
def parity : Label n → ℂ
  | .inl _ => 1
  | .inr _ => -1

/-- Each representative is the lower endpoint of its orbit. -/
theorem lower (i : Label n) : (place i).val ≤ (revFin n (place i)).val := by
  cases i <;> simp only [revFin_val,place] <;> omega

/-- The odd central point is the only possible fixed point. -/
theorem central (i : Label n) (h : place i = revFin n (place i)) : parity i = 1 := by
  cases i with
  | inl => rfl
  | inr j =>
    have he := congrArg Fin.val h
    simp only [revFin_val,place] at he
    omega

/-- Equal representatives and equal parities determine one column. -/
theorem unique {i j : Label n} (h : place i = place j) (hp : parity i = parity j) :
    i = j := by
  have hv := congrArg Fin.val h
  cases i <;> cases j <;> simp only [place] at hv <;> norm_num [parity] at hp
  all_goals exact congrArg _ (Fin.ext hv)

/-- Two representatives in the same orbit must coincide. -/
theorem reversed {i j : Label n} (h : place i = revFin n (place j)) :
    place i = place j := by
  have ha := lower i
  have hb := lower j
  rw [h,revFin_involutive] at ha
  rw [h]
  exact Fin.ext (le_antisymm ha hb)

/-- Normalization factor for sums and differences of two basis vectors. -/
def half : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Two squared coefficients sum to one. -/
theorem twice : (2:ℂ) * half ^ 2 = 1 := by
  rw [half,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- At a fixed point the same atom occurs twice, so a weight of one
half produces exactly one copy of the central basis vector. -/
def weight (i : Label n) : ℂ :=
  if place i = revFin n (place i) then 1/2 else half

/-- Equations (35) and (36) in a single formula. Columns are indexed
by the two summands of the reversal representation. -/
def transform (n : ℕ) : Matrix (Fin n) (Label n) ℂ :=
  Matrix.of fun x i => weight i *
    ((if x = place i then 1 else 0) + parity i * (if x = revFin n (place i) then 1 else 0))

/-- Every entry is real, including the unpaired middle entry. -/
theorem real_entry (x : Fin n) (i : Label n) :
    star (transform n x i) = transform n x i := by
  simp only [transform, Matrix.of_apply,weight]
  split_ifs <;> cases i <;> simp [parity,half]

/-- Reversal acts on the columns with the indicated eigenvalues. -/
theorem eigen (x : Fin n) (i : Label n) :
    transform n (revFin n x) i = parity i * transform n x i := by
  have he : revFin n x = place i ↔ x = revFin n (place i) :=
    ⟨fun h => by rw [← h,revFin_involutive],fun h => by rw [h,revFin_involutive]⟩
  simp only [transform,Matrix.of_apply,he,Equiv.apply_eq_iff_eq]
  cases i <;> simp only [parity] <;> ring

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
