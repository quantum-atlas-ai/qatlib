/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Locality
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Square
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerRefinement
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An ordered decomposition with two commuting banks

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- The labels of one entire bank, with no repeated index. -/
def bank (r : ℕ) (b : Bool) := (List.finRange r).map (Prod.mk b)

/-- The X layer is multiplied on the left of the Z layer. -/
def rows (r : ℕ) := [bank r false, bank r true]

/-- The summed Hamiltonian in one bank. -/
def layer (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) :=
  ((bank r b).map (term σ)).sum

/-- The true Hamiltonian is the sum of the two banks. -/
def total (σ : Fin D ≃ (Fin (r+r+1) → Bool)) := layer σ false + layer σ true

/-- The generators are precisely the two layer sums in the prescribed order. -/
theorem layers (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    labelledLayers (term σ) (rows r) = [layer σ false, layer σ true] := rfl

/-- The sum also agrees with the term presentation of the same operator. -/
theorem assembled (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    ((rows r).flatten.map (term σ)).sum = total σ := by
  rw [← labelled_sum, layers, List.sum_cons, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Every label from this bank has the same type of central action. -/
theorem bank_member {b : Bool} {p : Bool × Fin r} : p ∈ bank r b ↔ p.1 = b := by
  rcases p with ⟨a,i⟩
  simp [bank, eq_comm]

/-- Every pair occurs once in the list of 2r local terms. -/
theorem no_repeats (r : ℕ) :
    (rows r).flatten.Nodup ∧ (rows r).flatten.length = 2*r ∧
      ∀ p : Bool × Fin r, p ∈ (rows r).flatten := by
  have hu (b : Bool) : (bank r b).Nodup :=
    (List.nodup_finRange _).map (by intro i j h; exact congrArg Prod.snd h)
  simp only [rows, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ⟨List.nodup_append.mpr ⟨hu false, hu true, ?_⟩, ?_, ?_⟩
  · intro p hp q hq he
    subst q
    have ha := bank_member.mp hp
    have hb := bank_member.mp hq
    simp [ha] at hb
  · simp [bank, two_mul]
  intro p
  rw [List.mem_append, bank_member, bank_member]
  cases p.1 <;> simp

/-- Both layers commute internally, although all 2r supports meet at the center. -/
theorem bank_commutes (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) :
    CommutingTerms (term σ) (bank r b) := by
  rintro ⟨a,i⟩ ha ⟨c,l⟩ hc
  have hx : a = b := bank_member.mp ha
  have hy : c = b := bank_member.mp hc
  rw [hx, hy]
  exact same_bank σ b i l

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
