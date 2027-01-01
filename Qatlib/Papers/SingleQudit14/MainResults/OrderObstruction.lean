/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.QuquartPhases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Which order is used for the second ququart example?

Page 4 of arXiv:1403.5861v3 lists a further positive tuple `(1,3,2,4)` and
a negative tuple `(2,3,1,4)`. If these are the images of the addresses
in their usual order, the printed input has overlapping outputs. No common
unitary followed by a basis measurement can distinguish the pair exactly.

The same input works when the tuples give images in the changed input order.
The two interpretations give different forward oracles. For fixed input
order, `reordered_outputs` gives the circuit with the appropriate preparation.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped Matrix

/-- The column `(1,-1,i,-i)/2` printed for the second ordering, with coordinates
indexed by residues starting at zero. -/
noncomputable def secondColumn : QState (ZMod 4) := fun j =>
  (if j = 0 then 1 else if j = 1 then -1 else if j = 2 then Complex.I else -Complex.I) / 2

/-- The second column is the ordinary Fourier input with positions two and
three interchanged. -/
theorem second_column_preparation :
    ApplyGate (permMatrix (ququartOrder 1) * zmodQFTGate) (Ket 1) = secondColumn := by
  rw [applyGate_mul, orientation_preparation]
  have h2 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  funext x
  rw [qudit_perm_apply, Pi.smul_apply, smul_eq_mul, qftVec, mul_one, character_four]
  have hx : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rw [show (↑(4 : ℕ) : ℝ) = 4 by norm_num, h2, Complex.ofReal_ofNat]
  rcases hx x with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [secondColumn, ↓reduceIte] <;> ring

/-- The printed column has norm one. -/
theorem second_column_normalized : Normalized secondColumn := by
  rw [← second_column_preparation, applyGate_mul]
  exact normalized_applyGate (qudit_equiv_perm_unitary _) (normalized_applyGate
    (zmodQFTGate_unitary (by decide)) (normalized_ket _))

/-- End-to-end validity when both the domain and codomain have been reordered.
The list `p ∘ f` now specifies the images of `p(0),…,p(3)` in that order. -/
theorem second_column_changed_input (f : Equiv.Perm (ZMod 4)) :
    let p := ququartOrder 1
    ApplyGate (permMatrix p * zmodQFTGate)ᴴ
        (ApplyGate (permMatrix (p * f * p⁻¹)) secondColumn) =
      Run (permMatrix f) (orientationCircuit 4) (Ket 1) := by
  rw [← second_column_preparation]
  exact ordered_test_run _ _ _ _

/-- In the original domain order these are the two listed image tuples,
written with zero-based coordinates. -/
theorem second_order_image_lists :
    let p := ququartList (1, true, 0)
    let m := ququartList (1, false, 2)
    (p 0, p 1, p 2, p 3) = (0, 2, 1, 3) ∧
    (m 0, m 1, m 2, m 3) = (1, 2, 0, 3) := by decide

/-- The two forward queries on the printed input give inner product `1/2`.
This is the angle obstruction before any final basis change. -/
theorem second_order_overlap :
    Inner (ApplyGate (permMatrix (ququartList (1, true, 0))) secondColumn)
      (ApplyGate (permMatrix (ququartList (1, false, 2))) secondColumn) = 1 / 2 := by
  let p := ququartList (1, true, 0)
  let m := ququartList (1, false, 2)
  have hp : (p.symm 0, p.symm 1, p.symm 2, p.symm 3) =
      ((0 : ZMod 4), (2 : ZMod 4), (1 : ZMod 4), (3 : ZMod 4)) := by decide
  have hm : (m.symm 0, m.symm 1, m.symm 2, m.symm 3) =
      ((2 : ZMod 4), (0 : ZMod 4), (1 : ZMod 4), (3 : ZMod 4)) := by decide
  simp only [Prod.mk.injEq] at hp hm
  change Inner (ApplyGate (permMatrix p) secondColumn) (ApplyGate (permMatrix m) secondColumn) = _
  have hsum (f : ZMod 4 → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv, Fin.sum_univ_four]
    rfl
  rw [inner_apply, hsum]
  simp only [qudit_perm_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  norm_num [secondColumn, show (1 : ZMod 4) ≠ 0 by decide,
    show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide, Complex.conj_I]
  have hconj : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [hconj]
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

/-- Whatever unitary decoder is chosen, there is a basis outcome of positive
probability for both directions under the fixed one-line interpretation. -/
theorem second_order_shared_outcome (U : Matrix (ZMod 4) (ZMod 4) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod 4) ℂ) :
    let after (f : Equiv.Perm (ZMod 4)) := ApplyGate U (ApplyGate (permMatrix f) secondColumn)
    ∃ i, 0 < BornProb (after (ququartList (1, true, 0))) i ∧
      0 < BornProb (after (ququartList (1, false, 2))) i := by
  intro after
  let p := after (ququartList (1, true, 0))
  let m := after (ququartList (1, false, 2))
  have h : Inner p m = 1 / 2 := (inner_applyGate hU _ _).trans second_order_overlap
  by_contra! hn
  have hz : Inner p m = 0 := by
    rw [inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hp : p i = 0
    · simp [hp]
    · have hmp : BornProb m i ≤ 0 := hn i (by
        change 0 < ‖p i‖ ^ 2
        exact pow_pos (norm_pos_iff.mpr hp) 2)
      have hm : m i = 0 := by
        by_contra hne
        exact (not_lt.mpr hmp) (pow_pos (norm_pos_iff.mpr hne) 2)
      rw [hm, mul_zero]
  rw [hz] at h
  norm_num at h

open scoped ComplexOrder in
/-- Even a general binary effect cannot have outcome probabilities one and
zero on these two outputs. The two positivity hypotheses are the effect
conditions for the accept and reject operators. -/
theorem second_order_no_exact_effect (E : Matrix (ZMod 4) (ZMod 4) ℂ)
    (he : E.PosSemidef) (hr : (1 - E).PosSemidef) :
    let p := ApplyGate (permMatrix (ququartList (1, true, 0))) secondColumn
    let m := ApplyGate (permMatrix (ququartList (1, false, 2))) secondColumn
    ¬ (Inner p (ApplyGate E p) = 1 ∧ Inner m (ApplyGate E m) = 0) := by
  intro p m h
  have hn : Inner p p = 1 := (normalized_iff_inner_self _).mp
    (normalized_applyGate (qudit_equiv_perm_unitary _) second_column_normalized)
  have hp : (1 - E) *ᵥ p = 0 := by
    apply hr.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    exact sub_eq_zero.mpr (hn.trans h.1.symm)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hp
  have hm : E *ᵥ m = 0 := he.dotProduct_mulVec_zero_iff.mp h.2
  have hz : Inner p m = 0 := by
    change star p ⬝ᵥ m = 0
    rw [hp, Matrix.star_mulVec, he.isHermitian.eq, ← Matrix.dotProduct_mulVec, hm, dotProduct_zero]
  have hover : Inner p m = 1 / 2 := second_order_overlap
  rw [hz] at hover
  norm_num at hover

end Qatlib.Papers.SingleQudit14.MainResults
