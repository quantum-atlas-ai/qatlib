/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardAddress
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardBits
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardSelectors

@[expose] public section

/-!
# The corrected forward gate term of the downward geometrical step

The circuit order and the history states in arXiv:quant-ph/0405098v2,
§§4.1 and 4.3, require the gate in the after-row, before-column
matrix position. The physical edge uses the previous and changed
particles, correcting the address in the prose of p. 26.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep

/-- The negative forward half of the four-state term for the one-row gate. -/
def topTransfer {n R : ℕ} (a : Site n R) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact fun x y =>
    if shapeOf x a = .second ∧ shapeOf y a = .first ∧
      (∀ p, p ≠ a → x p = y p) then -A (x a).bit (y a).bit
    else 0

/-- The signed forward term uses the fixed source gate and its correct local sites at every slot. -/
def forwardTransfer {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    Matrix (Basis n R) (Basis n R) ℂ :=
  if hp : 0 < s.row.val then
    InteriorDownward.pairTransfer s.prevSite s.site (C.adjacent s.round s.row hp)
  else topTransfer s.site (C.top s.round)

/-- At every nonfirst gate the preceding particle is a distinct site. -/
private theorem prev_ne_site {n R : ℕ} (s : DownwardStep n R) (h : 0 < s.row.val) :
    s.prevSite ≠ s.site := by
  intro he
  have hf := congrArg (fun p : Site n R => p.1.val) he
  change s.row.val - 1 = s.row.val at hf
  omega

/-- The predecessor of any actual downward gate is a legal down-stage shape. -/
private theorem before_legal {n R : ℕ} (s : DownwardStep n R) : LegalShape s.beforeShape :=
  .downward _ _ s.round.isLt s.row.isLt.le

/-- The changed phase and the other phases characterize the exact following shape. -/
private theorem after_from_phases {n R : ℕ} (s : DownwardStep n R) (x y : Basis n R)
    (hy : shapeOf y = s.beforeShape) (hx : shapeOf x s.site = .second)
    (ho : ∀ p, p ≠ s.site → shapeOf x p = shapeOf y p) :
    shapeOf x = s.afterShape := by
  funext p
  by_cases hp : p = s.site
  · rw [hp, hx, s.phase_at_site.2]
  · rw [ho p hp, hy, s.phase_off_site p hp]

/-- A nonzero corrected transfer from a legal word originates in the intended before slice
and ends in the intended after slice. -/
theorem transfer_support {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R)
    (x y : Basis n R) (hy : LegalShape (shapeOf y)) (h : s.forwardTransfer C x y ≠ 0) :
    shapeOf x = s.afterShape ∧ shapeOf y = s.beforeShape := by
  classical
  by_cases hp : 0 < s.row.val
  · rw [forwardTransfer, dite_eq_left hp, InteriorDownward.pairTransfer] at h
    split at h
    · rename_i hh
      rcases hh with ⟨hxp, hyp, hxs, hys, hrest⟩
      have hbefore := (s.before_test_iff (shapeOf y) hy).mp ⟨hys, fun _ => hyp⟩
      refine ⟨after_from_phases s x y hbefore hxs ?_, hbefore⟩
      intro p hs
      by_cases hf : p = s.prevSite
      · rw [hf, hxp, hyp]
      · exact congrArg Particle.phase (hrest p hf hs)
    · exact (h rfl).elim
  · rw [forwardTransfer, dite_eq_right hp, topTransfer] at h
    split at h
    · rename_i hh
      rcases hh with ⟨hx, hy', hs⟩
      have hbefore := (s.before_test_iff (shapeOf y) hy).mp ⟨hy', fun h => (hp h).elim⟩
      exact ⟨after_from_phases s x y hbefore hx (fun p hp' => congrArg Particle.phase (hs p hp')), hbefore⟩
    · exact (h rfl).elim

/-- On the two designated legal slices the physical forward entry is minus the actual circuit gate. -/
theorem transfer_on_codes {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R)
    (x y : CompBasis n) :
    s.forwardTransfer C (placeBits s.afterShape x) (placeBits s.beforeShape y) =
      -C.gateMatrixAt s.beforeTime.val x y := by
  classical
  rw [s.gate_before_time]
  by_cases h : 0 < s.row.val
  · rw [forwardTransfer, dite_eq_left h, C.round_adjacent_matrix _ _ h]
    have hgate : gateMatrix (C.adjacentGate s.round s.row h) x y =
        if ∀ i : Fin n, i ≠ previousRow s.row → i ≠ s.row → x i = y i then
          (C.adjacent s.round s.row h).val (x (previousRow s.row), x s.row) (y (previousRow s.row), y s.row)
        else 0 := by
      unfold gateMatrix
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    rw [hgate]
    have hb := ((s.before_test_iff _ (before_legal s)).mpr rfl).2 h
    have ha := (s.phase_off_site s.prevSite (prev_ne_site s h)).trans hb
    simp only [InteriorDownward.pairTransfer, shape_place_bits]
    by_cases hs : ∀ i : Fin n, i ≠ previousRow s.row → i ≠ s.row → x i = y i
    · have hp := (s.pair_spectators_iff x y).mpr hs
      rw [ite_eq_left ⟨ha, hb, s.phase_at_site.2, s.phase_at_site.1, hp⟩]
      rw [ite_eq_left hs]
      simp only [prevSite, site, beforeShape, afterShape, bit_at_column]
    · have hp : ¬ (s.afterShape s.prevSite = .second ∧ s.beforeShape s.prevSite = .second ∧
          s.afterShape s.site = .second ∧ s.beforeShape s.site = .first ∧
          ∀ p : Site n R, p ≠ s.prevSite → p ≠ s.site →
            placeBits s.afterShape x p = placeBits s.beforeShape y p) :=
        fun h' => hs ((s.pair_spectators_iff x y).mp h'.2.2.2.2)
      rw [ite_eq_right hp, ite_eq_right hs, neg_zero]
  · have hzero : s.row.val = 0 := Nat.eq_zero_of_not_pos h
    rw [forwardTransfer, dite_eq_right h]
    have hslot : (⟨s.row.val, by have := s.row.isLt; omega⟩ : Fin (2 * n)) = ⟨0, by have := s.height; omega⟩ :=
      Fin.ext hzero
    have hrow : s.row = ⟨0, by have := s.height; omega⟩ := Fin.ext hzero
    rw [hslot, C.round_top_matrix (by have := s.height; omega), ← hrow]
    simp only [topTransfer, shape_place_bits]
    by_cases hs : ∀ i : Fin n, i ≠ s.row → x i = y i
    · have hp := (s.top_spectators_iff x y).mpr hs
      rw [ite_eq_left ⟨s.phase_at_site.2, s.phase_at_site.1, hp⟩]
      simp only [oneRowMatrix, site, beforeShape, afterShape, bit_at_column]
      rw [ite_eq_left hs]
    · have hp : ¬ (s.afterShape s.site = .second ∧ s.beforeShape s.site = .first ∧
          ∀ p : Site n R, p ≠ s.site → placeBits s.afterShape x p = placeBits s.beforeShape y p) :=
        fun h' => hs ((s.top_spectators_iff x y).mp h'.2.2)
      rw [ite_eq_right hp]
      simp only [oneRowMatrix, ite_eq_right hs, neg_zero]

/-- The corrected forward gate has exactly the adjacent legal shape coordinates. -/
theorem transfer_legal_entry {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R)
    (a b : Shape n R) (hb : LegalShape b) (x y : CompBasis n) :
    s.forwardTransfer C (placeBits a x) (placeBits b y) =
      if a = s.afterShape ∧ b = s.beforeShape then -C.gateMatrixAt s.beforeTime.val x y else 0 := by
  classical
  by_cases h : a = s.afterShape ∧ b = s.beforeShape
  · rcases h with ⟨rfl, rfl⟩
    simpa using s.transfer_on_codes C x y
  · rw [ite_eq_right h]
    by_contra hn
    have hb' : LegalShape (shapeOf (placeBits b y)) := by rwa [shape_place_bits]
    have hp := s.transfer_support C _ _ hb' hn
    rw [shape_place_bits, shape_place_bits] at hp
    exact h hp

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep
