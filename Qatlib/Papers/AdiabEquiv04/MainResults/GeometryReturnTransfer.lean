/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnSelectors
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardTransfer

@[expose] public section

/-!
# The shared horizontal movement, including the return boundaries

The horizontal term in [AharonovEtAl2007Adiabatic], arXiv v2,
§4.4.2, reads the same two-state bit on both sides of the movement.
The change in the endpoint tests does not change this movement.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep

/-- The directed horizontal transition and its spectator equality. -/
structure TransferMatch {n R : ℕ} (s : ReturnStep n R) (target source : Basis n R) : Prop where
  /-- Physical states on the other lattice sites are unchanged. -/
  spectator : ∀ site, site ≠ s.fromSite → site ≠ s.toSite → target site = source site
  /-- The old site before the move is active in its second phase. -/
  fromSource : shapeOf source s.fromSite = .second
  /-- The new site before the move is unborn. -/
  toSource : shapeOf source s.toSite = .unborn
  /-- The old site after the move is dead. -/
  fromTarget : shapeOf target s.fromSite = .dead
  /-- The new site after the move is active in its first phase. -/
  toTarget : shapeOf target s.toSite = .first
  /-- The data bit is moved unchanged. -/
  bit : (target s.toSite).bit = (source s.fromSite).bit

/-- The sum of the two forward spin transitions of the original return step. -/
def forwardTransfer {n R : ℕ} (s : ReturnStep n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact fun x y => if s.TransferMatch x y then 1 else 0

/-- At an interior index the transfer is the already established middle-step operator. -/
theorem transfer_eq_interior {n R : ℕ} (s : ReturnStep n R)
    (hf : 1 < s.count) (hl : s.count < n) :
    s.forwardTransfer = (s.toInterior hf hl).upwardTransfer := by
  classical
  funext x y
  have h : s.TransferMatch x y ↔ (s.toInterior hf hl).TransferMatch x y := by
    constructor
    · rintro ⟨hs, hf', ht, hft, htt, hb⟩
      exact ⟨hs, hf', ht, hft, htt, hb⟩
    · rintro ⟨hs, hf', ht, hft, htt, hb⟩
      exact ⟨hs, hf', ht, hft, htt, hb⟩
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- A nonzero movement on legal words can only connect the intended before and after shapes. -/
theorem transfer_match_shapes {n R : ℕ} (s : ReturnStep n R) (target source : Basis n R)
    (ht : LegalShape (shapeOf target)) (hs : LegalShape (shapeOf source))
    (h : s.TransferMatch target source) :
    shapeOf target = s.afterShape ∧ shapeOf source = s.beforeShape := by
  have hBefore : s.BeforeTest (shapeOf source) := by
    refine ⟨h.fromSource, ?_⟩
    intro hfirst
    have hRow : (s.lowerSite hfirst).1 ≠ s.row := by
      intro he
      have hv := congrArg Fin.val he
      change n - s.count + 1 = n - s.count at hv
      omega
    have hSame := h.spectator (s.lowerSite hfirst)
      (fun he => hRow (congrArg Prod.fst he)) (fun he => hRow (congrArg Prod.fst he))
    have hv := (legal_avoids_table ht).2 s.fromSite (s.lowerSite hfirst) (s.lower_edge hfirst)
    rw [h.fromTarget] at hv
    have hLow : shapeOf target (s.lowerSite hfirst) = .dead := by
      generalize he : shapeOf target (s.lowerSite hfirst) = p at hv ⊢
      cases p <;> first | rfl | cases hv
    exact (congrArg Particle.phase hSame).symm.trans hLow
  have hAfter : s.AfterTest (shapeOf target) := by
    refine ⟨h.toTarget, ?_⟩
    intro hlast
    have hRow : s.upperSite.1 ≠ s.row := by
      intro he
      have hv := congrArg Fin.val he
      change n - s.count - 1 = n - s.count at hv
      omega
    have hSame := h.spectator s.upperSite
      (fun he => hRow (congrArg Prod.fst he)) (fun he => hRow (congrArg Prod.fst he))
    have hv := (legal_avoids_table hs).2 s.upperSite s.toSite (s.upper_edge hlast)
    rw [h.toSource] at hv
    have hUpper : shapeOf source s.upperSite = .unborn := by
      generalize he : shapeOf source s.upperSite = p at hv ⊢
      cases p <;> first | rfl | cases hv
    exact (congrArg Particle.phase hSame).trans hUpper
  exact ⟨(s.after_test_iff _ ht).mp hAfter, (s.before_test_iff _ hs).mp hBefore⟩

/-- The four phase values of the directed return transfer. -/
theorem transfer_phases {n R : ℕ} (s : ReturnStep n R) :
    s.beforeShape s.fromSite = .second ∧ s.beforeShape s.toSite = .unborn ∧
      s.afterShape s.fromSite = .dead ∧ s.afterShape s.toSite = .first := by
  have hb := ((s.before_test_iff _ s.before_legal).mpr rfl).1
  have ha := ((s.after_test_iff _ s.after_legal).mpr rfl).1
  have hcount := s.countPos
  have hlast := s.countLe
  have hrow : n - s.count < n - (s.count - 1) := by omega
  have hlt : ¬ s.round.val + 1 < s.round.val := by omega
  refine ⟨hb, ?_, ?_, ha⟩
  · simp [beforeShape, toSite, upShape, row, hrow, hlt]
  · simp [afterShape, fromSite, upShape, row]

/-- All other physical sites have unchanged phases, including at the first and last moves. -/
theorem transfer_spectator_phase {n R : ℕ} (s : ReturnStep n R) (site : Site n R)
    (hf : site ≠ s.fromSite) (ht : site ≠ s.toSite) :
    s.afterShape site = s.beforeShape site := by
  by_contra h
  have hp := s.countPos
  have hcount : s.count - 1 + 1 = s.count := by omega
  have hk : s.count - 1 < n := by have := s.countLe; omega
  have beforeNe : upShape s.round.val (s.count - 1) site ≠
      upShape s.round.val (s.count - 1 + 1) site := by
    rw [hcount]
    exact Ne.symm h
  obtain ⟨hcol | hcol, hr⟩ := (up_step_changes s.round.val (s.count - 1) hk site).mp beforeNe
  · apply hf
    exact Prod.ext (Fin.ext (by change site.1.val = n - s.count; rwa [hcount] at hr)) (Fin.ext hcol)
  · apply ht
    exact Prod.ext (Fin.ext (by change site.1.val = n - s.count; rwa [hcount] at hr)) (Fin.ext hcol)

/-- The exact two-fiber transfer preserves the complete computational word. -/
theorem transfer_on_codes {n R : ℕ} (s : ReturnStep n R) (x y : CompBasis n) :
    s.forwardTransfer (placeBits s.afterShape x) (placeBits s.beforeShape y) =
      if x = y then 1 else 0 := by
  classical
  obtain ⟨hp, hq, ht, hu⟩ := s.transfer_phases
  have hf (bits : CompBasis n) :
      ((placeBits s.afterShape bits) s.toSite).bit = bits s.row := by
    change (Particle.withBit (s.afterShape s.toSite) (bits s.row)).bit = _
    rw [hu]
    exact particle_bit_with_bit (Or.inl rfl) _
  have hs (bits : CompBasis n) :
      ((placeBits s.beforeShape bits) s.fromSite).bit = bits s.row := by
    change (Particle.withBit (s.beforeShape s.fromSite) (bits s.row)).bit = _
    rw [hp]
    exact particle_bit_with_bit (Or.inr rfl) _
  by_cases hxy : x = y
  · subst y
    have hMatch : s.TransferMatch (placeBits s.afterShape x) (placeBits s.beforeShape x) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, (hf x).trans (hs x).symm⟩
      · intro site hOld hNew
        change Particle.withBit (s.afterShape site) (x site.1) = Particle.withBit (s.beforeShape site) (x site.1)
        rw [s.transfer_spectator_phase site hOld hNew]
      · simpa only [shape_place_bits] using hp
      · simpa only [shape_place_bits] using hq
      · simpa only [shape_place_bits] using ht
      · simpa only [shape_place_bits] using hu
    simp [forwardTransfer, hMatch]
  · have hNone : ¬ s.TransferMatch (placeBits s.afterShape x) (placeBits s.beforeShape y) := by
      intro hh
      apply hxy
      funext i
      by_cases hi : i = s.row
      · rw [hi]
        exact (hf x).symm.trans (hh.bit.trans (hs y))
      · let col := activeColumn s.before_legal i
        let site : Site n R := (i, col)
        have hActive := (active_column_spec s.before_legal i).1
        have hOld : site ≠ s.fromSite := fun he => hi (congrArg Prod.fst he)
        have hNew : site ≠ s.toSite := fun he => hi (congrArg Prod.fst he)
        have hphase := s.transfer_spectator_phase site hOld hNew
        have hBits := congrArg Particle.bit (hh.spectator site hOld hNew)
        change (Particle.withBit (s.afterShape site) (x i)).bit =
          (Particle.withBit (s.beforeShape site) (y i)).bit at hBits
        rwa [hphase, particle_bit_with_bit hActive, particle_bit_with_bit hActive] at hBits
    simp [forwardTransfer, hNone, hxy]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep
