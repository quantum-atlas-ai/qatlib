/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockSteps
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardDiagonals
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction

@[expose] public section

/-!
# The horizontal movement operator in a middle return step

The off-diagonal term in [AharonovEtAl2007Adiabatic], arXiv v2,
§4.4.2, transfers the bit from the old second-phase particle to the
new first-phase particle. Its adjoint is the reverse movement.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.InteriorUpward

/-- The moving row's site in the outgoing column. -/
def fromSite {n R : ℕ} (step : InteriorUpward n R) : Site n R :=
  (step.row, step.round.castSucc)

/-- The moving row's neighboring site in the incoming column. -/
def toSite {n R : ℕ} (step : InteriorUpward n R) : Site n R :=
  (step.row, step.round.succ)

/-- The physical transfer uses one horizontal nearest-neighbor edge. -/
theorem transfer_edge {n R : ℕ} (step : InteriorUpward n R) :
    HorizontalNeighbor step.fromSite step.toSite := ⟨rfl, rfl⟩

/-- A nonzero forward transition changes the two phases and copies the logical bit. -/
structure TransferMatch {n R : ℕ} (step : InteriorUpward n R) (target source : Basis n R) : Prop where
  /-- All spectator particles are unchanged. -/
  spectators : ∀ site, site ≠ step.fromSite → site ≠ step.toSite → target site = source site
  /-- Before the movement the outgoing site is active in its second phase. -/
  fromSource : shapeOf source step.fromSite = .second
  /-- Before the movement the receiving site is unborn. -/
  toSource : shapeOf source step.toSite = .unborn
  /-- After the movement the outgoing site is dead. -/
  fromTarget : shapeOf target step.fromSite = .dead
  /-- After the movement the receiving site is active in its first phase. -/
  toTarget : shapeOf target step.toSite = .first
  /-- The transfer preserves the active bit. -/
  bit : (target step.toSite).bit = (source step.fromSite).bit

/-- The forward transfer is the two-site partial movement written in the source. -/
def upwardTransfer {n R : ℕ} (step : InteriorUpward n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact fun target source => if TransferMatch step target source then 1 else 0

/-- Distinct consecutive rows have different row indices. -/
private theorem neighbor_rows_ne {n R : ℕ} {p q : Site n R}
    (h : VerticalNeighbor p q) : p.1 ≠ q.1 := by
  intro he
  have hh := h.2
  rw [he] at hh
  omega

/-- On the legal subspace a nonzero transfer can only join the two selected clock shapes. -/
theorem transfer_match_shapes {n R : ℕ} (step : InteriorUpward n R) (target source : Basis n R)
    (ht : LegalShape (shapeOf target)) (hs : LegalShape (shapeOf source))
    (h : TransferMatch step target source) :
    shapeOf target = step.afterShape ∧ shapeOf source = step.beforeShape := by
  let lower : Site n R := (step.below, step.round.castSucc)
  let upper : Site n R := (step.above, step.round.succ)
  have hLower : VerticalNeighbor step.fromSite lower := step.diagonal_edges.1
  have hUpper : VerticalNeighbor upper step.toSite := step.diagonal_edges.2
  have hLowerNear : step.below ≠ step.row := (neighbor_rows_ne hLower).symm
  have hUpperNear : step.above ≠ step.row := neighbor_rows_ne hUpper
  have hSameLower := h.spectators lower
    (fun he => hLowerNear (congrArg Prod.fst he)) (fun he => hLowerNear (congrArg Prod.fst he))
  have hSameUpper := h.spectators upper
    (fun he => hUpperNear (congrArg Prod.fst he)) (fun he => hUpperNear (congrArg Prod.fst he))
  have hTargetLower : shapeOf target lower = .dead := by
    have hv := (legal_avoids_table ht).2 step.fromSite lower hLower
    rw [h.fromTarget] at hv
    generalize he : shapeOf target lower = p at hv ⊢
    cases p <;> first | rfl | cases hv
  have hSourceUpper : shapeOf source upper = .unborn := by
    have hv := (legal_avoids_table hs).2 upper step.toSite hUpper
    rw [h.toSource] at hv
    generalize he : shapeOf source upper = p at hv ⊢
    cases p <;> first | rfl | cases hv
  have hBefore : step.BeforeTest (shapeOf source) :=
    ⟨h.fromSource, (congrArg Particle.phase hSameLower).symm.trans hTargetLower⟩
  have hAfter : step.AfterTest (shapeOf target) :=
    ⟨(congrArg Particle.phase hSameUpper).trans hSourceUpper, h.toTarget⟩
  exact ⟨(step.after_test_iff _ ht).mp hAfter, (step.before_test_iff _ hs).mp hBefore⟩

/-- The four phase values of a return step at its moving horizontal pair. -/
theorem transfer_phases {n R : ℕ} (step : InteriorUpward n R) :
    step.beforeShape step.fromSite = .second ∧ step.beforeShape step.toSite = .unborn ∧
      step.afterShape step.fromSite = .dead ∧ step.afterShape step.toSite = .first := by
  have hb := ((step.before_test_iff _ step.before_legal).mpr rfl).1
  have ha := ((step.after_test_iff _ step.after_legal).mpr rfl).2
  have hcount := step.moreThanFirst
  have hlast := step.beforeLast
  have hrow : n - step.count < n - (step.count - 1) := by omega
  have hlt : ¬ step.round.val + 1 < step.round.val := by omega
  refine ⟨hb, ?_, ?_, ha⟩
  · simp [beforeShape, toSite, upShape, row, hrow, hlt]
  · simp [afterShape, fromSite, upShape, row]

/-- The two return shapes agree at every spectator site. -/
theorem transfer_spectator_phase {n R : ℕ} (step : InteriorUpward n R) (site : Site n R)
    (hf : site ≠ step.fromSite) (ht : site ≠ step.toSite) :
    step.afterShape site = step.beforeShape site := by
  by_contra h
  have hparam := step.moreThanFirst
  have hcount : step.count - 1 + 1 = step.count := by omega
  have hk : step.count - 1 < n := by have := step.beforeLast; omega
  have hb : upShape step.round.val (step.count - 1) site ≠ upShape step.round.val (step.count - 1 + 1) site := by
    rw [hcount]
    exact Ne.symm h
  obtain ⟨hcol | hcol, hr⟩ := (up_step_changes step.round.val (step.count - 1) hk site).mp hb
  · apply hf
    exact Prod.ext (Fin.ext (by change site.1.val = n - step.count; rwa [hcount] at hr)) (Fin.ext hcol)
  · apply ht
    exact Prod.ext (Fin.ext (by change site.1.val = n - step.count; rwa [hcount] at hr)) (Fin.ext hcol)

/-- Transfer between the two physical shape fibers is the identity on logical row words. -/
theorem transfer_on_codes {n R : ℕ} (step : InteriorUpward n R) (x y : CompBasis n) :
    step.upwardTransfer (placeBits step.afterShape x) (placeBits step.beforeShape y) =
      if x = y then 1 else 0 := by
  classical
  obtain ⟨hp, hq, ht, hu⟩ := step.transfer_phases
  have hf (bits : CompBasis n) :
      ((placeBits step.afterShape bits) step.toSite).bit = bits step.row := by
    change (Particle.withBit (step.afterShape step.toSite) (bits step.row)).bit = _
    rw [hu]
    exact particle_bit_with_bit (Or.inl rfl) _
  have hs (bits : CompBasis n) :
      ((placeBits step.beforeShape bits) step.fromSite).bit = bits step.row := by
    change (Particle.withBit (step.beforeShape step.fromSite) (bits step.row)).bit = _
    rw [hp]
    exact particle_bit_with_bit (Or.inr rfl) _
  by_cases hxy : x = y
  · subst y
    have hMatch : TransferMatch step (placeBits step.afterShape x) (placeBits step.beforeShape x) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, (hf x).trans (hs x).symm⟩
      · intro site hOld hNew
        change Particle.withBit (step.afterShape site) (x site.1) =
          Particle.withBit (step.beforeShape site) (x site.1)
        rw [step.transfer_spectator_phase site hOld hNew]
      · simpa only [shape_place_bits] using hp
      · simpa only [shape_place_bits] using hq
      · simpa only [shape_place_bits] using ht
      · simpa only [shape_place_bits] using hu
    simp [upwardTransfer, hMatch]
  · have hNone : ¬ TransferMatch step (placeBits step.afterShape x) (placeBits step.beforeShape y) := by
      intro hh
      apply hxy
      funext i
      by_cases hi : i = step.row
      · rw [hi]
        exact (hf x).symm.trans (hh.bit.trans (hs y))
      · let col := activeColumn step.before_legal i
        let site : Site n R := (i, col)
        have hActive := (active_column_spec step.before_legal i).1
        have hOld : site ≠ step.fromSite := fun he => hi (congrArg Prod.fst he)
        have hNew : site ≠ step.toSite := fun he => hi (congrArg Prod.fst he)
        have hphase := step.transfer_spectator_phase site hOld hNew
        have hBits := congrArg Particle.bit (hh.spectators site hOld hNew)
        change (Particle.withBit (step.afterShape site) (x i)).bit =
          (Particle.withBit (step.beforeShape site) (y i)).bit at hBits
        rwa [hphase, particle_bit_with_bit hActive, particle_bit_with_bit hActive] at hBits
    simp [upwardTransfer, hNone, hxy]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.InteriorUpward
