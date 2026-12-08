/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireBasisMap

@[expose] public section

/-!
# Equivalence of zero-idle computational bases

The original and normalized registers can have different widths. The
configurations with every unused wire fixed to zero nevertheless
form equivalent bases.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The source basis configuration is zero on every unused wire. -/
def SourceZero {n : ℕ} (table : List WirePair) (basis : CompBasis n) : Prop :=
  ∀ q : Fin n, q.val.bits ∉ fields table → basis q = 0

/-- The target basis configuration is zero on every unused slot. -/
def TargetZero (n : ℕ) (table : List WirePair) (basis : CompBasis (normalize table).1) : Prop :=
  ∀ i : Fin (normalize table).1,
    (∀ (q : Fin n) (h : q.val.bits ∈ fields table), slot table q.val h ≠ i) → basis i = 0

/-- Give each normalized slot the value of its original active wire.
Unused normalized positions are zero. -/
def normalizeBasis {n : ℕ} (table : List WirePair) (src : CompBasis n) :
    CompBasis (normalize table).1 := by
  classical
  exact fun i =>
    if h : ∃ (q : Fin n) (hq : q.val.bits ∈ fields table), slot table q.val hq = i
    then src h.choose else 0

/-- The value at an occupied normalized slot is exactly its original value. -/
theorem norm_active {n : ℕ} (table : List WirePair) (src : CompBasis n)
    (q : Fin n) (h : q.val.bits ∈ fields table) :
    normalizeBasis table src (slot table q.val h) = src q := by
  have hit : ∃ (r : Fin n) (hr : r.val.bits ∈ fields table),
      slot table r.val hr = slot table q.val h := ⟨q, h, rfl⟩
  obtain ⟨hn, heq⟩ := hit.choose_spec
  have hr : hit.choose = q := Fin.ext (slot_inj table hn h heq)
  unfold normalizeBasis
  rw [dite_eq_left hit, hr]

/-- A normalized basis constructed from the source has zero-valued idle slots. -/
theorem norm_zero {n : ℕ} (table : List WirePair) (x : CompBasis n) :
    TargetZero n table (normalizeBasis table x) := by
  intro i unused
  have miss : ¬ ∃ (q : Fin n) (h : q.val.bits ∈ fields table), slot table q.val h = i := by
    rintro ⟨q, h, eq⟩
    exact unused q h eq
  unfold normalizeBasis
  rw [dite_eq_right miss]

/-- Original and normalized configurations match when the original idle bits are zero. -/
theorem norm_matches {n : ℕ} (table : List WirePair) (src : CompBasis n) (h : SourceZero table src) :
    BasisMatch table src (normalizeBasis table src) :=
  ⟨fun q hq => (norm_active table src q hq).symm, h, norm_zero table src⟩

/-- Restoring a normalized zero-idle basis yields the initial source basis. -/
theorem restore_norm {n : ℕ} (table : List WirePair) (src : CompBasis n) (h : SourceZero table src) :
    restoreBasis table (normalizeBasis table src) = src := by
  funext q
  by_cases hq : q.val.bits ∈ fields table
  · simp [restoreBasis, hq, norm_active]
  · simp [restoreBasis, hq, h q hq]

/-- Normalizing a restored zero-idle basis yields the initial target basis. -/
theorem norm_restore {n : ℕ} (table : List WirePair) (dst : CompBasis (normalize table).1)
    (h : TargetZero n table dst) :
    normalizeBasis table (restoreBasis (n := n) table dst) = dst := by
  funext i
  by_cases hi : ∃ (q : Fin n) (hq : q.val.bits ∈ fields table), slot table q.val hq = i
  · obtain ⟨q, hq, rfl⟩ := hi
    rw [norm_active]
    simp [restoreBasis, hq]
  · have unused : ∀ (q : Fin n) (hq : q.val.bits ∈ fields table), slot table q.val hq ≠ i :=
      fun q hq eq => hi ⟨q, hq, eq⟩
    unfold normalizeBasis
    rw [dite_eq_right hi, h i unused]

/-- The supported computational bases are exactly equivalent, with
the active wire values retained and idle wire values zero on both sides. -/
def basisEquiv (n : ℕ) (table : List WirePair) :
    {basis : CompBasis n // SourceZero table basis} ≃
      {basis : CompBasis (normalize table).1 // TargetZero n table basis} where
  toFun x := ⟨normalizeBasis table x.val, norm_zero table x.val⟩
  invFun y := ⟨restoreBasis table y.val, (restore_matches table y.val y.prop).sourceIdle⟩
  left_inv x := Subtype.ext (restore_norm table x.val x.prop)
  right_inv y := Subtype.ext (norm_restore table y.val y.prop)

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
