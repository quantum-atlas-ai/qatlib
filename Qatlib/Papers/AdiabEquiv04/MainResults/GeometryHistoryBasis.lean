/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockDistinct

@[expose] public section

/-!
# The product basis of the legal geometrical history space

For [AharonovEtAl2007Adiabatic], §4.3, the time is determined by
the shape, and the active particles contain the (n)-qubit row basis.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Each legal physical basis word is determined by its source clock time and logical basis word. -/
def legalWordEquiv {n R : ℕ} (hn : 0 < n) :
    (Fin (clockLength n R + 1) × (Fin n → Fin 2)) ≃
      {word : Basis n R // LegalShape (shapeOf word)} := by
  let put (x : Fin (clockLength n R + 1) × (Fin n → Fin 2)) :
      {word : Basis n R // LegalShape (shapeOf word)} :=
    ⟨placeBits (clockShape x.1) x.2, by
      rw [shape_place_bits]
      exact clock_shape_legal hn x.1⟩
  apply Equiv.ofBijective put
  constructor
  · rintro ⟨t, bits⟩ ⟨t', bits'⟩ h
    have hword : placeBits (clockShape t) bits = placeBits (clockShape t') bits' := congrArg Subtype.val h
    have hShape := congrArg shapeOf hword
    rw [shape_place_bits, shape_place_bits] at hShape
    have ht := clock_shape_injective hn hShape
    subst t'
    have hBits : bits = bits' :=
      (shapeFiberEquiv (clock_shape_legal hn t)).injective (Subtype.ext hword)
    subst bits'
    rfl
  · rintro ⟨word, hShape⟩
    obtain ⟨t, ht⟩ := (legal_shape_iff_time hn (shapeOf word)).mp hShape
    let w : {v : Basis n R // shapeOf v = clockShape t} := ⟨word, ht.symm⟩
    let e := shapeFiberEquiv (clock_shape_legal hn t)
    refine ⟨(t, e.symm w), Subtype.ext ?_⟩
    have hWord : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
    exact hWord

/-- The source legal history space has exactly ((L+1)2^n) physical basis words. -/
theorem legal_word_card {n R : ℕ} (hn : 0 < n) :
    Nat.card {word : Basis n R // LegalShape (shapeOf word)} = (clockLength n R + 1) * 2 ^ n := by
  rw [← Nat.card_congr (legalWordEquiv (R := R) hn), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
