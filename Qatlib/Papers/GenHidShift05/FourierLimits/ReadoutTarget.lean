/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.FourierLimits.InvertibleReadout
public import Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout

/-!
# Physical single-copy Fourier readout targets

[ChildsVanDam2007HiddenShift], fixed preprint §2, p. 4, Eqs. (4)–(5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Filter
open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05.FourierLimits.ReadoutTarget

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address fibre)
open Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier
open Qatlib.Papers.GenHidShift05.FourierLimits.InvertibleReadout
open Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout
open Qatlib.Foundations.PureStateMath (Normalized BornProb MeasureProb)

/-- The physically realized rectangular Fourier readout, with Eq. (4) amplitudes and
the exact relation probability and power-width upper bound. -/
def SourceRectReadout : Prop :=
  ∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N) (h : M ≤ N) (s t : ZMod N),
    (∀ (b : Fin M) (a : ZMod N), paddedFibre h s t (blockEmbedding h b,a) = fibre s t (b,a)) ∧
    (∀ r a : ZMod N, (∀ b : Fin M, r ≠ blockEmbedding h b) → paddedFibre h s t (r,a) = 0) ∧
    fullFourier (N:=N) ∈ Matrix.unitaryGroup (ZMod N × ZMod N) ℂ ∧
    Normalized (output h s t) ∧
    (∀ y z : ZMod N,
      output h s t (y,z) =
        (N:ℂ)⁻¹*(Real.sqrt (M:ℝ):ℂ)⁻¹*ZMod.stdAddChar (t*z)*
          (∑ b : Fin M, ZMod.stdAddChar ((b.val:ZMod N)*(y+s*z)))) ∧
    (∀ z : ZMod N, BornProb (output h s t) (-(s*z),z) = (M:ℝ)/(N:ℝ)^2) ∧
    MeasureProb (output h s t) (Finset.univ.map (relationEmbedding s)) = (M:ℝ)/N ∧
    (∀ ε : ℝ, (M:ℝ) ≤ (N:ℝ)^ε →
      MeasureProb (output h s t) (Finset.univ.map (relationEmbedding s)) ≤
        Real.exp (-(1-ε)*Real.log (N:ℝ)))

/-- Consume the original physical zero padding, exact Fourier amplitudes and Born event. -/
theorem source_rect_readout : SourceRectReadout := by
  intro M N _ _ h s t
  refine ⟨paddedFibre_on_block h s t, paddedFibre_off_block h s t, fullFourier_unitary,
    output_normalized h s t, output_apply h s t, born_on_relation h s t,
    measure_relation h s t, measure_relation_power_width h s t⟩

/-- At square width the exact outcomes lie on the relation. Unit frequencies give
actual successful inversion and an eventual reciprocal-double-log lower bound. -/
def SourceUnitReadout : Prop :=
  (∀ (N : ℕ) (_ : NeZero N) (s t : ZMod N),
    (∀ y z : ZMod N,
      output (le_rfl : N ≤ N) s t (y,z) =
        if y = -(s*z) then (Real.sqrt (N:ℝ):ℂ)⁻¹*ZMod.stdAddChar (t*z) else 0) ∧
    (∀ y z : ZMod N,
      BornProb (output (le_rfl : N ≤ N) s t) (y,z) =
        if y = -(s*z) then (N:ℝ)⁻¹ else 0) ∧
    MeasureProb (output (le_rfl : N ≤ N) s t) (Finset.univ.map (unitRelationEmbedding s)) =
      (Nat.totient N:ℝ)/N ∧
    (∀ z : (ZMod N)ˣ, decodeUnit (-(s*z.val)) z = s)) ∧
  (∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (s t : ZMod n),
    Real.exp (-Real.eulerMascheroniConstant)/2/Real.log (Real.log (n:ℝ)) ≤
      MeasureProb (output (le_rfl : n ≤ n) s t) (Finset.univ.map (unitRelationEmbedding s)))

/-- Consume the full-width relation, exact successful recovery, and eventual probability bound. -/
theorem source_unit_readout : SourceUnitReadout := by
  refine ⟨?_,measure_unit_relation_eventually_lower⟩
  intro N _ s t
  exact ⟨output_square s t, born_square s t, measure_unit_relation s t, decode_unit_relation s⟩

/-- Separate cyclic Fourier gates give a uniform right register. Every decoding of
this one-copy record obeys the uniform-prior and worst-shift bounds. -/
def SourceCyclicReadout : Prop :=
  (∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N) (s t : ZMod N),
    Normalized (rectangularOutput (M:=M) s t) ∧
    ∀ z : ZMod N, (∑ b : Fin M, BornProb (rectangularOutput s t) (b, z)) = (N:ℝ)⁻¹) ∧
  (∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N) (t : ZMod N)
      (decode : Address M N → ZMod N),
    (N:ℝ)⁻¹ * (∑ s : ZMod N, readoutSuccess t s decode) ≤ (M:ℝ)/N ∧
    ∃ s : ZMod N, readoutSuccess t s decode ≤ (M:ℝ)/N) ∧
  (∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N) (R : Type) (_ : Fintype R)
      (prob : R → ℝ), (∀ r, 0 ≤ prob r) → (∑ r, prob r = 1) →
    ∀ (label : R → ZMod N) (decode : R → Address M N → ZMod N),
      (∑ r, prob r * ((N:ℝ)⁻¹ * ∑ s : ZMod N, readoutSuccess (label r) s (decode r))) ≤
        (M:ℝ)/N)

/-- Use the real alternate readout and its bound under decoding with independent side information. -/
theorem source_cyclic_readout : SourceCyclicReadout := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ s t
    exact ⟨rectangularOutput_normalized s t, rectangular_frequency s t⟩
  · intro M N _ _ t decode
    exact ⟨average_readout_le t decode, exists_readout_le t decode⟩
  · intro M N _ _ R _ prob hprob hmass label decode
    exact mixed_average_readout_le prob hprob hmass label decode

end Qatlib.Papers.GenHidShift05.FourierLimits.ReadoutTarget
