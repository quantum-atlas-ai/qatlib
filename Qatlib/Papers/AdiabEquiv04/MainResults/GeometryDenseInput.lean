/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrange
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockSound
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireRestoreOutput

@[expose] public section

/-!
# Arranging the original binary wire input and restoring its output

[AharonovEtAl2007Adiabatic], Theorem 4.1 and Section 4.1,
measure quantum cost in the original number of gates. At most
two active addresses per gate suffice for routing, and the
original register is recovered by a trace-preserving channel.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The number of Figure 3 rounds after routing on the normalized wire register. -/
def denseRoundCount {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) : ℕ :=
  (routePulses (sourceGateList (normalizedSeq hL gates) L)).length

/-- The arranged circuit uses only the wire slots defined by the finite source prefix. -/
def denseGeometry {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    ArrangedCircuit (normalize (gateKeys L gates)).1 (denseRoundCount hL gates) :=
  arrangeSource (normalizedSeq hL gates) L

/-- A nonempty original circuit gives a nonempty schedule in the actual dense layout. -/
theorem dense_round_pos {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    0 < denseRoundCount hL gates := by
  unfold denseRoundCount
  apply route_pulses_pos
  simpa only [sourceGateList, List.length_ofFn] using hL

/-- On the active register, the arranged step count is cubic in the original gate count. -/
theorem dense_geometry_count {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    clockLength (normalize (gateKeys L gates)).1 (denseRoundCount hL gates) ≤ 16 * L ^ 3 := by
  calc
    _ ≤ (2 * (normalize (gateKeys L gates)).1) ^ 2 * L := arranged_source_length (normalizedSeq hL gates) L
    _ = _ := by rw [gate_width]; ring

/-- The gate effect on the dense arranged register agrees with the original via the precise wire map. -/
theorem dense_geometry_matches {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    let keys := gateKeys L gates
    let C := denseGeometry hL gates
    let m := (normalize keys).1
    StateMatch keys (alpha gates L)
      (C.logicalHistory (clockLength m (denseRoundCount hL gates)) (fun _ => 0)) := by
  intro keys C m
  change StateMatch keys (alpha gates L) ((arrangeSource (normalizedSeq hL gates) L).logicalHistory
    (clockLength m (denseRoundCount hL gates)) (fun _ => 0))
  rw [show (arrangeSource (normalizedSeq hL gates) L).logicalHistory
    (clockLength m (denseRoundCount hL gates)) (fun _ => 0) = alpha (normalizedSeq hL gates) L from
    arranged_source_output (normalizedSeq hL gates) L]
  exact prefixes_match gates (normalizedSeq hL gates) (seq_at hL gates) L le_rfl

/-- Wire restoration retains the dense arranged simulator's output accuracy on the original register. -/
theorem dense_geometry_restore {n L : ℕ} (hL : 0 < L) (gates : GateSeq n)
    (ρ : Matrix (CompBasis (normalize (gateKeys L gates)).1)
      (CompBasis (normalize (gateKeys L gates)).1) ℂ) (ε : ℝ)
    (hρ : StateClose ρ ((denseGeometry hL gates).logicalHistory
      (clockLength (normalize (gateKeys L gates)).1 (denseRoundCount hL gates)) (fun _ => 0)) ε) :
    StateClose (restoreMap n (gateKeys L gates) ρ) (alpha gates L) ε :=
  restore_close _ _ _ (dense_geometry_matches hL gates) ρ ε hρ

/-- The output restoration channel takes density matrices to density matrices on the original wires. -/
theorem geometry_restore_density (n : ℕ) (keys : List WirePair)
    (ρ : Matrix (CompBasis (normalize keys).1) (CompBasis (normalize keys).1) ℂ)
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (restoreMap n keys ρ) := by
  have hp : ρ.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hρ.1, fun w => ⟨hρ.2.1 w, (hρ.1.im_star_dotProduct_mulVec_self w).symm⟩⟩
  have hout := MatrixMap.of_kraus_isPositive (restoreKraus n keys) hp
  exact ⟨hout.isHermitian, hout.re_dotProduct_nonneg, ((restore_tp n keys) ρ).trans hρ.2.2⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
