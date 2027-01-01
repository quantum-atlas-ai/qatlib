/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Precision.Constant
public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy

@[expose] public section

/-!
# The exact conditional last-call guarantee on the positive-sign clock
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Precision

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.RoughFailure
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

variable {N P t : ℕ} {v : ℝ}

open Qatlib.Foundations.QueryWordCore.Circuit

/-- The theorem's strict half-integer window gives exact nearest-integer
readout on the entire Count word, counting every Boolean query. -/
theorem rounded (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N/2) (hp : 0 < (sourceMarked F).card) (hP : 4 ≤ P)
    (h : pi*(2+sqrt 6)*sqrt ((sourceMarked F).card*(N:ℝ)) < (P:ℝ)) :
    QueryCount (program V U) = P ∧
      8/pi^2 ≤ chance (sample V U F) (fun z => roundedCount N P z = (sourceMarked F).card) := by
  have hh := source_counting_window_lt_half N _ P hp (by omega) h
  obtain ⟨hq, hwin⟩ := theorem5 V U F ht hP
  refine ⟨hq, hwin.trans (subevent _ ?_)⟩
  intro z hz
  apply roundedCount_exact
  simpa only [result, foldedEstimate_eq] using hz.trans hh

/-- For large counts the unpadded constant twenty suffices on the stated
pilot event if the requested grid is legal or rounded up. -/
theorem unpadded (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N/2) (hp : 256 ≤ (sourceMarked F).card)
    (hv : |((sourceMarked F).card:ℝ)-v| < 2*pi*sqrt (sourceMarked F).card + pi^2)
    (hP : 4 ≤ P) (hg : suggested N v ≤ P) :
    8/pi^2 ≤ chance (sample V U F) (fun z => roundedCount N P z = (sourceMarked F).card) :=
  (rounded V U F ht (by omega) hP
    ((twenty U.pos (by omega) (large hp hv).le).trans_le hg)).2

/-- Clamping the rough count below by 256 restores the conditional
precision implication for all positive counts on the source event. -/
theorem protected_call (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N/2) (hp : 0 < (sourceMarked F).card)
    (hv : |((sourceMarked F).card:ℝ)-v| < 2*pi*sqrt (sourceMarked F).card + pi^2) :
    let P := ⌈suggested N (max 256 v)⌉₊
    4 ≤ P ∧ ∃ V : Preparation P, QueryCount (program V U) = P ∧
      8/pi^2 ≤ chance (sample V U F) (fun z => roundedCount N P z = (sourceMarked F).card) := by
  intro P
  obtain ⟨hl, hh⟩ := guarded U.pos hp hv
  let V := fourier P (lt_of_lt_of_le (by decide : 0 < 4) hl)
  exact ⟨hl, V, rounded V U F ht hp hl hh⟩

end Qatlib.Papers.QCounting98.MainResults.Precision
