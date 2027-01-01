/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Endpoint
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact measurement events impose the orthogonality used in the SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

variable [Fintype ι] [DecidableEq ι]

/-- An outcome outside an event of probability one must have zero
amplitude, including when the readout ignores parts of the workspace. -/
theorem outside {ψ : QState ι} (hψ : Normalized ψ) {E : Finset ι}
    (hE : 1 ≤ MeasureProb ψ E) {i : ι} (hi : i ∉ E) : ψ i = 0 := by
  have h : ∑ j ∈ insert i E, BornProb ψ j ≤ 1 := by
    rw [← measureProb_univ hψ]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => bornProb_nonneg ψ j)
  rw [sum_insert hi] at h
  unfold MeasureProb at hE
  have h₀ : BornProb ψ i = 0 := le_antisymm (by linarith) (bornProb_nonneg ψ i)
  simpa [BornProb] using h₀

/-- The successful events for distinct thresholds cannot share any outcome. -/
def Separated (E : Fin n → Finset ι) : Prop :=
  ∀ j l, j ≠ l → Disjoint (E j) (E l)

/-- Perfect distinguishability implies mutually orthonormal outputs.
No assumption on the final state inside a success event is needed. -/
theorem exact_readout {O : Fin n → Matrix ι ι ℂ} (ho : ∀ j, O j ∈ Matrix.unitaryGroup ι ℂ)
    {E : Fin n → Finset ι} (hd : Separated E) {C : Circuit ι} (hu : IsUnitaryCircuit C)
    {ψ : QState ι} (hp : Normalized ψ) (h : SolvesWithError O E C ψ 0) :
    Exact (fun j => Run (O j) C ψ) := by
  have hn (j) := hu.normalized_run (ho j) hp
  have hs (j) : 1 ≤ MeasureProb (Run (O j) C ψ) (E j) := by simpa using h j
  intro j l
  by_cases hj : j = l
  · subst l
    rw [ite_eq_left rfl]
    exact (normalized_iff_inner_self _).mp (hn j)
  rw [ite_eq_right hj,inner_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ E j
  · have hl := Finset.disjoint_left.mp (hd j l hj) hi
    simp [outside (hn l) (hs l) hl]
  · simp [outside (hn j) (hs j) hi]

/-- Conversion of an actual solved fixed-workspace task, with the
quantifiers of the library query model, to the prescribed SDP. -/
theorem necessary [NeZero n] (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {E : Fin n → Finset ι} (hd : Separated E)
    (h : FixedSpaceQueryUpperBound (oracle a s) E 0 k) : PaperSDP n k := by
  obtain ⟨_,ho,C,ψ,hu,hp,hq,hsol⟩ := h
  exact of_orthogonal a hs hu hp hq (exact_readout ho hd hu hp hsol)

end Qatlib.Papers.OrderedSearch06.MainResults.General
