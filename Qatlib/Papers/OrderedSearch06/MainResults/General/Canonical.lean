/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Restriction

@[expose] public section

/-!
# The paper SDP characterizes exact comparison circuits with arbitrary gates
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

open Qatlib.Concepts.OrderedOracle
variable [NeZero n]

/-- The original doubled register has opposite input-independent
polarities on its two halves. -/
def polarity (i : Fin (2*n)) : ℂ := if i.val < n then 1 else -1

omit [NeZero n] in
/-- Both halves use phases of unit norm. -/
theorem polarity_norm (i : Fin (2*n)) : ‖polarity i‖ = 1 := by
  unfold polarity
  split <;> simp

/-- The same address can occur on either half of the register. -/
theorem doubled (j : Fin n) :
    oracle (halfLabel (NeZero.pos n)) polarity j =
      comparisonPhase (NeZero.pos n) (fun i => decide (i < j)) := by
  unfold oracle comparisonPhase
  congr 1
  funext i
  by_cases hi : i.val < n <;> by_cases hj : halfLabel (NeZero.pos n) i < j <;>
    simp [polarity, signedComparison, sign, hi, hj]

/-- Folded readout ignores the half label and distinguishes every gap. -/
theorem gap_separated (n : ℕ) [NeZero n] : Separated (gapOutcomes (NeZero.pos n)) := by
  intro j l he
  apply Finset.disjoint_left.mpr
  intro i hj hl
  exact he ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2)

/-- The canonical measured circuit uses the same oracle as the general
comparison model with the folded address and the two fixed polarities. -/
theorem canonical (h : PaperSDP n k) :
    FixedSpaceQueryUpperBound (oracle (halfLabel (NeZero.pos n)) polarity)
      (gapOutcomes (NeZero.pos n)) 0 k := by
  obtain ⟨hq,_,hsol⟩ := Recursion.specification h
  refine (Recursion.machine h).queryUpperBound ⟨le_rfl,zero_lt_one⟩
    (oracle_unitary _ polarity_norm) hq.le ?_
  intro j
  rw [doubled]
  exact hsol j

/-- The prescribed SDP imposes no extra cost even when gates on the doubled
register are arbitrary, with arbitrary normalized preparation. -/
theorem iff_doubled :
    PaperSDP n k ↔ FixedSpaceQueryUpperBound
      (fun j : Fin n => comparisonPhase (NeZero.pos n) (fun i => decide (i < j)))
      (gapOutcomes (NeZero.pos n)) 0 k := by
  rw [show (fun j : Fin n => comparisonPhase (NeZero.pos n) (fun i => decide (i < j))) =
    oracle (halfLabel (NeZero.pos n)) polarity from funext (fun j => (doubled j).symm)]
  exact ⟨canonical,necessary _ polarity_norm (gap_separated n)⟩

/-- Feasibility is downward closed in the number of inputs. Restriction
can break translation invariance, which is recovered by the history argument. -/
theorem shorter {m : ℕ} [NeZero m] (h : m ≤ n) (hu : PaperSDP n k) : PaperSDP m k := by
  obtain ⟨he,hb⟩ := restriction h _ _ (gap_separated n) (canonical hu)
  exact necessary _ polarity_norm he hb

/-- A feasible budget can be increased while retaining the prescribed endpoints. -/
theorem longer {l : ℕ} (h : k ≤ l) (hu : PaperSDP n k) : PaperSDP n l :=
  iff_doubled.mpr (FixedSpaceQueryUpperBound.mono h (iff_doubled.mp hu))

end Qatlib.Papers.OrderedSearch06.MainResults.General
