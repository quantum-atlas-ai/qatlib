/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectSchedule

@[expose] public section

/-!
# Actual costs of the shorter direct program

The first estimate is uniform in all positive times and counts. The
second retains the short-pulse estimate at local precision. Both bound
the same words, including controlled preparations in both directions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

/-- Number of calls and fixed matrix gates accumulated by the actual list
of locations. The separate bath preparations are charged in `Runs`. -/
def work (n : ℕ) (w : ∀ i, Word D L (K i)) :=
  charge n (fun i => adjointQueryCount (w i) + adjointGateCount (w i))

/-- A uniform per-use upper bound with the local accuracy overhead retained. -/
def tariff (m n : ℕ) (t ε α : ℝ) :=
  112*t*α + 56*precisionTerm m n ε + 365

private theorem raw (α : ℝ) (d : ℕ) :
    ((selects α d + fixed α d : ℕ) : ℝ) ≤ 28*(d : ℝ) + 1 := by
  unfold selects fixed
  split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Estimated cost of a pulse at the shorter of the two orders. -/
theorem local_cost (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (he : 0 < ε) (he' : ε ≤ 1) {α : ℝ} (ha : 0 ≤ α) :
    let s := α * (t/n)
    let d := cutoff m n ε s
    ((selects α d + fixed α d : ℕ) : ℝ) ≤ tariff m n t ε α ∧
    ((selects α d + fixed α d : ℕ) : ℝ) ≤
      308 * jaIdealShape (2*|s|) (target (tolerance m n ε / 2)) + 1 := by
  intro s d
  have hb := raw α d
  have h₁ : (d : ℝ) ≤ orderFor m n ε s := Nat.cast_le.mpr (min_le_left _ _)
  have h₂ : (d : ℝ) ≤ Signal.degree s (tolerance m n ε / 2) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have hs : 4*n*|s| = 4*t*α := by
    rw [abs_of_nonneg (show 0 ≤ s by unfold s; positivity)]
    unfold s
    field_simp
  constructor
  · have hu := (order_bounds hm hn he he' s).2
    rw [hs] at hu
    unfold tariff
    linarith only [hu,hb,h₁]
  · have hu := (degree_bounds s (half_pos (tolerance_pos hm hn he))).2.2.2.2
    linarith only [hu,hb,h₂]

/-- Work for any positive pass count, as a sum over the actual physical
lists. The constants do not depend on masses, dimensions or bath count. -/
theorem total_cost {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ}
    (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Runs G a v p ω n t ε (degrees a v ω n t ε) w u) :
    (work n w : ℝ) ≤ n * ∑ i, tariff m n t ε
      (physicalStepAlphaNorm (coefficientMass a.coeff) (interactionMass (v i)) |ω i| m n t) := by
  obtain ⟨_,_,_,hq,hg,_⟩ := h
  rw [work,charge_eq,Nat.cast_mul,Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
  intro i _
  rw [hq,hg,← physical_mass m a (v i) (ω i) ht hn]
  exact (local_cost hm hn ht he he' (coefficientMass_nonneg _)).1

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
