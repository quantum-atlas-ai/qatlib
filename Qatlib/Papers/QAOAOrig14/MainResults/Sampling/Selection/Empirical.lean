/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Selector

@[expose] public section

/-!
# The selected angle and the string from that row

A deterministic comparison holds for any data table. Once every row is
accurate to δ, maximizing the measured row total loses at most 2δ in
true mean. The measurement from that row loses at most δ.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {V I : Type} [Fintype I] {p N r : ℕ}
variable (C : Clauses V I)

/-- Angles corresponding to the reported row in the prescribed grid enumeration. -/
def picked (ω : Data V p N r) : Angles p := setting (row C ω)

/-- The selected angles satisfy the original box constraints on every record. -/
theorem picked_mem (hN : 0 < N) (ω : Data V p N r) : picked C ω ∈ box p :=
  angles_mem hN _

/-- Every observed row total is bounded by the returned total. -/
theorem row_max (ω : Data V p N r) (i : Row p N) : total C ω i ≤ total C ω (row C ω) :=
  le_bestIndex (row_pos p N) _ _

/-- Total scores divided by the common row length give the physical sample means. -/
theorem average_eq (ω : Data V p N r) (i : Row p N) :
    avg C.cost (ω i) = (total C ω i : ℝ) / r := by
  simp only [avg,total,Nat.cast_sum,hits_eq]

/-- The returned row really maximizes the empirical mean. -/
theorem sample_max (ω : Data V p N r) (i : Row p N) :
    avg C.cost (ω i) ≤ avg C.cost (ω (row C ω)) := by
  rw [average_eq,average_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (row_max C ω i)) (Nat.cast_nonneg _)

/-- Every score in the winning row is bounded by the actual selected score. -/
theorem shot_max (hr : 0 < r) (ω : Data V p N r) (j : Fin r) :
    C.cost (ω (row C ω) j) ≤ C.cost (observed C hr ω) := by
  rw [← hits_eq,← hits_eq]
  exact Nat.cast_le.mpr (le_bestIndex hr (fun k => hits C (ω (row C ω) k)) j)

/-- The observed string reaches at least the measured average at its own angles. -/
theorem sample_le_observed (hr : 0 < r) (ω : Data V p N r) :
    avg C.cost (ω (row C ω)) ≤ C.cost (observed C hr ω) := by
  rw [avg,div_le_iff₀ (by positivity)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => shot_max C hr ω j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at h
  exact h

variable [DecidableEq V] [Fintype V]

/-- A single event certifies the true selected mean, the selected-row
measurement and the best score in the complete table. -/
def Meets (hr : 0 < r) (meanTarget stringTarget : ℝ) (ω : Data V p N r) : Prop :=
  picked C ω ∈ box p ∧
    meanTarget ≤ objective C (picked C ω) ∧
    stringTarget ≤ C.cost (observed C hr ω) ∧
    C.cost (observed C hr ω) ≤ C.cost (output C hr ω)

/-- The same table provides both a near-optimal angle and a high-scoring
string from an execution at that angle. No second batch is needed. -/
theorem select_on_accurate {ε δ : ℝ} (hε : 0 < ε) (hN : 0 < N) (hr : 0 < r)
    (hmesh : scale (Fintype.card I) (Fintype.card V) p / ε ≤ N)
    (ω : Data V p N r)
    (h : ∀ i, |avg C.cost (ω i) - objective C (setting i)| ≤ δ) :
    Meets C hr (maximum C p - (ε + 2*δ)) (maximum C p - (ε + δ)) ω := by
  obtain ⟨g,hg⟩ := near_maximum C p hε hN hmesh
  let i : Row p N := Fintype.equivFin _ g
  have he : setting i = angles g := by simp [i,setting]
  rw [← he] at hg
  have h₁ := (abs_le.mp (h i)).1
  have h₂ := (abs_le.mp (h (row C ω))).2
  have h₃ := sample_max C ω i
  refine ⟨picked_mem C hN ω,?_,?_,le_output C hr ω (row C ω) (shot C hr ω)⟩
  · unfold picked
    linarith only [hg,h₁,h₂,h₃]
  · linarith only [hg,h₁,h₃,sample_le_observed C hr ω]

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
