/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Count
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.SeriesCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual error, pulses and length using precisely the count in Eq. (14)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


open SourceTermCount

/-- Correctness of the same recursive matrix word using the integer
count from Eq. (14), with the original criterion and counted number
of exponentials both exposed to downstream consumers. -/
def Realizes (hs : List (Matrix I I ℂ)) (v : Space I) (k : ℕ) (B y t ε : ℝ) : Prop :=
  let r := sourceSegments (k+1) hs.length B y t ε
  0 < r ∧
    budget (2*(k+1)) (2*hs.length*5^k) r t (beta hs v t) ≤ ε ∧
    Simulates hs v k r t ε ∧
    ((recursiveSuzukiWord hs k t r).length : ℝ) =
      sourceNumTerms (k+1) hs.length B y t ε

variable {J : Type} [Fintype J] {hs : List (Matrix I I ℂ)} {H : J → Matrix I I ℂ}
  {γ : J → J → J → ℝ} {v : Space I} {B t y ε : ℝ}

/-- Given bounds for (6) over a closing family, rounding (14) is
sufficient for (4) on the actual input and gives the exact list length
for the very same approximation in (2) and (3). -/
theorem Relations.realizes (h : Relations hs H γ) (hB : RowBound γ B) (hB0 : 0 < B)
    (hH : Height hs H v t y) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (hL : 0 < hs.length) (k : ℕ)
    (hε : 0 < ε) (hyt : ε ≤ y*t) : Realizes hs v k B y t ε := by
  let r := sourceSegments (k+1) hs.length B y t ε
  have hr : 0 < r := segments_pos _ (by exact_mod_cast hL) hB0 hy ht hε hyt
  have ht' : 0 < t := pos_of_mul_pos_right (hε.trans_le hyt) hy
  have hc : ∀ j, beta hs v t j ≤ B^j*y :=
    fun j => (h.profile hB hB0.le hH hy).beta_le j (mul_nonneg (pow_nonneg hB0.le j) hy)
  have hb := geometric_criterion k hL hB0.le hy ht' hε hyt hr (Nat.le_ceil _)
    (beta_nn hs v t) hc
  have he := series_criterion hs v k hskew ht hr hb
  refine ⟨hr,hb,he,?_⟩
  rw [he.2.1,sourceNumTerms,sourceMacroCount,Nat.add_sub_cancel]
  push_cast
  rfl

/-- The finite-matrix source theorem with the closing-family maxima
evaluated exactly. Rounding adds at most one macro to the explicit
tenfold expression from Eq. (5). -/
theorem Relations.source_segments [Nonempty J] (h : Relations hs H γ)
    (hB : 0 < rowMax γ) (v : Space I) (ht : 0 ≤ t)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (hL : 0 < hs.length) (k : ℕ)
    (hε : 0 < ε) (hyt : ε ≤ heightMax hs H v t * t) :
    Realizes hs v k (rowMax γ) (heightMax hs H v t) t ε ∧
    sourceNumTerms (k+1) hs.length (rowMax γ) (heightMax hs H v t) t ε ≤
      10*eq5Bound (k+1) hs.length (rowMax γ) (heightMax hs H v t) t ε +
        sourceMacroCount hs.length (k+1) := by
  have hy := heightMax_nn hs H v ht
  exact ⟨h.realizes (rowMax_bound γ) hB (heightMax_bound hs H v t) hy ht hskew hL k hε hyt,
    cost_rounded (by positivity) (by positivity) hB.le hy ht hε⟩

/-- For every fixed nondegenerate input, representation and order,
all sufficiently small precisions have a clean bound by twenty
times the Eq. (5) shape with the exact count in Eq. (14). -/
theorem Relations.small_precision (h : Relations hs H γ) (hB : RowBound γ B) (hB0 : 0 < B)
    (hH : Height hs H v t y) (hy : 0 < y) (ht : 0 < t)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (hL : 0 < hs.length) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Realizes hs v k B y t ε ∧
      sourceNumTerms (k+1) hs.length B y t ε ≤ 20 * eq5Bound (k+1) hs.length B y t ε := by
  have hl : 0 < (hs.length:ℝ) := by positivity
  refine ⟨_,threshold_pos (k+1) hl hB0 hy ht,?_⟩
  intro ε hε hδ
  obtain ⟨hyt,hr⟩ := threshold_regime (by positivity) hl hB0 hy ht hε hδ
  exact ⟨h.realizes hB hB0 hH hy.le ht.le hskew hL k hε hyt,
    cost_clean (by positivity) hl hB0.le hy.le ht.le hε hr⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
