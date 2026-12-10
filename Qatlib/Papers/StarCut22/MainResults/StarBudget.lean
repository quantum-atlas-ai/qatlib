/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.FixedCenters
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Query accounting for the high-degree branch

[ApersEtAl22], Algorithm 4.9 lines 8–16, charges for reading the
neighbors of the centers and for lifting each cut requested on the
contracted graph. Once both size checks pass, the high degree makes
the common factor in the budget at most the square root of the
original vertex count.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters

namespace Qatlib.Papers.StarCut22.MainResults

variable {V E : Type*} [Fintype E] {G : SimpleGraph V}

/-- The charged queries in a trial are the measured center neighborhoods
and the original cut queries pulled back from the contracted shores. -/
def starTrialCharge (a : Assignment G) (neighbors : NeighborhoodBackend G)
    {source target : E → V} {weight : E → ℕ} (backend : CutBackend source target weight)
    (q : ℕ) (shores : Fin q → a.Supervertex → Bool) : ℕ :=
  (∑ v ∈ a.centers, neighbors.charge v) +
    ∑ i, (quotientCutBackend a backend).charge (shores i)

/-- The pullback adds no overhead when each original cut costs one query. -/
theorem unit_star_trial_charge (a : Assignment G) (neighbors : NeighborhoodBackend G)
    {source target : E → V} {weight : E → ℕ} (backend : CutBackend source target weight)
    (q : ℕ) (shores : Fin q → a.Supervertex → Bool) (h : ∀ shore, backend.charge shore = 1) :
    starTrialCharge a neighbors backend q shores =
      (∑ v ∈ a.centers, neighbors.charge v) + q := by
  simp [starTrialCharge, quotientCutBackend, h]

/-- The two size checks bound the query cost of one trial. The cut
subroutine supplies a cap per contracted vertex, and every cut it
requests is charged once by the original oracle. -/
theorem star_trial_budget [Fintype V] (a : Assignment G) (neighbors : NeighborhoodBackend G)
    {source target : E → V} {weight : E → ℕ} (backend : CutBackend source target weight)
    (q : ℕ) (shores : Fin q → a.Supervertex → Bool) (perNeighbor perVertex sizeCap : ℕ)
    (hread : ∀ v ∈ a.centers, neighbors.charge v ≤ perNeighbor)
    (hcut : ∀ shore, backend.charge shore = 1)
    (hq : q ≤ (representatives a).card * perVertex)
    (hcenters : a.centers.card ≤ sizeCap) (hvertices : (representatives a).card ≤ sizeCap) :
    starTrialCharge a neighbors backend q shores ≤ sizeCap * (perNeighbor + perVertex) := by
  rw [unit_star_trial_charge a neighbors backend q shores hcut, Nat.mul_add]
  exact Nat.add_le_add
    ((center_neighborhood_budget neighbors a.centers perNeighbor hread).trans
      (Nat.mul_le_mul_right _ hcenters))
    (hq.trans (Nat.mul_le_mul_right _ hvertices))

/-- Above the degree threshold, the center and contracted-vertex
size envelope (c,n/delta) is at most (csqrt n). -/
theorem high_degree_size_envelope (n delta c : ℝ) (hn : 0 ≤ n) (hd : 0 < delta)
    (hhigh : Real.sqrt n ≤ delta) (hc : 0 ≤ c) :
    c * (n / delta) ≤ c * Real.sqrt n := by
  apply mul_le_mul_of_nonneg_left _ hc
  apply (div_le_iff₀ hd).mpr
  calc
    n = Real.sqrt n * Real.sqrt n := by nlinarith only [Real.sq_sqrt hn]
    _ ≤ Real.sqrt n * delta := mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg n)

/-- Sum the high-degree trial budget with the initial minimum-degree charge.
Here the logarithmic cap and repetition count can be supplied directly from
the size tests and the chosen error target. -/
theorem high_degree_total_budget {J : Type*} [Fintype J] (charge : J → ℕ)
    (n delta c initial unitCap degreeCap : ℝ) (hn : 0 ≤ n) (hd : 0 < delta)
    (hhigh : Real.sqrt n ≤ delta) (hc : 0 ≤ c) (hu : 0 ≤ unitCap)
    (hinit : initial ≤ Real.sqrt n * degreeCap)
    (htrial : ∀ j, (charge j : ℝ) ≤ c * (n / delta) * unitCap) :
    initial + (∑ j, (charge j : ℝ)) ≤
      Real.sqrt n * (degreeCap + Fintype.card J * c * unitCap) := by
  have htrial' (j : J) : (charge j : ℝ) ≤ c * Real.sqrt n * unitCap :=
    (htrial j).trans (mul_le_mul_of_nonneg_right (high_degree_size_envelope n delta c hn hd hhigh hc) hu)
  calc
    _ ≤ Real.sqrt n * degreeCap + ∑ _ : J, c * Real.sqrt n * unitCap :=
      add_le_add hinit (Finset.sum_le_sum fun j _ => htrial' j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end Qatlib.Papers.StarCut22.MainResults
