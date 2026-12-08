/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockInputPenaltyErratum
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation

@[expose] public section

/-!
# Input penalties on the circuit-history sector basis

In [AharonovEtAl2007Adiabatic], arXiv v2, §3.1.4, printed p. 16,
the physical input penalty acts on the time-zero coordinate of
each circuit-history sector by the input word's Hamming weight.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A legal history basis vector starting from an arbitrary computational word. -/
def sectorHist {n L : ℕ} (gates : GateSeq n) (x : CompBasis n) (t : Fin (L + 1)) :
    Vector (TotalBasis n L) :=
  clockTagged (legalClock L t) (prefixU gates t *ᵥ basisKet x)

/-- The number of one bits in the initial computational word. -/
def inputWt {n : ℕ} (x : CompBasis n) : ℕ :=
  (Finset.univ.filter (fun q => x q = 1)).card

/-- Every nonzero input word has strictly positive Hamming weight. -/
theorem sector_wt_pos {n : ℕ} (x : CompBasis n) (hx : x ≠ fun _ => 0) : 1 ≤ inputWt x := by
  obtain ⟨q, hq⟩ : ∃ q, x q ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hval : (x q).val ≠ 0 := fun h => hq (Fin.ext h)
  have hq₁ : x q = 1 := Fin.ext (by have h := (x q).isLt; change (x q).val = 1; omega)
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁⟩⟩

/-- The physical input penalty has exactly the source sector diagonal on each history basis
vector. The coefficient is the Hamming weight at time zero and vanishes at every later time. -/
theorem sector_input_eq {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (x : CompBasis n) (t : Fin (L + 1)) :
    Hinput n L hL *ᵥ sectorHist gates x t =
      (sectorInput L (inputWt x)).mat t t • sectorHist gates x t := by
  let v := sectorHist gates x t
  let F (q : Fin n) := basisProj (fun p : TotalBasis n L =>
    p.1 q = 1 ∧ p.2 ⟨0, by omega⟩ = 0)
  have hEach (q : Fin n) :
      F q *ᵥ v = (if t = 0 ∧ x q = 1 then (1 : ℂ) else 0) • v := by
    funext y
    simp only [F, basisProj_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hcy : y.2 = legalClock L t
    · by_cases ht : t = 0
      · subst t
        have hv : v y = if y.1 = x then 1 else 0 := by
          simp [v, sectorHist, clockTagged, hcy, prefixU_zero, basisKet]
        have hc : y.2 ⟨0, by omega⟩ = 0 := by simp [hcy, legalClock]
        by_cases hxy : y.1 = x
        · simp [hv, hc, hxy]
        · simp [hv, hxy]
      · have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
        have hc : y.2 ⟨0, by omega⟩ = 1 := by simp [hcy, legalClock, hpos]
        simp [ht, hc]
    · have hv : v y = 0 := by simp [v, sectorHist, clockTagged, hcy]
      simp [hv]
  change (∑ q, F q) *ᵥ v = (sectorInput L (inputWt x)).mat t t • v
  rw [finset_sum_mulVec]
  simp_rw [hEach]
  rw [← Finset.sum_smul]
  congr 1
  simp only [sectorInput, diagonal_apply_eq]
  by_cases ht : t = 0
  · simp only [ht, true_and, ite_true]
    rw [← Finset.sum_filter]
    simp [inputWt]
  · simp [ht]

end Qatlib.Papers.AdiabEquiv04.MainResults
