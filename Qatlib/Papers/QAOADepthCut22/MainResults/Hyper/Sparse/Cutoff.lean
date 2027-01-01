/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Excess
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Incidence cutoff just above the sparse mean

The sparse mean is t^4. The circuit uses maximum incidence t^4+t^3.
With the usual occupancy fluctuation bound this removes at most 2tn
incidences, which is smaller than the n times t^2 signal scale.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped Classical BigOperators

/-- Regular degree minus one in the finite tree recurrence. -/
def cutoff (t : ℕ) := t^4+t^3-1

/-- The occupied center uses one of the available degree slots. -/
theorem cutoff_succ {t : ℕ} (ht : 0 < t) : cutoff t + 1 = t^4+t^3 :=
  Nat.sub_add_cancel (by
    have : 0 < t^4 := by positivity
    omega)

/-- The degree parameter is strictly positive. -/
theorem cutoff_pos {t : ℕ} (ht : 0 < t) : 0 < cutoff t := by
  have := cutoff_succ ht
  have : 0 < t^4 := by positivity
  have : 0 < t^3 := by positivity
  omega

/-- One site's excess beyond d+u costs at most its squared deviation
from d divided by u, also when repeated coordinates overcount it. -/
theorem excess_le {c r : ℕ} (d u : ℕ) (h : c ≤ r) :
    (u:ℝ) * ((c - (d+u) : ℕ) : ℝ) ≤ ((r:ℝ)-d)^2 := by
  by_cases he : d+u ≤ c
  · rw [Nat.cast_sub he,Nat.cast_add]
    have hh : (d:ℝ) + u ≤ c := by exact_mod_cast he
    have hr : (c:ℝ) ≤ r := by exact_mod_cast h
    have hu : (u:ℝ) ≤ r-d := by linarith
    exact (mul_le_mul hu (by linarith : (c:ℝ) - (d+u) ≤ r-d)
      (sub_nonneg.mpr hh) (le_trans (by positivity) hu)).trans_eq (sq _).symm
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero,mul_zero]
    exact sq_nonneg _

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {k D : ℕ}
  (T : E → Fin (k+1) → V)

/-- The number of distinct incident clauses is no greater than the
number of slots occupied by this vertex. -/
theorem star_le_visits (v : V) :
    (starAt (support T) v).card ≤ visits (Function.uncurry T) v := by
  let slots := Finset.univ.filter fun z : E × Fin (k+1) => T z.1 z.2 = v
  have hs : starAt (support T) v ⊆ slots.image Prod.fst := by
    intro e he
    have hv : v ∈ Finset.univ.image (T e) := (mem_starAt (support T)).mp he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨(e,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

variable [Fintype V] [Nonempty V] {t : ℕ}

/-- The cutoff controls the total number of rejected incidences with
no union bound over the sites. -/
theorem rejected_total (ht : 0 < t)
    (hm : Fintype.card E * (k+1) = t^4 * Fintype.card V)
    (hf : fluctuation (Function.uncurry T) ≤ Fintype.card (E × Fin (k+1))) :
    (∑ v, (((starAt (support T) v).card - (cutoff t + 1) : ℕ) : ℝ)) ≤
      2 * (t:ℝ) * Fintype.card V := by
  have hslots : (Fintype.card (E × Fin (k+1)) : ℝ) = (t:ℝ)^4 * Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast hm
  have hb := centered_visits _ hslots hf
  apply le_of_mul_le_mul_left _ (show 0 < ((t^3:ℕ):ℝ) by positivity)
  rw [Finset.mul_sum,cutoff_succ ht]
  exact (Finset.sum_le_sum fun v _ => excess_le _ _ (star_le_visits T v)).trans
    (by push_cast;exact hb.trans_eq (by ring))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
