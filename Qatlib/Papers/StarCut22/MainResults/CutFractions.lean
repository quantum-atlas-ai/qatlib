/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.FixedCenters
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Local and total incidences of a minimum cut

[ApersEtAl22], Eq. (3) and Lemma 4.6, use two facts about a minimum cut
with at least two vertices on each side. Moving one vertex remains
a valid cut and therefore at most half of its incident capacity
crosses the minimum cut. Summing the incidences counts the cut twice.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.StarQuotient.Contraction (cutValue NontrivialShore)
open Qatlib.Papers.StarCut22.FixedCenters (IsMinCut)

namespace Qatlib.Papers.StarCut22.MainResults

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- The edge has exactly one end at the vertex. Edges that become loops
following a contraction do not contribute to any degree or cut. -/
def IncidentAt (source target : E → V) (v : V) (e : E) : Prop :=
  (source e = v ∧ target e ≠ v) ∨ (target e = v ∧ source e ≠ v)

instance (source target : E → V) (v : V) (e : E) : Decidable (IncidentAt source target v e) :=
  inferInstanceAs (Decidable ((source e = v ∧ target e ≠ v) ∨ (target e = v ∧ source e ≠ v)))

/-- The capacity incident at the vertex. -/
def indexedDegree (source target : E → V) (weight : E → ℕ) (v : V) : ℕ :=
  ∑ e, if IncidentAt source target v e then weight e else 0

/-- The crossing capacity incident at the vertex. -/
def incidentCut (source target : E → V) (weight : E → ℕ) (shore : V → Bool) (v : V) : ℕ :=
  ∑ e, if IncidentAt source target v e ∧ shore (source e) ≠ shore (target e) then weight e else 0

/-- Flip a single vertex's side of a cut. -/
def movedShore (shore : V → Bool) (v : V) : V → Bool :=
  fun w => if w = v then !shore w else shore w

/-- A shore with two distinct vertices of each color stays nontrivial
after moving any single vertex. -/
theorem moved_shore_nontrivial (shore : V → Bool) (v : V)
    (h : ∀ b, ∃ x y, x ≠ y ∧ shore x = b ∧ shore y = b) :
    NontrivialShore (movedShore shore v) := by
  intro b
  obtain ⟨x, y, hxy, hx, hy⟩ := h b
  by_cases he : x = v
  · exact ⟨y, by simp [movedShore, show y ≠ v from fun hh => hxy (he.trans hh.symm), hy]⟩
  · exact ⟨x, by simp [movedShore, he, hx]⟩

/-- Moving one vertex exchanges its incident crossing and noncrossing
edges and leaves the contributions of every other edge unchanged. -/
theorem moved_cut_exchange (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) (v : V) :
    cutValue source target weight (movedShore shore v) + 2 * incidentCut source target weight shore v =
      cutValue source target weight shore + indexedDegree source target weight v := by
  unfold cutValue incidentCut indexedDegree
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : source e = v <;> by_cases ht : target e = v
  · simp [IncidentAt, movedShore, hs, ht]
  · cases hc : shore (source e) <;> cases hd : shore (target e) <;>
      simp_all [IncidentAt, movedShore, two_mul]
  · cases hc : shore (source e) <;> cases hd : shore (target e) <;>
      simp_all [IncidentAt, movedShore, two_mul]
  · simp [IncidentAt, movedShore, hs, ht]

/-- For a minimum shore with at least two vertices on each side, no vertex
has more than half of its incident capacity crossing the shore. -/
theorem minimum_cut_local_fraction (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) (hmin : IsMinCut source target weight shore)
    (hproper : ∀ b, ∃ x y, x ≠ y ∧ shore x = b ∧ shore y = b) (v : V) :
    2 * incidentCut source target weight shore v ≤ indexedDegree source target weight v := by
  have hx := moved_cut_exchange source target weight shore v
  have hm := hmin.2 _ (moved_shore_nontrivial shore v hproper)
  omega

variable [Fintype V]

/-- The sum of the crossing incidences counts both ends of each crossing edge. -/
theorem sum_incident_cut (source target : E → V) (weight : E → ℕ) (shore : V → Bool) :
    (∑ v, incidentCut source target weight shore v) = 2 * cutValue source target weight shore := by
  unfold cutValue incidentCut
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : shore (source e) = shore (target e)
  · simp [hs]
  · have hne : source e ≠ target e := fun he => hs (congrArg shore he)
    simp only [hs, ite_false]
    calc
      _ = (∑ v : V, ((if source e = v then weight e else 0) +
          (if target e = v then weight e else 0))) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases ha : source e = v <;> by_cases hb : target e = v
        · exact (hne (ha.trans hb.symm)).elim
        · subst v
          simp [IncidentAt, hb, hs]
        · subst v
          simp [IncidentAt, ha, hs]
        · simp [IncidentAt, ha, hb]
      _ = _ := by simp [Finset.sum_add_distrib, two_mul]

/-- In a graph with positive minimum degree, the sum of the relative
crossing capacities is at most twice the cut-to-minimum-degree ratio,
hence at most two for a minimum cut. -/
theorem minimum_cut_fraction_budget (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) (delta : ℕ) (hpositive : 0 < delta)
    (hdegree : ∀ v, delta ≤ indexedDegree source target weight v)
    (hcut : cutValue source target weight shore ≤ delta) :
    (∑ v, (incidentCut source target weight shore v : ℝ) / indexedDegree source target weight v) ≤ 2 := by
  have hd : (0 : ℝ) < delta := by exact_mod_cast hpositive
  calc
    _ ≤ ∑ v, (incidentCut source target weight shore v : ℝ) / delta := by
      apply Finset.sum_le_sum
      intro v _
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (by exact_mod_cast hdegree v)
    _ = (2 * (cutValue source target weight shore : ℝ)) / delta := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_incident_cut, Nat.cast_mul,
        Nat.cast_ofNat]
    _ ≤ _ := (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcut) (by norm_num))

end Qatlib.Papers.StarCut22.MainResults
