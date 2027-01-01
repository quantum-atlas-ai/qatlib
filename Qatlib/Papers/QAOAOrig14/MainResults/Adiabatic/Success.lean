/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Maximum

@[expose] public section

/-!
# Concentration on the full set of optimizing strings

A nonoptimal bit string misses at least one clause against the optimum.
The resulting success statement includes all maximizing strings.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Optimization
variable (C : Clauses V I)

omit [DecidableEq V] [Fintype V] in
/-- The total score is exactly the number of satisfied predicates. -/
theorem cost_count (z : V → Bool) :
    C.cost z = (Finset.univ.filter fun i => C.sat i z).card := by
  simp [Clauses.cost,Clauses.score,Finset.sum_boole]

/-- An outcome with a suboptimal score has deficit at least one. -/
theorem score_separation (z : V → Bool) (h : C.cost z ≠ best C) :
    C.cost z + 1 ≤ best C := by
  have hlt : C.cost z < best C := lt_of_le_of_ne
    (Finset.le_sup' C.cost (Finset.mem_univ z)) h
  obtain ⟨x,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C.cost
  change best C = C.cost x at he
  rw [he,cost_count,cost_count] at hlt
  rw [he,cost_count,cost_count]
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)

/-- Total Born mass of the classical solutions at the given angles. -/
def success (a : Angles p) :=
  ∑ z with C.cost z = best C, probability a.1 a.2 C.cost z

/-- One-shot success is bounded below by one minus the objective deficit. -/
theorem success_bounds (a : Angles p) :
    1 - (best C - objective C a) ≤ success C a ∧ success C a ≤ 1 := by
  let w := probability a.1 a.2 C.cost
  have hn (z) : 0 ≤ w z := probability_nonneg _ _ _ z
  have hu : ∑ z, w z = 1 := probability_total _ _ _
  have hl (z) : w z - (w z * best C - w z * C.cost z) ≤
      if C.cost z = best C then w z else 0 := by
    split
    · next h => rw [h];simp
    · next h => nlinarith only [mul_le_mul_of_nonneg_left (score_separation C z h) (hn z)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hu,one_mul,
    ← Finset.sum_filter] at h
  refine ⟨h,?_⟩
  rw [← hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => hn z

/-- Any choice of exact depth maximizers has one-shot solution probability
converging to one, including when the optimal bit string is nonunique. -/
theorem success_limit (a : ∀ p, Angles p) (ha : ∀ p, objective C (a p) = maximum C p) :
    Tendsto (fun p => success C (a p)) atTop (𝓝 1) := by
  have ht := (equation10 C).const_sub (best C)
  rw [sub_self] at ht
  have ht' := ht.const_sub 1
  rw [sub_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
    (fun p => by simpa only [ha] using (success_bounds C (a p)).1)
    (fun p => (success_bounds C (a p)).2)

/-- The explicit mesh, without an angle oracle, also gives arbitrarily
high success probability in one measurement. -/
theorem near_certain {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ p : ℕ in atTop,
      angles τ p ∈ box p ∧ 1 - ε < success C (angles τ p) := by
  obtain ⟨τ,hτ,hd⟩ := near_optimal C hε
  refine ⟨τ,hτ,hd.mono ?_⟩
  rintro p ⟨hp,he⟩
  exact ⟨hp,lt_of_lt_of_le (by linarith only [he]) (success_bounds C _).1⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
