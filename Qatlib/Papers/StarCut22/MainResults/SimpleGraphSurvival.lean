/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.OneTrialSurvival
public import Qatlib.Papers.StarCut22.MainResults.CutFractions

@[expose] public section

/-!
# Minimum-cut survival for a finite simple graph

This specializes the two-stage star trial to the real neighborhood and
cross-neighborhood of every vertex. A symmetric ordered-pair index
counts every edge twice and leaves both the minimum shore and the
relevant fractions unchanged.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters (IsMinCut)
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit weight at each oriented adjacent pair. -/
def orientedWeight (G : SimpleGraph V) [DecidableRel G.Adj] (e : V × V) : ℕ :=
  if G.Adj e.1 e.2 then 1 else 0

/-- The actual neighborhood of a vertex in the finite simple graph. -/
def starNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

/-- The actual vertices adjacent to a fixed vertex on the other shore. -/
def oppositeNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (shore : V → Bool) (v : V) :
    Finset V := (starNeighbors G v).filter fun u => shore u ≠ shore v

private theorem symmetric_incident (w : V × V → ℕ) (hs : ∀ x y, w (x,y) = w (y,x))
    (hloop : ∀ x, w (x,x) = 0) (v : V) :
    indexedDegree Prod.fst Prod.snd w v = 2 * ∑ u, w (v,u) := by
  have hpoint (e : V × V) :
      (if IncidentAt Prod.fst Prod.snd v e then w e else 0) =
        (if e.1 = v then w e else 0) + (if e.2 = v then w e else 0) := by
    rcases e with ⟨x, y⟩
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst x; subst y; simp [IncidentAt, hloop]
    · simp [IncidentAt, hx, hy]
    · simp [IncidentAt, hx, hy]
    · simp [IncidentAt, hx, hy]
  unfold indexedDegree
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ e : V × V, if e.1 = v then w e else 0) = ∑ u, w (v,u) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hsecond : (∑ e : V × V, if e.2 = v then w e else 0) = ∑ u, w (v,u) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs _ v]
  rw [hfirst, hsecond, two_mul]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem oriented_degree (v : V) :
    indexedDegree Prod.fst Prod.snd (orientedWeight G) v = 2 * (starNeighbors G v).card := by
  rw [symmetric_incident _ (fun x y => by simp [orientedWeight, G.adj_comm]) (fun x => by simp [orientedWeight])]
  simp [orientedWeight, starNeighbors]

private theorem oriented_crossing (shore : V → Bool) (v : V) :
    incidentCut Prod.fst Prod.snd (orientedWeight G) shore v = 2 * (oppositeNeighbors G shore v).card := by
  let w (e : V × V) : ℕ := if shore e.1 ≠ shore e.2 then orientedWeight G e else 0
  have hs (x y : V) : w (x,y) = w (y,x) := by
    simp [w, orientedWeight, eq_comm (a := shore x), G.adj_comm x y]
  have heq : incidentCut Prod.fst Prod.snd (orientedWeight G) shore v = indexedDegree Prod.fst Prod.snd w v := by
    unfold incidentCut indexedDegree
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : IncidentAt Prod.fst Prod.snd v e <;> simp [h, w]
  rw [heq, symmetric_incident w hs (fun x => by simp [w])]
  simp only [w, orientedWeight, ← ite_and, oppositeNeighbors, starNeighbors, Finset.filter_filter]
  rw [Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  simp [and_comm, ne_comm (a := shore u)]

/-- A nontrivial minimum cut with at least two vertices on either
shore survives actual uniform star contraction with probability at
least `2/3^13` at the density in Theorem 2.2. -/
theorem simple_graph_trial_survival (shore : V → Bool) (delta : ℕ)
    (hdelta : 0 < delta) (hdegree : ∀ v, delta ≤ (starNeighbors G v).card)
    (hcut : cutValue Prod.fst Prod.snd (orientedWeight G) shore ≤ 2 * delta)
    (hmin : IsMinCut Prod.fst Prod.snd (orientedWeight G) shore)
    (hproper : ∀ b, ∃ x y, x ≠ y ∧ shore x = b ∧ shore y = b) (hn : 2 ≤ Fintype.card V)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hdensity : 1200 * Real.log (Fintype.card V : ℝ) ≤ p * delta) :
    2 / (3 : ℝ)^13 ≤ (centerSample p hp₀ hp₁).expect
      (conditionalSurvival (G := G) (starNeighbors G) (fun v u => by simp [starNeighbors]) shore) := by
  refine one_trial_survival (G := G) p hp₀ hp₁ (starNeighbors G) (fun v u => by simp [starNeighbors])
    shore hn ?_ ?_ (fun v => hdensity.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree v) hp₀))
  · intro v
    have h := minimum_cut_local_fraction Prod.fst Prod.snd (orientedWeight G) shore hmin hproper v
    rw [oriented_crossing G, oriented_degree G] at h
    exact_mod_cast (show 2 * (oppositeNeighbors G shore v).card ≤ (starNeighbors G v).card by omega)
  · have h := minimum_cut_fraction_budget Prod.fst Prod.snd (orientedWeight G) shore (2 * delta)
      (by omega) (fun v => by rw [oriented_degree G]; exact Nat.mul_le_mul_left 2 (hdegree v)) hcut
    simp_rw [oriented_crossing G, oriented_degree G, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact h

end Qatlib.Papers.StarCut22.MainResults
