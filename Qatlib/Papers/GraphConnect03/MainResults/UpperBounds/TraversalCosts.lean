/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.ListMarking
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Worst-branch graph queries for the logarithmically amplified traversal

[DurrMhallaLei2003], Section 2, Theorem 1, bounds a traversal by the cost
of its verified searches. Here every supported branch of the measured
matrix or list algorithm obeys the bound with the same choice of window
and retry count as its error estimate.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

/-- A uniform real bound on the integer branch budget. A graph with n vertices
uses a search domain of width p and at most two raw graph accesses per mark. -/
theorem traversal_budget_bound {n p l multiplier : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (hm : multiplier ≤ 2) (hw : (qSearchWindow l : ℝ) ≤ (12/5)*Real.sqrt p) :
    let r := 4 * ((6*n).log2 + 1)
    ((2*n*(multiplier*(r*(2+qSearchWindow l))+1) : ℕ) : ℝ) ≤
      (402 / Real.log 2) * n * Real.sqrt p * Real.log n := by
  dsimp only
  let b := Real.log n / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ b := (one_le_div htwo).mpr (Real.log_le_log (by norm_num) hnR)
  have hs : 1 ≤ Real.sqrt (p : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    simpa using Real.sqrt_le_sqrt this
  have hscale : (6 : ℝ)*n ≤ (n : ℝ)^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnR 3
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ n)]
  have hl' := Real.log_le_log (by positivity : (0:ℝ) < 6*(n:ℝ)) hscale
  rw [Real.log_pow] at hl'
  have hlg := Real.log2_le_logb (6*n)
  simp only [Real.logb, Nat.cast_mul, Nat.cast_ofNat] at hlg
  have hlg' : (((6*n).log2 : ℕ) : ℝ) ≤ 4*b := by
    refine hlg.trans ?_
    dsimp [b]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hl' htwo.le
  have hr : (4:ℝ)*(((6*n).log2 : ℝ)+1) ≤ 20*b := by linarith
  have hwin : (2:ℝ) + qSearchWindow l ≤ 5 * Real.sqrt p := by linarith
  have hmR : (multiplier : ℝ) ≤ 2 := by exact_mod_cast hm
  have hcost := mul_le_mul_of_nonneg_left
    (mul_le_mul hr hwin (by positivity) (by linarith)) (by positivity : (0:ℝ) ≤ multiplier)
  have hcost' := mul_le_mul_of_nonneg_right hmR (by positivity : 0 ≤ 20*b*(5*Real.sqrt p))
  have hbase := one_le_mul_of_one_le_of_one_le hb hs
  have hj : (multiplier:ℝ)*((4*(((6*n).log2 : ℝ)+1))*(2+qSearchWindow l))+1 ≤
      201*b*Real.sqrt p := by linarith only [hcost.trans hcost',hbase]
  push_cast
  calc
    _ ≤ (2*(n:ℝ)) * (201*b*Real.sqrt p) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by dsimp [b]; ring

/-- With probability of failure at most a third, the matrix traversal decides
connectivity and every supported execution fits the paper's query bound. -/
theorem matrix_traversal_query_bound {n : ℕ} (hn : 2 ≤ n) (M : UndirectedMatrix n)
    (root : Vertex n) :
    ∃ l : ℕ, let r := 4*((6*n).log2+1)
      let row := fun u v => if M.adj u v then some v else none
      let run := randomizedDFS (quantumNeighbor (Nat.zero_lt_of_lt root.isLt) row l r 1 1)
        (2*n) (initState root)
      event run (fun out => ¬ (out.1.visited = Finset.univ ↔ M.Connected)) ≤
        ENNReal.ofReal (1/3) ∧ ∀ x ∈ run.support,
          (x.2 : ℝ) ≤ (402/Real.log 2)*n*Real.sqrt n*Real.log n := by
  obtain ⟨l,hw,he,hq⟩ := matrix_connectivity_with_error M root
  refine ⟨l,he,fun x hx => ?_⟩
  have h := traversal_budget_bound hn (Nat.zero_lt_of_lt root.isLt) (by decide : 1 ≤ 2) hw
  exact (Nat.cast_le.mpr (hq x hx)).trans (by simpa only [one_mul] using h)

/-- The list traversal returns the reachable set with error at most a third.
Every branch pays at most the stated bound for actual list marking and readout. -/
theorem list_traversal_query_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (L : ListInstance n k) (root : Vertex n) :
    ∃ l : ℕ, let r := 4*((6*n).log2+1)
      let run := randomizedDFS (listNeighborLaw L hk l r) (2*n) (initState root)
      event run (fun out => ¬ ∀ v, v ∈ out.1.visited ↔ L.Reach root v) ≤
        ENNReal.ofReal (1/3) ∧ ∀ x ∈ run.support,
          (x.2 : ℝ) ≤ (402/Real.log 2)*n*Real.sqrt k*Real.log n := by
  obtain ⟨l,hw,he,hq⟩ := list_dfs_readout_and_queries L hk root (4*((6*n).log2+1))
  refine ⟨l, he.trans (dfs_logarithmic_retries n (by omega)),fun x hx => ?_⟩
  exact (Nat.cast_le.mpr (hq x hx)).trans (traversal_budget_bound hn hk (le_refl 2) hw)

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
