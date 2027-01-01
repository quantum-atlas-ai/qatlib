/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Concentration and the sample size in Section III

At fixed depth and degree the single-shot standard deviation is at
most a fixed coefficient times √m. The confidence guarantee below
keeps the coefficient explicit when p grows.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open Qatlib.Concepts.MonteCarloMean.FinDistBounds
variable [Fintype V] [Fintype G.edgeSet] (β γ : Fin p → ℝ)
    {D : ℕ} (hd : ∀ x, G.degree x ≤ D+1)

omit [G.LocallyFinite] in
/-- The original angle-dependent objective is exactly the measured cut mean. -/
theorem expected :
    (distribution β γ G).expect (cut G.edgeFinset) = (instanceOf G).mean β γ := by
  rw [← instance_cost]
  rfl

include hd in
/-- Direct standard-deviation consequence of Eq. (30). -/
theorem deviation :
    Real.sqrt ((distribution β γ G).variance (cut G.edgeFinset)) ≤
      Real.sqrt (2 * widthSum D (2*p+1)) * Real.sqrt G.edgeFinset.card := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (equation30 β γ hd)

include hd in
/-- Product-law tail of the observed sample mean for any positive
tolerance and any positive number of preparations. -/
theorem tail {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    (distribution β γ G).probEvent (fun ω : Fin r → V → Bool =>
      ε < |FinDist.avg (cut G.edgeFinset) ω - (instanceOf G).mean β γ|) ≤
      (2 * widthSum D (2*p+1) * G.edgeFinset.card) / (r * ε^2) := by
  rw [← expected]
  exact ((distribution β γ G).chebyshev_avg _ hr ε hε).trans
    (div_le_div_of_nonneg_right (equation30 β γ hd) (by positivity))

include hd in
/-- A single outcome has the same tail bound with no averaging gain.
In particular an excess of order m has probability at most order 1/m
at fixed degree and depth. -/
theorem single_tail {ε : ℝ} (hε : 0 < ε) :
    (distribution β γ G).probEvent (fun ω : Fin 1 → V → Bool =>
      ε < |cut G.edgeFinset (ω 0) - (instanceOf G).mean β γ|) ≤
      (2 * widthSum D (2*p+1) * G.edgeFinset.card) / ε^2 := by
  simpa [FinDist.avg,Fin.sum_univ_one] using! tail β γ hd (by decide : 0 < 1) hε

include hd in
/-- At least 2·widthSum(D,2p+1)·m² samples suffice for error at most
one except with probability at most 1/m. -/
theorem page_seven {r : ℕ} (hm : 0 < G.edgeFinset.card)
    (hr : 2 * widthSum D (2*p+1) * G.edgeFinset.card^2 ≤ r) :
    (distribution β γ G).probEvent (fun ω : Fin r → V → Bool =>
      1 < |FinDist.avg (cut G.edgeFinset) ω - (instanceOf G).mean β γ|) ≤
      1/(G.edgeFinset.card:ℝ) := by
  have hw : 0 < widthSum D (2*p+1) := by rw [width_step]; omega
  have hn : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine (tail β γ hd hn (by norm_num : (0:ℝ) < 1)).trans ?_
  rw [one_pow,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_assoc _ (G.edgeFinset.card:ℝ),← pow_two]
  exact_mod_cast hr

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
