/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Independent
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Flip
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.DepthOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests for optimal cut strings

An edge contributes one if cut and one half otherwise. This
choice allows a common estimate for the even and odd rings:
an optimal string has product at least one half over any subset
of edges. The expected value per edge at depth one is 7/8.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix Graph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type}

/-- Local test giving half credit for an uncut edge. -/
def weight (e : Sym2 V) (x : V → Bool) := (1 + score e x)/2

/-- Both values lie in the unit interval. -/
theorem weight_range (e : Sym2 V) (x : V → Bool) : weight e x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := score_range e x
  unfold weight
  constructor <;> linarith

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {u v : V}

/-- The test has the original edge's local Heisenberg support. -/
theorem weight_support {p : ℕ} (β γ : Fin p → ℝ) (h : G.Adj u v) :
    ActsOn (sitesAt G p u v)
      (pull (circuit p β γ (cut G.edgeFinset)) (driver (weight s(u,v)))) := by
  have he : driver (weight s(u,v)) =
      (1/2:ℂ) • (1 + driver (score s(u,v))) := by
    ext x y
    by_cases hx : x = y <;> simp [driver,weight,hx]
    ring
  let U := circuit p β γ (cut G.edgeFinset)
  have hu : Uᴴ * U = 1 := (circuit_unitary β γ (cut G.edgeFinset)).1
  change ActsOn _ (Uᴴ * driver (weight s(u,v)) * U)
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,hu]
  intro i hi
  obtain ⟨hx,hz⟩ := local_wires β γ h i hi
  exact ⟨((Commute.one_right _).add_right hx).smul_right _,
    ((Commute.one_right _).add_right hz).smul_right _⟩

omit [G.LocallyFinite] in
/-- Mean of the local test in terms of the original measured edge value. -/
theorem weight_expect {p : ℕ} (β γ : Fin p → ℝ) (e : Sym2 V) :
    (distribution β γ G).expect (weight e) = (1 + edgeScore G β γ e)/2 := by
  have he : (distribution β γ G).expect (score e) = edgeScore G β γ e := by
    simp only [distribution,Sampling.law,FinDist.expect,instance_cost]
    exact observe_cut (cut G.edgeFinset) β γ e
  rw [← he,FinDist.expect,FinDist.expect]
  simp only [weight,← mul_div_assoc,mul_add,mul_one,← Finset.sum_div,
    Finset.sum_add_distrib,FinDist.sum_one]

/-- If the one-layer expectation is three quarters per edge then
every selected test has mean 7/8 at these same angles. -/
theorem weight_seven_eighths (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V) (β γ : Fin 1 → ℝ)
    (hm : (instanceOf G).mean β γ = Fintype.card V * (3/4:ℝ)) (h : G.Adj u v) :
    (distribution β γ G).expect (weight s(u,v)) = 7/8 := by
  have hp : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  rw [mean_path hd hc hn] at hm
  rw [weight_expect,common_edge hd hc hn _ _ h,mul_left_cancel₀ hp hm]
  norm_num

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
