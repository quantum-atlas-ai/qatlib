/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexBarrier
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time lower bounds at any fixed positive success probability

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Exact cancellation of the M^(-3/2) residual scale. -/
theorem cancel (hm : 0 < m) :
    ((m:ℝ)*Real.sqrt m)*(ρ m)^3 = 1 := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  rw [pow_succ,mul_mul_mul_comm,rho_square hm,one_mul,ρ,mul_inv_cancel₀ (by positivity)]

/-- Finite change of scale to the actual vertex count N. -/
theorem scale (hm : 0 < m) :
    nPow34 (Fintype.card (Vertex m)) ≤ 4*((m:ℝ)*Real.sqrt m) := by
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [count_real,nPow34]
  have hN : Real.sqrt (simplexN m) ≤ 2*(m:ℝ) := by
    have he : simplexN m ≤ (2*(m:ℝ))^2 := by unfold simplexN; nlinarith
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  have hq : Real.sqrt (Real.sqrt (simplexN m)) ≤ 2*Real.sqrt m := by
    have he : Real.sqrt (simplexN m) ≤ (2*Real.sqrt m)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  exact (mul_le_mul hN hq (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

/-- Probability of a direct measurement after any finite schedule. -/
def score (u : Vertex m) (L : List Pulse) := ‖run (search u) L (start m) u‖^2

/-- A desired success threshold yields a lower bound on the final amplitude. -/
theorem threshold (u : Vertex m) (L : List Pulse) (ha : 0 < a) (hp : a^2 ≤ score u L) :
    a ≤ ‖run (search u) L (start m) u‖ := by
  unfold score at hp
  nlinarith only [hp,ha,norm_nonneg (run (search u) L (start m) u)]

/-- A fixed number of arbitrarily large, even signed, rate choices cannot
beat the N^(3/4) scale at any fixed positive success probability. -/
theorem lower (hm : 0 < m) (u : Vertex m) (L : List Pulse)
    (ha : 0 < a) (hp : a^2 ≤ score u L) (hk : (4*L.length+1:ℝ)*ρ m ≤ a/2) :
    a*nPow34 (Fintype.card (Vertex m)) ≤ 48*elapsed L := by
  have he := (threshold u L ha hp).trans (any_rates hm u L)
  have ht : a ≤ 12*elapsed L*(ρ m)^3 := by linarith
  have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (m:ℝ)*Real.sqrt m)
  rw [mul_assoc (12*elapsed L),mul_comm ((ρ m)^3),cancel hm,mul_one] at hh
  linarith [mul_le_mul_of_nonneg_left (scale hm) ha.le]

/-- Uniform lower bound over all lists of at most k pieces and all marks.
The size threshold is independent of their actual rates and durations. -/
theorem few_switches (k : ℕ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : Vertex m) (L : List Pulse), L.length ≤ k →
      a^2 ≤ score u L → a*nPow34 (Fintype.card (Vertex m)) ≤ 48*elapsed L := by
  have hl : Tendsto (fun m => (4*k+1:ℝ)*ρ m) atTop (𝓝 0) := by
    simpa using rho_limit.const_mul (4*k+1:ℝ)
  have ht := hl.eventually_lt_const (show 0 < a/2 by positivity)
  refine (ht.and (eventually_gt_atTop 0)).mono fun m h u L hk hp => lower h.2 u L ha hp ?_
  have he : (L.length:ℝ) ≤ k := by exact_mod_cast hk
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (4*L.length+1:ℝ) ≤ 4*k+1)
    (rho_pos h.2).le) h.1.le

/-- With an amplitude cap B/M on the jumping rates the same order is
necessary even if the number of pieces grows arbitrarily quickly. -/
theorem many_switches (b : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : Vertex m) (L : List Pulse),
      (∀ p ∈ L, |p.1| ≤ b/(m:ℝ)) → a^2 ≤ score u L →
      a*nPow34 (Fintype.card (Vertex m)) ≤ 16*b*elapsed L := by
  have ht := rho_limit.eventually_lt_const (show 0 < a/4 by positivity)
  refine (ht.and (eventually_gt_atTop 0)).mono fun m h u L hb hp => ?_
  have he := (threshold u L ha hp).trans (bounded_rates h.2 u L hb)
  have hs : a ≤ 4*b*elapsed L*(ρ m)^3 := by linarith [h.1]
  have hh := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (m:ℝ)*Real.sqrt m)
  rw [mul_assoc (4*b*elapsed L),mul_comm ((ρ m)^3),cancel h.2,mul_one] at hh
  linarith [mul_le_mul_of_nonneg_left (scale h.2) ha.le]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
