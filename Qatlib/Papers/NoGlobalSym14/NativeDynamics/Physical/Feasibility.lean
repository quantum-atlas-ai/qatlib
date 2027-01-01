/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LocalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growth conditions forced by realizability

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Exact parameter relation in real arithmetic, including the two
natural subtraction side conditions. -/
theorem relation (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    (k:ℝ)*(k-l-1) = (n-k-1:ℝ)*m := by
  have e := parameter_identity G h (by omega)
  have hl : l+1 ≤ k := by
    have hp : 0 < k * (k-l-1) := by rw [e]; exact Nat.mul_pos (by omega) hm
    by_contra bad
    rw [show k-l-1 = 0 by omega,mul_zero] at hp
    omega
  have hc := congrArg (fun a : ℕ => (a:ℝ)) e
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k-l),
    Nat.cast_sub (by omega : l ≤ k),Nat.cast_sub (by omega : 1 ≤ n-k),
    Nat.cast_sub (by omega : k ≤ n),Nat.cast_one] at hc
  exact hc

omit [DecidableEq V] in
/-- The exact numerator in equation (8). -/
theorem numerator (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    (k:ℝ)*(k-l+m) = (n-1:ℝ)*m + k := by
  linarith only [relation h hb hm]

/-- Local intersections give a bound on k² in terms of μN. No
classification of graph families or automorphism assumption is used. -/
theorem feasible (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    (k:ℝ)*(k+m+1) ≤ 2*(n-1:ℝ)*m := by
  have hl : 2*(l:ℝ)+3 ≤ k+m := by exact_mod_cast local_bound h hb hm
  linarith only [numerator h hb hm,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) k)]

/-- Simpler bound sufficient for the two dynamical estimates. -/
theorem square_bound (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) :
    (k:ℝ)^2 ≤ 2*(n-1:ℝ)*m := by
  refine le_trans ?_ (feasible h hb hm)
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) m]

/-- The quantity that needs to vanish to justify the second
approximation in (9) is bounded by four over the degree. -/
theorem normalization_scale (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    (k:ℝ)^3 / ((m:ℝ)*n)^2 ≤ 4/(k:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (k:ℝ)^2 ≤ 2*m*n := by
    linarith only [square_bound h hb hm,Nat.cast_nonneg (α:=ℝ) m]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) e 2]

omit [DecidableEq V] in
/-- Uniform divergence of the degree with the vertex count. -/
theorem large_degree (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) : Real.sqrt n ≤ 2*(k:ℝ) := by
  have ht := ParamFacts.source_degree_lower_bound G h (by omega) hk hm
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
