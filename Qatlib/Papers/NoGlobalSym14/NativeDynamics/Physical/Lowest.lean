/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Secular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of the lowest pair on the full vertex set

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- First divided difference of the physical polynomial. -/
theorem divide {x y : ℝ} (hx : polynomial3 n k m x = 0)
    (hy : polynomial3 n k m y = 0) (hne : x ≠ y) :
    small n - (x+y)*(1+weight n k m) + gain n k m*(x^2+x*y+y^2) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold polynomial3 at hx hy
  linear_combination hx - hy

/-- A third distinct root cannot lie below the physical cutoff. -/
theorem two_roots (hg : 0 ≤ gain n k m) (hg' : gain n k m ≤ 2) {x y z : ℝ}
    (hx : polynomial3 n k m x = 0) (hy : polynomial3 n k m y = 0)
    (hz : polynomial3 n k m z = 0) (hxy : x ≠ y)
    (ha : x ≤ 1/16) (hb : y ≤ 1/16) (hc : z < 1/4) :
    z = x ∨ z = y := by
  by_contra! hne
  have e1 := divide hx hy hxy
  have e2 := divide hx hz hne.1.symm
  have e : gain n k m*(x+y+z) = 1+weight n k m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne.2.symm)
    linear_combination e1 - e2
  have hw : 0 ≤ weight n k m := by unfold weight; positivity
  have hsum : x+y+z ≤ 3/8 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hsum hg,hg',hw,e]

/-- Simplicity follows by removing one marked coordinate from the
other, without assuming an automorphism of the graph. -/
theorem simple (h : G.IsSRGWith n k l m) (hk : 8 ≤ k) (hb : k+1 < n)
    (hm : 0 < m) {x : ℝ} (hx : x < 1/4)
    {u v : EuclideanSpace ℂ V} (hu : op (driven G w n k m) u = (x:ℂ) • u)
    (hv : op (driven G w n k m) v = (x:ℂ) • v) (hne : v ≠ 0) :
    ∃ c : ℂ, u = c • v := by
  have hz : v w ≠ 0 := fun e => hne (detect h hk hb hm hx hv e)
  refine ⟨u w / v w,sub_eq_zero.mp (detect (w:=w) h hk hb hm hx ?_ ?_)⟩
  · rw [map_sub,map_smul,hu,hv,smul_sub,smul_comm]
  · rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self]

/-- These are the full graph's two lowest simple eigenvalues, separated
from every other energy by a fixed positive cutoff. -/
theorem exhaust (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {u v : EuclideanSpace ℂ V} {r : ℝ}
    (hu : accurate G w n k m (-1) r u) (hv : accurate G w n k m 1 s v)
    {z : EuclideanSpace ℂ V} {x : ℝ} (hx : x < 1/4)
    (hz : op (driven G w n k m) z = (x:ℂ) • z) (hne : z ≠ 0) :
    (x = ρ n*r ∧ ∃ c : ℂ, z = c • u) ∨
      (x = ρ n*s ∧ ∃ c : ℂ, z = c • v) := by
  have hk' : 8 ≤ k := by
    have he := large_degree h hk hb hm
    have ht : 256 ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 256^2 ≤ n))
    exact_mod_cast (by linarith : (8:ℝ) ≤ k)
  obtain ⟨ha,hr⟩ := accurate_equation h hn hk' hb hm (by norm_num) hu
  obtain ⟨hb',hs⟩ := accurate_equation h hn hk' hb hm (by norm_num) hv
  have hq := required h hk' hb hm hx hz hne
  have hg := gain_bound h hk hb hm
  have hd := gap hn hu hv
  rcases two_roots hg.1 hg.2.1 hr hs hq (hd.1.trans hd.2.1).ne ha hb' hx with e|e
  · subst x
    exact .inl ⟨rfl,simple h hk' hb hm hx hz hu.2.1
      (norm_pos_iff.mp (by rw [hu.1];norm_num))⟩
  · subst x
    exact .inr ⟨rfl,simple h hk' hb hm hx hz hv.2.1
      (norm_pos_iff.mp (by rw [hv.1];norm_num))⟩

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
