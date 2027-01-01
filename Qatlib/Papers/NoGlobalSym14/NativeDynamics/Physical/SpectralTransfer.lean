/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Lowest
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Constants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit two-eigenstate expansion of the full search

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

/-- The true lowest two modes, their gap and the projection error at
arbitrary physical time. Neither the graph family nor the time enters
the error constant. -/
theorem physical (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    ∃ (r s : ℝ) (u v : EuclideanSpace ℂ V),
      accurate G w n k m (-1) r u ∧ accurate G w n k m 1 s v ∧
      ⟪u,v⟫_ℂ = 0 ∧ ρ n*r < 0 ∧ 0 < ρ n*s ∧
      |(ρ n*s - ρ n*r)-2*ρ n| ≤ 112/(n:ℝ) ∧
      (∀ (x : ℝ) (z : EuclideanSpace ℂ V), x < 1/4 →
        op (driven G w n k m) z = (x:ℂ) • z → z ≠ 0 →
        (x = ρ n*r ∧ ∃ c : ℂ, z = c • u) ∨ (x = ρ n*s ∧ ∃ c : ℂ, z = c • v)) ∧
      ∀ t : ℝ, ‖walk (driven G w n k m) t (initial V) -
        (⟪u,initial V⟫_ℂ • (phase (ρ n*r) t • u) +
         ⟪v,initial V⟫_ℂ • (phase (ρ n*s) t • v))‖ ≤ radius n k := by
  obtain ⟨r,u,hu⟩ := exists_mode h hn hk hb hm w (show |(-1:ℝ)| = 1 by norm_num)
  obtain ⟨s,v,hv⟩ := exists_mode h hn hk hb hm w (show |(1:ℝ)| = 1 by norm_num)
  obtain ⟨ha,hb',he⟩ := gap hn hu hv
  exact ⟨r,s,u,v,hu,hv,distinct h hn hu hv,ha,hb',he,
    fun _ _ => exhaust h hn hk hb hm hu hv,all_times h hn hu hv⟩

/-- Uniform comparison with the source's amplitude prefactor in its
actual normalization convention. -/
theorem source_overlap (h : G.IsSRGWith n k l m) (hn : 0 < n) (hq : |q| = 1)
    {x : EuclideanSpace ℂ V} (hx : accurate G w n k m q s x) :
    ‖(Real.sqrt 2:ℂ) * x w + (q:ℂ)*(overlap n k l m:ℂ)‖ ≤
      radius n k + ρ n + |overlap n k l m-1| ∧
    ‖(Real.sqrt 2:ℂ)*⟪initial V,x⟫_ℂ - 1‖ ≤ radius n k + ρ n := by
  obtain ⟨ha,hi⟩ := overlaps h hn hq hx
  refine ⟨?_,hi⟩
  have he : (Real.sqrt 2:ℂ) * x w + (q:ℂ)*(overlap n k l m:ℂ) =
      ((Real.sqrt 2:ℂ)*x w + q) + (q:ℂ)*((overlap n k l m-1:ℝ):ℂ) := by push_cast;ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,hq,one_mul]

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
