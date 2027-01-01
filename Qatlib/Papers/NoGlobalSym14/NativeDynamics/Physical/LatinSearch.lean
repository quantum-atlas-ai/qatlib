/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.EightLines
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinParameters
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Law
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Search on an explicit family of rigid strongly regular graphs

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels


namespace Latin

/-- Order of the Latin square at index t. -/
def side (t : ℕ) := 8*(2*t+1)

/-- This order gives genuinely noncomplete graphs. -/
theorem large_side (t : ℕ) : 8 ≤ side t := by unfold side; omega

/-- The graph has the same parameters as the Latin square graphs
discussed in the article. -/
theorem example_srg (t : ℕ) :
    (graph (exampleBoard t)).IsSRGWith ((side t)^2) (3*(side t-1)) (side t) 6 := by
  have he : Fintype.card (High t × Fin 8) = side t := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,side,mul_comm]
  have h := parameters (exampleBoard t) (by rw [he]; exact le_trans (by decide) (large_side t))
  rw [he] at h
  exact h

/-- Both the vertex count and degree are unbounded along this family. -/
theorem examples : family (fun t => graph (exampleBoard t)) (fun t => (side t)^2)
    (fun t => 3*(side t-1)) side (fun _ => 6) := by
  constructor
  · apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with t ht
    have hs : n ≤ side t := by unfold side; omega
    exact hs.trans (Nat.le_self_pow (by decide) _)
  · apply Eventually.of_forall
    intro t
    have h := large_side t
    have hk : 0 < 3*(side t-1) := by omega
    have hb : 3*(side t-1) + 1 < (side t)^2 := by
      nlinarith [Nat.sub_add_cancel (show 1 ≤ side t by omega)]
    exact ⟨example_srg t,hk,hb,by norm_num⟩

/-- The search rate from equation (7) at the given index. -/
def tuning (t : ℕ) := gammaC2 (↑(3*(side t-1) : ℕ)) (↑((side t)^2 : ℕ)) (↑(6:ℕ))

/-- An explicit unbounded sequence of graphs with no nonidentity
automorphisms, on which the physical success probability tends to one
for every choice of the marked vertex. -/
theorem asymmetric_search (w : (t : ℕ) → Cell (exampleBoard t)) :
    (∀ t, Rigid (exampleBoard t)) ∧ Tendsto (fun t =>
      success (graph (exampleBoard t)) (w t) (tuning t) (stop ((side t)^2))) atTop (𝓝 1) :=
  ⟨example_rigid,case_two examples w⟩

/-- On the same graphs no sequence of fixed-rate searches can attain
success tending to one in time of smaller order than the side length. -/
theorem asymmetric_lower (w : (t : ℕ) → Cell (exampleBoard t)) {γ T : ℕ → ℝ}
    (ht : ∀ᶠ t in atTop, 0 ≤ T t)
    (hp : Tendsto (fun t => success (graph (exampleBoard t)) (w t) (γ t) (T t)) atTop (𝓝 1)) :
    ∀ᶠ t in atTop, (side t : ℝ)/8 ≤ T t := by
  simpa only [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] using time_needed examples w ht hp

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
