/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedGap
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrections to both joined-clique entries of Table II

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- A graph at each sufficiently large size. Both eigenvalues are
computed with respect to the actual two-endpoint bridge. -/
def spectrum (f g : ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ j : Fin m, Gap (laplacian j) (f m) ∧
    Gap (normalized (laplacian j) (degrees j)) (g m)

/-- Existence of a pair of level sequences, avoiding vacuous assertions. -/
theorem realized : ∃ f g, spectrum f g := by
  have h : ∀ m : ℕ, ∃ x y : ℝ, 2 ≤ m → ∃ j : Fin m, Gap (laplacian j) x ∧
      Gap (normalized (laplacian j) (degrees j)) y := by
    intro m
    by_cases hm : 2 ≤ m
    · let j : Fin m := ⟨0, lt_trans Nat.zero_lt_one hm⟩
      obtain ⟨x,hx,_⟩ := algebraic hm j
      obtain ⟨y,hy,_⟩ := normalized_gap hm j
      exact ⟨x,y,fun _ => ⟨j,hx,hy⟩⟩
    · exact ⟨0,0,fun hm' => (hm hm').elim⟩
  choose f g hfg using h
  exact ⟨f,g,(eventually_ge_atTop 2).mono hfg⟩

variable {f g : ℕ → ℝ}

/-- Simultaneous two-sided estimates independent of the bridge labeling. -/
theorem corrected (h : spectrum f g) :
    ∀ᶠ m : ℕ in atTop, (1/(2*(m:ℝ)) ≤ f m ∧ f m ≤ 2/(m:ℝ)) ∧
      (1/(m:ℝ)^2 ≤ g m ∧ g m ≤ 3/(m:ℝ)^2) := by
  refine (h.and (eventually_ge_atTop 2)).mono fun m h => ?_
  obtain ⟨⟨j,hf,hg⟩,hm⟩ := h
  obtain ⟨x,hx,_,ax⟩ := algebraic hm j
  obtain ⟨y,hy,_,ay⟩ := normalized_gap hm j
  rw [IsLeast.unique hf hx,IsLeast.unique hg hy]
  exact ⟨ax,ay⟩

/-- The unnormalized gap tends to zero, and so does N times the
normalized gap, where N = 2m. -/
theorem vanishing (h : spectrum f g) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto (fun m : ℕ => (2:ℝ)*m*g m) atTop (𝓝 0) := by
  have hc := corrected h
  constructor
  · refine squeeze_zero' ?_ (hc.mono fun m hm => hm.1.2)
      (tendsto_natCast_atTop_atTop.const_div_atTop 2)
    exact hc.mono fun m hm => (show 0 ≤ 1/(2*(m:ℝ)) by positivity).trans hm.1.1
  · apply squeeze_zero' _ _ (tendsto_natCast_atTop_atTop.const_div_atTop 6)
    · exact hc.mono fun m hm =>
        mul_nonneg (by positivity) ((show 0 ≤ 1/(m:ℝ)^2 by positivity).trans hm.2.1)
    · refine (hc.and (eventually_gt_atTop 0)).mono fun m hm => ?_
      have hn : (0:ℝ) < m := by exact_mod_cast hm.2
      refine (mul_le_mul_of_nonneg_left hm.1.2.2 (by positivity : 0 ≤ (2:ℝ)*m)).trans_eq ?_
      field_simp
      norm_num

/-- Both proposed asymptotic lower bounds fail separately. -/
theorem table (h : spectrum f g) (hc : 0 < c) :
    (¬ ∀ᶠ m : ℕ in atTop, c ≤ f m) ∧ (¬ ∀ᶠ m : ℕ in atTop, c/(2*(m:ℝ)) ≤ g m) := by
  obtain ⟨hf,hg⟩ := vanishing h
  constructor
  · intro ha
    obtain ⟨m,hm,hm'⟩ := (ha.and (hf.eventually_lt_const hc)).exists
    exact hm'.not_ge hm
  · intro ha
    obtain ⟨m,hm,hn,hl⟩ :=
      (ha.and ((eventually_gt_atTop 0).and (hg.eventually_lt_const hc))).exists
    rw [div_le_iff₀ (by positivity),mul_comm] at hm
    exact hl.not_ge hm

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
