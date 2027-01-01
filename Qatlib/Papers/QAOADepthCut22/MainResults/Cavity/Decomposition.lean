/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Top
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite expansion with a small factor for each top-level vertex

For m sites the field can be replaced by its difference from 1 at
every positive top level. Absorbing a scale n into this difference
leaves a coefficient choose(m,k)/n^k for k top-level vertices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

variable (β γ : Fin p → ℝ) (g : ℝ → ℂ) (t : ℕ)

/-- Multiply the path weights by a boundary field. -/
def field (u : Bits p → ℂ) : Bits p → ℂ := fun x => f β x * u x

/-- Complete-graph sum restricted to histories of level at most t. -/
def Z (m : ℕ) (u : Bits p → ℂ) :=
  partition (interaction γ g) (histories p t) m (field β u)

/-- The same sum with k prescribed vertices of level exactly t+1 and
a separate boundary field on those vertices. -/
def mixed (k m : ℕ) (v u : Bits p → ℂ) :=
  blocks (interaction γ g) (shell p t) (histories p t) k m (field β v) (field β u)

theorem mixed_zero (m : ℕ) (v u : Bits p → ℂ) :
    mixed β γ g t 0 m v u = Z β γ g t m u := rfl

theorem mixed_step (k m : ℕ) (v u : Bits p → ℂ) :
    mixed β γ g t (k+1) m v u =
      ∑ x ∈ shell p t, f β x * v x *
        mixed β γ g t k m (attach (interaction γ g) x v) (attach (interaction γ g) x u) := by
  have he (x : Bits p) (w : Bits p → ℂ) :
      attach (interaction γ g) x (field β w) = field β (attach (interaction γ g) x w) :=
    funext fun _ => mul_assoc _ _ _
  simp only [mixed,blocks,he]
  rfl

theorem strip (m : ℕ) (u : Bits p → ℂ) :
    Z β γ g (t+1) m u = splitSum m (fun k l =>
      mixed β γ g t k l (fun x => u x - 1) u) := by
  let v (x : Bits p) := if x ∈ shell p t then f β x * (u x - 1) else f β x * u x
  have hl (x : Bits p) (hx : x ∈ histories p t) : v x = field β u x :=
    ite_eq_right (fun ht => Finset.disjoint_left.mp (separate p t) ht hx)
  have hh (x : Bits p) (hx : x ∈ shell p t) :
      v x = field β (fun y => u y - 1) x := ite_eq_left hx
  have hr (x : Bits p) (hx : x ∈ shell p t) : reflect x ∈ shell p t := by
    simpa only [shell,Finset.mem_filter,Finset.mem_univ,reflect_level] using hx
  rw [Z,stack]
  refine Eq.trans ?_ (expansion _ (interaction_comm γ g) _ _ (separate p t) m v _ _ hh hl)
  refine erase (interaction_comm γ g) reflect_twice hr ?_ (separate p t) m ?_ (fun x hx => (hl x hx).symm)
  · intro x hx y hy
    rw [← stack] at hy
    exact reflect_left γ g (by rw [(show T x = t+1 from (Finset.mem_filter.mp hx).2)]
                               exact (Finset.mem_filter.mp hy).2)
  · intro x hx
    rw [hh _ hx,hh _ (hr x hx)]
    simp only [field,reflect_sign β hx]
    ring

/-- Rescaled change of the boundary field. -/
def change (n : ℕ) (u : Bits p → ℂ) (x : Bits p) := (n:ℂ) * (u x - 1)

theorem scaled (n k m : ℕ) (u : Bits p → ℂ) :
    mixed β γ g t k m (change n u) u =
      (n:ℂ)^k * mixed β γ g t k m (fun x => u x-1) u := by
  have he : field β (change n u) = fun x => (n:ℂ) * (field β (fun y => u y-1) x) := by
    funext x
    exact mul_left_comm _ _ _
  rw [mixed,he,scale]
  rfl

/-- The rescaled expansion has finite support, independently of
the analytic estimates used later to pass to the limit. -/
theorem rescaled {n : ℕ} (hn : 0 < n) (m : ℕ) (u : Bits p → ℂ) :
    Z β γ g (t+1) m u =
      ∑' k : ℕ, (m.choose k : ℂ) / (n:ℂ)^k *
        mixed β γ g t k (m-k) (change n u) u := by
  rw [strip,splitSum,tsum_eq_sum (s := Finset.range (m+1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [scaled]
    have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero k hne)]
  · intro k hk
    have h : m < k := by simp only [Finset.mem_range] at hk;omega
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_div,zero_mul]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
