/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.LimitBase
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of the full complete-graph partition sum

For each fixed number of upper-level sites only the already proved
lower-level limit enters. The finite-population bound then permits
summation over the number of such sites by dominated convergence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

open Filter Topology

variable {β γ : Fin p → ℝ} {g : ℕ → ℝ → ℂ} {t : ℕ}

theorem mixed_limit (h : regular γ g) (hz : converges β γ g t) (k r : ℕ)
    {u v : ℕ → Bits p → ℂ} {d e : Bits p → ℂ} (hu : ∀ n x, ‖u n x‖ ≤ 1)
    (hd : tangent u d) (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (e x))) :
    Tendsto (fun n => mixed β γ (g n) t k (n-r) (v n) (u n))
      atTop (𝓝 (response β γ t d * (upperTerm β γ t e)^k)) := by
  induction k generalizing u v d with
  | zero =>
    rw [pow_zero,mul_one]
    exact hz r u d hu hd
  | succ k ih =>
    let K := fun n => interaction γ (g n)
    have term (x : Bits p) (hx : x ∈ shell p t) :
        Tendsto (fun n => f β x * v n x *
          mixed β γ (g n) t k (n-r) (attach (K n) x (v n)) (attach (K n) x (u n)))
          atTop (𝓝 (response β γ t d * (upperTerm β γ t e)^k *
            (weight β γ p x * e x))) := by
      have he := ih (u := fun n => attach (K n) x (u n))
        (v := fun n => attach (K n) x (v n))
        (fun n => attach_bound (hu n) (h.2.1 n x))
        (hd.mul (h.2.2 x))
        (fun y => by
          have hh := (hv y).mul ((h.2.2 x).one y)
          rw [mul_one] at hh
          exact hh)
      have ht : T x ≤ t+1 := (show T x = t+1 from (Finset.mem_filter.mp hx).2).le
      rw [response_add,response_vertex β γ ht] at he
      convert ((hv x).const_mul (f β x)).mul he using 2
      rw [weight]
      ring
    simp only [mixed_step]
    have hh := tendsto_finsetSum (shell p t) term
    rw [← Finset.mul_sum] at hh
    rw [pow_succ,← mul_assoc]
    exact hh

theorem limit_succ (h : regular γ g) (hz : converges β γ g t) :
    converges β γ g (t+1) := by
  intro r u d hu hd
  obtain ⟨A,hA,ha⟩ := hd.bound hu
  obtain ⟨L,hL,hk⟩ := h.bound
  let B := budget β L t
  let v := fun n k => mixed β γ (g n) t k (n-r-k) (change n (u n)) (u n)
  have he (k : ℕ) : Tendsto (fun n => v n k) atTop
      (𝓝 (response β γ t d * (upperTerm β γ t d)^k)) := by
    simp only [v,Nat.sub_sub]
    exact mixed_limit h hz k (r+k) hu hd hd
  have hb : ∀ᶠ n in atTop, ∀ k, ‖v n k‖ ≤ Real.exp (A*B) * (A * rate β t L B)^k := by
    filter_upwards [ha,hk,eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn k
    exact mixed_bound hL h₂ (uniform hn hL (h.1 n) h₂ β t) k
      (by omega) hA hA h₁ h₁.2
  rw [response_step]
  refine (series_limit r he hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (rescaled β γ (g n) t hn (n-r) (u n)).symm

/-- The finite complete-graph sum has the asserted exponential
limit on every level, up to and including the whole alphabet. -/
theorem all_levels (β : Fin p → ℝ) (h : regular γ g) (t : ℕ) : converges β γ g t := by
  induction t with
  | zero => exact limit_zero β h
  | succ _ ih => exact limit_succ h ih

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
