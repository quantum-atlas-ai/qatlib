/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Terminal localization and the weighted edge estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {ε : ℝ}

/-- If the limiting time is the terminal time, any peak has sublinear weight. -/
theorem terminal_peak (hU : (U : Filter ℕ) ≤ atTop) (hs : Tendsto S U (𝓝 1))
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n)) (hj : ∀ᶠ n in U, Peak n (X n) (J n)) :
    Tendsto (fun n => position n (J n)) U (𝓝 0) := by
  obtain ⟨u,_,hu⟩ := site_limit hU (hj.mono fun _ h => h.1)
  rw [← final_best (peak_limit hU hs hm hj hu)]
  exact hu

/-- A sublinear weight costs an arbitrarily small exponential rate to reach from the left. -/
theorem short_limit (hl : l ≤ atTop)
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n)) (hj : Tendsto (fun n => position n (J n)) l (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ i ≤ J n, X n (J n) ≤ exp (n*ε)*X n i := by
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  have hh := (hj.mul_const (log (1+ratioCost q/δ))).const_add δ
  rw [zero_mul,add_zero] at hh
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl,hm,
    hj.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hh.eventually (gt_mem_nhds (show δ < ε from half_lt_self hε))] with n hn hx hr ht
  have h₁ : 2*J n ≤ n := by
    have he := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp (show (J n:ℝ)/n < 1/2 from hr)
    exact_mod_cast (show (2:ℝ)*J n ≤ n by linarith only [he])
  intro i hi
  exact (hx.short hi h₁ hd).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)))
    (hx.pos (by omega : i ≤ n)).le)

/-- The local flux of the physical ground state across a cut. -/
def flux (n : ℕ) (s : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  hopping n k s*(x k*x (k+1))

/-- Every interior flux is strictly positive, even very close to the endpoint. -/
theorem Mode.flux_pos (h : Mode q n s x) (hk : k < n) : 0 < flux n s x k :=
  mul_pos (edge_scale h.1 h.time.2 hk).1 (mul_pos (h.pos hk.le) (h.pos hk))

/-- The neighboring square on the right is controlled by the flux with
only a linear cost, uniformly over all times less than one. -/
theorem Mode.next_square (h : Mode q n s x) (hk : k < n) :
    x (k+1)^2 ≤ 100*ratioCost q*n*flux n s x k := by
  unfold flux
  linarith only [mul_le_mul_of_nonneg_right (h.ratios hk).2 (h.pos hk).le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
