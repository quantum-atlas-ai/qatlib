/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LevelPair
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical energy pair at the final resonance

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Exact size of both residuals at 1/M, including possible internal
bridges among the active rows. -/
theorem Layout.last_bounds (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card) (hk : 0 < k) :
    ‖op (generator F (1/m)) (uniform (rows R)) - ((-1:ℝ):ℂ) • uniform (rows R) +
      (lastCoupling m k:ℂ) • uniform F‖ ≤ 2*(ρ m)^2 ∧
    ‖op (generator F (1/m)) (uniform F) - ((-1:ℝ):ℂ) • uniform F +
      (lastCoupling m k:ℂ) • uniform (rows R)‖ ≤ 2*(ρ m)^2 := by
  have e := h.detuned_last hm hp hk (1/m)
  unfold Detuned lastResidual at e
  rw [last_diag hm hk,mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0),sub_self,
    abs_zero,zero_mul,add_zero,Complex.ofReal_zero,zero_smul,sub_zero,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/m)] at e
  rwa [rho_sq]

/-- A pair of actual eigenvalues near −1 ± √(k/M), with O(1/M)
error on each energy. -/
theorem Layout.last_spectrum (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card) (hk : 0 < k)
    (hs : lastCoupling m k ≤ 1/2) (hg : 8*ρ m < Real.sqrt k) :
    Splitting (generator F (1/m)) (-1) (lastCoupling m k) (8*(ρ m)^2) := by
  have hu : ‖op (oracle F) (uniform (rows R))‖ ≤ lastCoupling m k := by
    rw [h.projection hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,(h.mark_norms hk hp).1,
      mul_one,lastCoupling,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le)]
  have hv : ‖op (oracle F) (uniform F)‖ = 1 := by
    have he := (h.mark_norms hk hp).1
    rw [uniform] at he ⊢
    rw [map_smul,included (show F ⊆ F from le_rfl),he]
  have ht := pair_size (contract F) hv (a := 0) (b := 0)
    (show ‖uniform (rows R)-uniform (rows R)‖ ≤ 0 by simp)
    (show ‖uniform F-uniform F‖ ≤ 0 by simp) hu (by simpa using hs)
  obtain ⟨hi,ho⟩ := h.last_bounds hm hp hk
  refine splitting (generator_hermitian _ _) ht hi ho (by linarith) ?_
  rw [lastCoupling,sq,← mul_assoc]
  exact mul_lt_mul_of_pos_right hg (rho_pos hm)

/-- Fixed k eventually satisfies both finite-size tests, even for
a varying number of active cliques. -/
theorem last_spectrum_eventually (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : Finset (Label m)) (F : Finset (Vertex m)),
    0 < R.card → Layout R F k →
      Splitting (generator F (1/m)) (-1) (lastCoupling m k) (8*(ρ m)^2) := by
  have hc := rho_limit.const_mul (Real.sqrt k)
  have hg := rho_limit.const_mul 8
  rw [mul_zero] at hc hg
  filter_upwards [eventually_gt_atTop 0,hc.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hg.eventually_lt_const (by positivity : 0 < Real.sqrt k)] with m hm hs hd
  exact fun R F hp h => h.last_spectrum hm hp hk hs.le hd

end Qatlib.Papers.WongMultimark16.Search.Physical
