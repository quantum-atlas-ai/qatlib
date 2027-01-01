/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HighFamily
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform dynamical counterexample to an unrestricted size-only runtime

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

open scoped Topology

/-- The family grows through all integer sizes N ≥ 3. -/
theorem sizes : Tendsto size atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)

/-- A size-only time budget, allowing any fixed real logarithmic exponent. -/
def budget (C r : ℝ) (k : ℕ) := C*(size k)^4*(Real.log (size k))^r

/-- The upper envelope vanishes for every fixed constant and logarithmic power. -/
theorem envelope (C r : ℝ) :
    Tendsto (fun k => 3/size k+4*budget C r k/(size k)^7) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => Real.log (size k)^r/(size k)^3) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ) < (↑(3:ℕ):ℝ)))
      |>.tendsto_div_nhds_zero
    simpa only [Function.comp_def,Real.rpow_natCast] using h.comp sizes
  have he := (sizes.const_div_atTop 3).add (ht.const_mul (4*C))
  rw [mul_zero,add_zero] at he
  apply he.congr
  intro k
  have hk : 0 < size k := by unfold size; positivity
  unfold budget
  field_simp

/-- Even a duration chosen separately for each instance, anywhere up to the
polylogarithmically enlarged N⁴ budget, eventually misses every fixed success target. -/
theorem uniform_failure (C r : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ T ∈ Ioc (0:ℝ) (budget C r k), result k T < ε := by
  filter_upwards [(envelope C r).eventually (gt_mem_nhds he)] with k hk T hT
  have hm := (finite_time k hT.1).2.2.2.2
  have hn : 0 < size k := by unfold size; positivity
  exact lt_of_le_of_lt (hm.trans (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT.2 (by norm_num : (0:ℝ) ≤ 4))
      (by positivity)) _)) hk

/-- In particular the actual measurement probability tends to zero on every such run. -/
theorem failure (C r : ℝ) (τ : ℕ → ℝ)
    (h : ∀ᶠ k in atTop, τ k ∈ Ioc (0:ℝ) (budget C r k)) :
    Tendsto (fun k => result k (τ k)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (sq_nonneg _)
  · intro b hb
    filter_upwards [uniform_failure C r hb,h] with k hk ht
    exact hk _ ht

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
