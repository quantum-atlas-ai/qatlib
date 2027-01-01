/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HighSites
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BarrierGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite-size upper bound on success obtained directly from the equation of motion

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

variable [Nonempty V]

/-- Combine the initial transfer estimate with the later monotone energy. The
bound holds for any finite graph and any point at which the switch is positive. -/
theorem success_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hxy : x ≠ y)
    (ha : 1 ≤ a) (hT : 0 ≤ T) (ht : t ∈ Ioc (0:ℝ) 1) :
    success G (heights x y a) profile T x ≤
      2/(Fintype.card V:ℝ) + 4*G.maxDegree*T*t + (4*G.maxDegree/profile t)/a := by
  let W := heights x y a
  let f := mask x y
  let u := evolution G W profile T
  have hn (s : ℝ) : ‖u s‖ = 1 := unit G W profile_properties.1.continuous T s
  have hgain := initial_gain G W (mask_box hxy) ⟨ht.1.le,ht.2⟩ hT
  rw [initial_value,count] at hgain
  have h₀ : a*(1-mass G W f T t) ≤ mass G W W T t := low_mass hxy ha (hn t)
  have h₁ : mass G W W T 1 ≤ a*(1-success G W profile T x) := high_mass hxy ha (hn 1)
  have h₂ := late_loss G W T ht
  have he : 0 < a := by linarith
  have hh : success G W profile T x ≤ mass G W f T t + (4*G.maxDegree/profile t)/a := by
    rw [← sub_le_iff_le_add',le_div_iff₀ he]
    linarith only [h₀,h₁,h₂]
  exact hh.trans (add_le_add_left hgain _)

/-- The inverse-power time at which to split the run. -/
def slice (n : ℕ) := 1/(n:ℝ)^8

/-- A fixed high energy chosen before the runtime is specified. -/
def wall (n : ℕ) := 8*(n:ℝ)^2 / profile (slice n)

/-- The cutoff always belongs to the increasing interval. -/
theorem slice_mem {n : ℕ} (hn : 1 ≤ n) : slice n ∈ Ioc (0:ℝ) 1 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨by unfold slice; positivity,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h)
    |>.trans (by norm_num)⟩

/-- Even the smallest selected wall is much larger than the number of vertices. -/
theorem wall_large {n : ℕ} (hn : 1 ≤ n) : 8*(n:ℝ)^2 ≤ wall n := by
  have h := (monotone_profile (slice_mem hn).2).trans_eq profile_properties.2.2.2.1
  exact le_div_iff₀ (profile_pos (slice_mem hn)) |>.mpr
    (mul_le_of_le_one_right (by positivity) h)

/-- The explicit family forces success below 3/N + 4T/N⁷, independently of the graph. -/
theorem collapse (G : SimpleGraph V) [DecidableRel G.Adj] (hxy : x ≠ y) (hT : 0 ≤ T) :
    let n := Fintype.card V
    success G (heights x y (wall n)) profile T x ≤ 3/(n:ℝ)+4*T/(n:ℝ)^7 := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : (G.maxDegree:ℝ) ≤ n := by exact_mod_cast G.maxDegree_lt_card_verts.le
  have hp := profile_pos (slice_mem hn)
  have ha : 1 ≤ wall n := le_trans (by nlinarith) (wall_large hn)
  apply le_trans (success_bound G hxy ha hT (slice_mem hn))
  change 2/(n:ℝ)+4*G.maxDegree*T*slice n+(4*G.maxDegree/profile (slice n))/wall n ≤
    3/(n:ℝ)+4*T/(n:ℝ)^7
  have h₁ : 4*G.maxDegree*T*slice n ≤ 4*T/(n:ℝ)^7 := by
    rw [slice]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hT]
  have h₂ : (4*G.maxDegree/profile (slice n))/wall n ≤ 1/(n:ℝ) := by
    rw [wall]
    field_simp
    linarith
  refine (add_le_add (add_le_add le_rfl h₁) h₂).trans_eq ?_
  ring

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
