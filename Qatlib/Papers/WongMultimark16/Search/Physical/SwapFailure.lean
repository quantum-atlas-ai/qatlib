/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TrappedState
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure after swapping the two prescriptions in Figure 5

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

/-- Final marked amplitude if a still uniform state is processed on
the other configuration's short clock. -/
def shortLoss (m p k l : ℕ) :=
  (Real.pi/2 * ρ l * ρ m + (ρ m)^2)*(1+Real.sqrt ((p:ℝ)*k))

/-- The second stage cannot repair the missed resonance by a different
short stopping time or a different rate. -/
theorem Layout.missed (h : Layout R F k) (hm : 0 < m) (l : ℕ) (b : ℝ) :
    ‖afterWalk F (generator F b) (lastTime m l) (start m)‖ ≤ shortLoss m R.card k l := by
  have he := start_shift F b
  rw [shifted_eq] at he
  have hi := h.start_projection hm
  have ht : 0 ≤ lastTime m l := by unfold lastTime ρ; positivity
  have hd := after_eigen F (generator_hermitian F b) ht
    ((congrArg norm he).le.trans ((norm_neg _).le.trans hi))
  refine hd.trans ((add_le_add le_rfl hi).trans_eq ?_)
  unfold shortLoss lastTime
  linear_combination Real.pi/2*ρ l*ρ m*(1+Real.sqrt ((R.card:ℝ)*k)) * sqrt_rho hm

/-- Upper bound for a fixed wrong rate β/M. -/
def swapBound (m p k p' k' : ℕ) (β : ℝ) :=
  2*trapInput m p k β + ρ m*(Real.pi*ρ p'/firstCenter k'/2 * |β| * trapCap p k β) +
  shortLoss m p k k'

/-- The complete two-pulse measurement, allowing the stopping times
of an entirely different layout. -/
theorem Layout.swapped (h : Layout R F k) (hm : 0 < m) (hb : Near k β)
    (hne : β ≠ firstCenter k) (p' k' : ℕ) (b : ℝ) :
    chance F (twoPulses F p' k' (β/m) b) ≤ swapBound m R.card k p' k' β := by
  have he : (m:ℝ)*(β/m) = β := mul_div_cancel₀ _ (by positivity)
  have ht := h.trap_walk hm hb hne he p' k'
  have ho := observed_bound (after_contract F (generator_hermitian F b)
    (lastTime m k')) ht
  have hu : ‖twoPulses F p' k' (β/m) b‖ = 1 := by
    rw [twoPulses,walk_norm (generator_hermitian _ _),walk_norm (generator_hermitian _ _),
      start_norm hm]
  refine (chance_norm F hu).trans ?_
  have hx := ho.trans (add_le_add le_rfl (h.missed hm k' b))
  rw [afterWalk,ContinuousLinearMap.comp_apply] at hx
  exact hx

/-- The failure estimate tends to zero for every choice of the two clocks. -/
theorem swap_limit (p k p' k' : ℕ) (β : ℝ) :
    Tendsto (fun m => swapBound m p k p' k' β) atTop (𝓝 0) := by
  have ha := (rho_limit.pow 2).mul_const (1 + 2*Real.sqrt ((p:ℝ)*k))
  have hb := ((((rho_limit.pow 2).mul_const (rowCap p k)).add
    (rho_limit.mul_const (Real.sqrt p))).const_mul |response k β|)
  have hc := rho_limit.mul_const (Real.pi*ρ p'/firstCenter k'/2 * |β| * trapCap p k β)
  have hd := ((rho_limit.const_mul (Real.pi/2 * ρ k')).add (rho_limit.pow 2)).mul_const
    (1+Real.sqrt ((p:ℝ)*k))
  simpa only [swapBound,trapInput,shortLoss,show (0:ℝ)^2 = 0 by norm_num,
    zero_mul,mul_zero,zero_add] using (((ha.add hb).const_mul 2).add hc).add hd

variable {f : (m : ℕ) → Finset (Vertex m)}

/-- A different dimensionless first rate within the bounded region gives
vanishing success, uniformly in the final rate. -/
theorem Arranged.wrong (h : Arranged p k f) (hb : Near k β) (hne : β ≠ firstCenter k)
    (p' k' : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p' k' (β/m) (u m))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun m => by rw [chance_eq]; positivity)
    ?_ (swap_limit p k p' k' β)
  filter_upwards [h,eventually_gt_atTop 0] with m he hm
  obtain ⟨R,rfl,hr⟩ := he
  exact hr.swapped hm hb hne _ _ _

/-- Figure 5a, including use of the other configuration's times. -/
theorem figureFiveA (hf : Arranged 1 2 f) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) 2 1 (2/m) (1/m))) atTop (𝓝 0) :=
  hf.wrong (β := 2) (by norm_num [Near]) (by norm_num [firstCenter]) 2 1 (fun m => 1/m)

/-- Figure 5b, also valid in the three other different-clique layouts. -/
theorem figureFiveB (hf : Arranged 2 1 f) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) 1 2 (3/m) (1/m))) atTop (𝓝 0) :=
  hf.wrong (β := 3) (by norm_num [Near]) (by norm_num [firstCenter]) 1 2 (fun m => 1/m)

end Qatlib.Papers.WongMultimark16.Search.Physical
