/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DistributedMiss
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Asymptotic failure under both Figure 6 rate exchanges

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

/-- For these sparse inputs, remaining in the initial ray implies
vanishing physical success probability. -/
theorem stay_limit {f : (m : ℕ) → Finset (Vertex m)} {g : ℕ → ℝ}
    (h : ∀ᶠ m in atTop, stay (f m) (g m) ≤ (4+3*Real.pi)*ρ m ∧
      ‖op (oracle (f m)) (start m)‖ ≤ 3*ρ m) :
    Tendsto (fun m => stay (f m) (g m)) atTop (𝓝 0) ∧
    Tendsto (fun m => chance (f m) (walk (generator (f m) (g m))
      (Real.pi/2*Real.sqrt m) (start m))) atTop (𝓝 0) := by
  have he := rho_limit.const_mul (4+3*Real.pi)
  rw [mul_zero] at he
  have hi := squeeze_zero' (f := fun m => stay (f m) (g m))
    (Eventually.of_forall (fun _ => norm_nonneg _)) (h.mono (fun _ he => he.1)) he
  have hb := (hi.const_mul 2).add (rho_limit.const_mul 3)
  rw [mul_zero,mul_zero,zero_add] at hb
  refine ⟨hi,squeeze_zero' (Eventually.of_forall (fun m => by rw [chance_eq]; positivity))
    ?_ hb⟩
  filter_upwards [h,eventually_gt_atTop 0] with m hm hp
  exact (stay_probability hp _ _).trans (add_le_add le_rfl hm.2)

/-- Figure 6a with the rate of Figure 6b. -/
theorem sixA_wrong :
    Tendsto (fun m => stay (figureSixA m) (1+3/m)) atTop (𝓝 0) ∧
    Tendsto (fun m => chance (figureSixA m) (walk (generator (figureSixA m) (1+3/m))
      (Real.pi/2*Real.sqrt m) (start m))) atTop (𝓝 0) := by
  apply stay_limit
  filter_upwards [eventually_ge_atTop (3:ℕ)] with m hm
  obtain ⟨h₀,hc,_⟩ := forward_size hm
  have h := offset_layout h₀ hc
  have hp : 0 < m := by omega
  have hb : 2 ≤ (m:ℝ)*(1+3/m) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨distributed_wrong h hp hb,?_⟩
  have ha := h.projection (by decide)
  rw [all_rows,last_unit] at ha
  have hn := (h.mark_norms (by decide) (by simp [Label])).1
  unfold figureSixA
  rw [ha,rho_norm hp,hn]
  linarith [rho_pos hp]

/-- Figure 6b with the rate of Figure 6a. -/
theorem sixB_wrong :
    Tendsto (fun m => stay (figureSixB m) (1/m)) atTop (𝓝 0) ∧
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) (1/m))
      (Real.pi/2*Real.sqrt m) (start m))) atTop (𝓝 0) := by
  apply stay_limit
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [figureSixB,dite_eq_left hm]
  refine ⟨packed_wrong hm (extra_out hm),(full_input hm (extra_out hm)).trans ?_⟩
  nlinarith [rho_le hm,rho_pos hm]

end Qatlib.Papers.WongMultimark16.Search.Physical
