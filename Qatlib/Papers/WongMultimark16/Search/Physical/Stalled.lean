/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SwapFailure
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform bound on the entire wrong two-stage evolution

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

/-- Distance from the original ray at arbitrary partial stopping times.
With the second time zero this includes the entire first pulse. -/
def departure (F : Finset (Vertex m)) (a b t s : ℝ) :=
  ‖walk (generator F b) s (walk (generator F a) t (start m)) -
    (phase (-(m*a)) t * phase (-(m*b)) s) • start m‖

variable {p' k' : ℕ} {s : ℝ}

/-- The same error as in the final failure bound controls the distance
from the initial state at every point of both pulses. -/
theorem Layout.stalled (h : Layout R F k) (hm : 0 < m) (hb : Near k β)
    (hne : β ≠ firstCenter k) (he : (m:ℝ)*γ = β) (b : ℝ)
    (ht : t ∈ Icc 0 (firstTime m p' k')) (hs : s ∈ Icc 0 (lastTime m k')) :
    departure F γ b t s + ‖op (oracle F) (start m)‖ ≤ swapBound m R.card k p' k' β := by
  have hi := h.trap_input hm hb
  have hd := h.trap_phase hm hb hne he ht.1
  have hu := propagate (generator_hermitian F γ) _ hi hd
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub _
    (phase (-(m*γ)) t • trapped R F k β) (phase (-(m*γ)) t • start m)).trans
    (add_le_add hu (by rw [← smul_sub,phase_action,norm_sub_rev]))
  have hz := start_shift F b
  rw [shifted_eq] at hz
  have hr := h.start_projection hm
  have hh := approximate (generator_hermitian F b) hs.1
    ((congrArg norm hz).le.trans ((norm_neg _).le.trans hr))
  have hj := concatenate (phase_norm _ _) h₁ hh
  refine (add_le_add hj hr).trans ?_
  have hpos : 0 ≤ (ρ m)^4*|β| * trapCap R.card k β := by
    have hq := h.trap_bound hm hb
    have hu₀ := (norm_nonneg _).trans hq
    positivity
  have h₃ := mul_le_mul_of_nonneg_right ht.2 hpos
  have h₄ := mul_le_mul_of_nonneg_right hs.2 ((norm_nonneg _).trans hr)
  have h₅ : firstTime m p' k'*((ρ m)^4*|β| * trapCap R.card k β) =
      ρ m*(Real.pi*ρ p'/firstCenter k'/2*|β| * trapCap R.card k β) := by
    rw [← time_scale hm]
    ring
  rw [h₅] at h₃
  have h₆ : lastTime m k' * ((ρ m)^2*(1+Real.sqrt ((R.card:ℝ)*k))) +
      (ρ m)^2*(1+Real.sqrt ((R.card:ℝ)*k)) = shortLoss m R.card k k' := by
    unfold lastTime shortLoss
    linear_combination Real.pi/2*ρ k'*ρ m*(1+Real.sqrt ((R.card:ℝ)*k)) * sqrt_rho hm
  unfold swapBound
  linarith

/-- Both durations may vary freely up to the wrong deadlines. Unlike
the probability alone this identifies the full state up to phase. -/
theorem Arranged.stalled {f : (m : ℕ) → Finset (Vertex m)} {g t s : ℕ → ℝ}
    (h : Arranged p k f) (hb : Near k β) (hne : β ≠ firstCenter k)
    (ht : ∀ᶠ m in atTop, t m ∈ Icc 0 (firstTime m p' k'))
    (hs : ∀ᶠ m in atTop, s m ∈ Icc 0 (lastTime m k')) :
    Tendsto (fun m => departure (f m) (β/m) (g m) (t m) (s m)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (swap_limit p k p' k' β)
  filter_upwards [h,ht,hs,eventually_gt_atTop 0] with m hh ht hs hm
  obtain ⟨R,rfl,hr⟩ := hh
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    (hr.stalled hm hb hne (mul_div_cancel₀ _ (by positivity)) _ ht hs)

end Qatlib.Papers.WongMultimark16.Search.Physical
