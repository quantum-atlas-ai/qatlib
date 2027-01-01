/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vanishing success for common arbitrary inputs and mark-specific clocks

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- On the sparse family the rate window can grow as m⁶ in the
dimensionless variable dγ. -/
theorem Controls.input_cost (h : Controls G v a t) (hx : |x| ≤ (m:ℝ)^6) :
    inputError x (radius (order m) (density m)) (ρ (order m)) ≤ 11*small m := by
  have hp := small_pos h.1
  have he := h.lower_power (by decide : 7 ≤ 64)
  have hu : (m:ℝ)^6*small m^7 = small m := by
    have := h.1
    rw [small_pow,small]
    field_simp
  have hr := h.aligned.levels.1
  have hf : 2*radius (order m) (density m)+small m^64 ≤ 5*small m^7 := by linarith [h.2.2.1]
  rw [inputError,rho_order]
  have hs := mul_le_mul hx hf (by positivity) (by positivity)
  have hh : small m^64 ≤ small m := by simpa using h.lower_power (by decide : 1 ≤ 64)
  linarith

/-- For each common vector and jumping rate, with unrestricted
individual stopping times, the mean probability is bounded by that for
the uniform vector and a vanishing error. -/
theorem Controls.blind_mean (h : Controls G v a t) (hy : ‖y‖ = 1)
    {γ : ℝ} (hx : |degree m*γ| ≤ (m:ℝ)^6) (r : Site m → ℝ) :
    (∑ i, fromInput G i γ (r i) y) / (order m:ℝ) ≤
      3*((∑ i, hit G i γ (r i))/(order m:ℝ) + 1/(order m:ℝ) + (11*small m)^2) := by
  have : Nonempty (Site m) := ⟨⟨0,order_pos h.1⟩⟩
  have hh := h.aligned.1
  rw [bulk_eq G h.1] at hh
  have hu := average_comparison hh hy (degree m*γ) r
  rw [mul_div_cancel_left₀ _ (degree_pos h.1).ne',
    show Fintype.card (Site m) = order m from Fintype.card_fin _] at hu
  have hd := h.aligned.levels.1
  have hp := rho_pos (order_pos h.1)
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  exact pow_le_pow_left₀ (by unfold inputError; positivity) (h.input_cost hx) _

/-- No choice of a common initial state, even made with full knowledge
of the graph, attains positive limiting mean success in this window.
The switching time may be chosen separately after learning each mark. -/
theorem arbitrary_start (he : 0 < ε) :
    Likely (fun m G => ∀ y : EuclideanSpace ℂ (Site m), ‖y‖ = 1 →
      ∀ γ : ℝ, |degree m*γ| ≤ (m:ℝ)^6 → ∀ r : Site m → ℝ,
        (∑ i, fromInput G i γ (r i) y)/(order m:ℝ) < ε) := by
  have hl : Tendsto (fun m => 1/(order m:ℝ)+(11*small m)^2) atTop (𝓝 0) := by
    have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_limit).const_div_atTop 1
    simpa using hh.add ((small_limit.const_mul 11).pow 2)
  have hp : 0 < ε/6 := by positivity
  apply (controls.both (common_failure hp)).mono
  filter_upwards [hl.eventually_le_const hp] with m hm
  rintro G ⟨⟨v,a,t,hv⟩,hg⟩ y hy γ hx r
  exact (hv.blind_mean hy hx r).trans_lt (by linarith [hg γ r])

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
