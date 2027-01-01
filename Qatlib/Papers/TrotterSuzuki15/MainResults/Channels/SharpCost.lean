/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.TailConstruction
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.TailNecessary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The optimal precision exponent for the single fixed instance
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Convert the integer-power form of the accuracy estimate
into an explicit real exponent. -/
theorem exponent_identity (hx : 0 ≤ x) (he : 0 < ε) :
    (x^11*ε^8) ^ (((11:ℕ):ℝ)⁻¹) = x * ε^(8/11:ℝ) := by
  have hh : (ε^(8/11:ℝ))^11 = ε^8 := by
    rw [← Real.rpow_mul_natCast he.le]
    norm_num
  rw [← hh,← mul_pow,Real.pow_rpow_inv_natCast (by positivity) (by decide)]

/-- The proposed recursive list meets this precision with
a count bounded by a constant times ε to the power −8/11. -/
theorem sharp_upper (he : 0 < ε) (hu : ε ≤ 1) :
    ((synthesis ε).length:ℝ) ≤
      upperCoefficient ^ (((11:ℕ):ℝ)⁻¹) / ε^(8/11:ℝ) := by
  rw [le_div_iff₀ (by positivity),← exponent_identity (by positivity) he]
  exact Real.rpow_le_rpow (by positivity) (synthesis_bound he hu) (by positivity)

/-- Every accurate physical list needs a constant times
ε to the power −8/11 pulses for this same fixed state. -/
theorem sharp_lower (he : 0 < ε) (hu : ε ≤ fine) (xs : List (Gate Space))
    (hw : ∀ G ∈ xs, Legal G) {c : ℂ} (hc : ‖c‖ = 1)
    (hx : ‖c • evolution clock mixture - product xs mixture‖ ≤ ε) :
    lowerCoefficient ^ (((11:ℕ):ℝ)⁻¹) / ε^(8/11:ℝ) ≤ (xs.length:ℝ) := by
  rw [div_le_iff₀ (by positivity),← exponent_identity (by positivity) he]
  exact Real.rpow_le_rpow lowerCoefficient_pos.le (necessary_bound he hu xs hw hc hx)
    (by positivity)

/-- Both sides of the optimal cost on one fixed instance. The
upper schedule uses the original physical summands without any
projection. The lower bound holds also with free output phase,
arbitrary signed durations, and arbitrary ordering. -/
theorem sharp_cost :
    Fixed ∧ ‖mixture‖ = 1 ∧
    ∃ a b η : ℝ, 0 < a ∧ 0 < b ∧ 0 < η ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ η →
      (∀ G ∈ synthesis ε, Legal G) ∧
      ‖evolution clock mixture - product (synthesis ε) mixture‖ ≤ ε ∧
      ((synthesis ε).length:ℝ) ≤ b / ε^(8/11:ℝ) ∧
      ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) →
        ∀ c : ℂ, ‖c‖ = 1 →
        ‖c • evolution clock mixture - product xs mixture‖ ≤ ε →
        a / ε^(8/11:ℝ) ≤ (xs.length:ℝ) := by
  have hp := lowerCoefficient_pos
  have hq : 0 < upperCoefficient := by unfold upperCoefficient; positivity
  refine ⟨fixed,mixture_norm,lowerCoefficient ^ (((11:ℕ):ℝ)⁻¹),
    upperCoefficient ^ (((11:ℕ):ℝ)⁻¹),fine,by positivity,by positivity,fine_pos,?_⟩
  intro ε he hu
  have hi := hu.trans (min_le_left _ _)
  obtain ⟨ha,_,hb⟩ := synthesis_correct he hi
  exact ⟨ha,hb,sharp_upper he hi,fun xs hw _ => sharp_lower he hu xs hw⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
