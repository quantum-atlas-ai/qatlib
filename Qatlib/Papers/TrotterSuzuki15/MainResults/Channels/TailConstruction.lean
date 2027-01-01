/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.UpperTail
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.IntegerPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit circuit at the corrected precision scale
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

/-- Number of low channels to resolve at a requested tolerance.
The least integer is taken after the real tolerance is fixed. -/
def cutoff (ε : ℝ) := nextInteger 11 (4/ε^2) (by decide)

/-- The second-order schedule for the fixed initial state.
Every instruction acts on the full Hilbert space. The cutoff
chooses only a pulse count and never projects the state. -/
def synthesis (ε : ℝ) := resolved 0 (cutoff ε)

/-- The eleventh power of the channel cutoff multiplied by
the squared tolerance is bounded above and below. -/
theorem cutoff_bounds (he : 0 < ε) (hu : ε ≤ 1) :
    0 < cutoff ε ∧ 4 < ε^2*(cutoff ε:ℝ)^11 ∧ ε^2*(cutoff ε:ℝ)^11 ≤ 8192 := by
  have h₀ : 1 ≤ 4/ε^2 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [pow_le_one₀ he.le hu (n := 2)])
  obtain ⟨hm,hx,hy⟩ := chosen_bound (by decide : 0 < 11) h₀
  refine ⟨hm,?_,?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hx
  exact (mul_le_mul_of_nonneg_left hy (sq_nonneg ε)).trans_eq (by field_simp;norm_num)

/-- A list of exactly the claimed uncompressed length for the
corrected construction, with vector error at most ε. -/
theorem synthesis_correct (he : 0 < ε) (hu : ε ≤ 1) :
    (∀ G ∈ synthesis ε, Legal G) ∧
    (synthesis ε).length = 32*cutoff ε^4 ∧
    ‖evolution clock mixture - product (synthesis ε) mixture‖ ≤ ε := by
  obtain ⟨hm,hx,_⟩ := cutoff_bounds he hu
  refine ⟨resolved_legal _ _,?_,?_⟩
  · rw [synthesis,resolved_length _ hm,pow_zero,mul_one]
  have ht := (upper_tail 0 hm).trans
    ((div_le_iff₀ (by positivity : 0 < (cutoff ε:ℝ)^11)).mpr hx.le)
  rw [residual,one_smul] at ht
  exact le_of_sq_le_sq ht he.le

/-- Constant for the upper count in eleventh-power form. -/
def upperCoefficient : ℝ := 32^11*8192^4

/-- The implemented count times the eighth power of precision
after raising the count to the eleventh power is bounded. -/
theorem synthesis_bound (he : 0 < ε) (hu : ε ≤ 1) :
    ((synthesis ε).length:ℝ)^11 * ε^8 ≤ upperCoefficient := by
  have hh := (cutoff_bounds he hu).2.2
  rw [(synthesis_correct he hu).2.1,upperCoefficient]
  push_cast
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh 4) (by positivity : 0 ≤ (32:ℝ)^11))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
