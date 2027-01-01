/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FreeInput
public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstDetuning
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first resonance bounds success even after a second pulse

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

/-- Loss in the detuned upper bound for search at the prescribed times. -/
def firstLoss (m p k : ℕ) (β : ℝ) :=
  3*((ρ m)^2*(1+2*Real.sqrt ((p:ℝ)*k))) + ρ p*ρ m*rowCap p k + 2*startLoss m p k +
  (3/2)*(Real.pi*ρ p/firstCenter k)*firstRemainder m p k β

/-- Any missed transfer persists in the total probability of observing
*any* accepted vertex after the two pulses. -/
theorem Layout.first_ceiling (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k (m*a)) (b : ℝ) :
    chance F (twoPulses F R.card k a b) ≤
      share (firstRatio m R.card k (m*a)) + firstLoss m R.card k (m*a) := by
  have hh := generator_hermitian F a
  have ht := firstTime_nonneg m R.card k
  have hu := (row_norms hm hp).1
  have hv := (h.detuned_first hm hp hb rfl).endpoints hh ht
    (after_contract F (generator_hermitian F b) (lastTime m k)) hu
    (h.input_bound hm hb) (h.output_bound hm hp hb) (h.after_start hm b)
  have hn : ‖twoPulses F R.card k a b‖ = 1 := by
    rw [twoPulses,walk_norm (generator_hermitian _ _),walk_norm hh,start_norm hm]
  refine (chance_norm F hn).trans ?_
  rw [afterWalk,ContinuousLinearMap.comp_apply] at hv
  refine hv.trans_eq ?_
  rw [firstLoss,← time_scale hm]
  ring

/-- Final measurement can also be bounded in terms of the final-stage
relative detuning if the first pulse has made its transfer. -/
theorem Layout.final_ceiling (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (hb : Near k (m*a)) (b : ℝ) :
    chance F (twoPulses F R.card k a b) ≤
      share (lastRatio m k b) + (lastLoss m k b + 2*firstError m R.card k (m*a)) := by
  have hi := h.first_pulse hm hp hb rfl
  have ht : 0 ≤ lastTime m k := by unfold lastTime ρ; positivity
  have hs := h.last_ceiling hm hp hk b ht
  let z := turn m a (firstTime m R.card k)
  have hz : ‖z‖ = 1 := turn_norm _ _ _
  have hx : ‖twoPulses F R.card k a b‖ = 1 := by
    rw [twoPulses,walk_norm (generator_hermitian _ _),walk_norm (generator_hermitian _ _),
      start_norm hm]
  have hy : ‖z • walk (generator F b) (lastTime m k) (uniform (rows R))‖ = 1 := by
    rw [norm_smul,hz,one_mul,walk_norm (generator_hermitian _ _),(row_norms hm hp).1]
  have he := chance_error F hx hy (ε := firstError m R.card k (m*a)) (by
    rw [twoPulses,← map_smul,input_error]
    exact hi)
  rw [chance_phase F _ hz] at he
  rw [lastLoss]
  linarith only [hs,(le_abs_self _).trans he]

end Qatlib.Papers.WongMultimark16.Search.Physical
