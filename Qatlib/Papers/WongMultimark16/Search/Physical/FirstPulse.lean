/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.RowDefect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-stage physical transfer and the two-pulse error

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

/-- The error budget includes the initial and intermediate state corrections. -/
def firstError (m p k : ℕ) (β : ℝ) :=
  (ρ m)^2*(1 + 2*Real.sqrt ((p:ℝ)*k)) +
  Real.pi*ρ p/firstCenter k * exchangeCost m p k β + ρ p*ρ m*rowCap p k

/-- Coherent arrival in the active cliques without knowing the precise
locations or the orientation of any marked endpoints. -/
theorem Layout.first_pulse (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) (he : (m:ℝ)*γ = β) :
    ‖walk (generator F γ) (firstTime m R.card k) (start m) -
      turn m γ (firstTime m R.card k) • uniform (rows R)‖ ≤ firstError m R.card k β := by
  obtain ⟨h₁,h₂⟩ := h.first_bounds hm hp hb he
  have ht := approximate_transfer (firstTime_nonneg _ _ _) (first_clock hm hp k) h₁ h₂
    (h.input_bound hm hb) (h.output_bound hm hp hb)
  rwa [← mul_assoc (2 * firstTime _ _ _),time_scale hm] at ht

/-- The two consecutive physical walks start at the normalized uniform state. -/
def twoPulses (F : Finset (Vertex m)) (p k : ℕ) (a b : ℝ) :=
  walk (generator F b) (lastTime m k)
    (walk (generator F a) (firstTime m p k) (start m))

/-- Success bound for the complete measurement, without postselection
or an intermediate measurement. -/
theorem Layout.two_pulses (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ha : Near k (m*a)) (b : ℝ) :
    |chance F (twoPulses F R.card k a b) - 1| ≤
      2*(firstError m R.card k (m*a) + lastError m k b) := by
  have hc := concatenate (turn_norm _ _ _) (h.first_pulse hm hp ha rfl)
    (h.final_pulse hm hk hp b)
  refine measured ?_ ?_ (h.mark_norms hk hp).1 (certain (by rw [h.count]; positivity)) hc
  · rw [norm_mul,turn_norm,turn_norm,one_mul]
  · rw [twoPulses,walk_norm (generator_hermitian F b),walk_norm (generator_hermitian F a),start_norm hm]

end Qatlib.Papers.WongMultimark16.Search.Physical
