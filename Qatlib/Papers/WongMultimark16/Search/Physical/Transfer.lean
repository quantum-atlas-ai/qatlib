/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Generator
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexControl
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From Hamiltonian residuals to the full measured output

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

/-- Move between two approximate resonant states at the stopping time. -/
theorem transfer (ht : 0 ≤ t) (hd : δ*t = Real.pi/2)
    (hx : ‖shifted F γ x + (δ:ℂ) • y‖ ≤ ε)
    (hy : ‖shifted F γ y + (δ:ℂ) • x‖ ≤ ε) :
    ‖walk (generator F γ) t x - turn m γ t • y‖ ≤ 2*t*ε := by
  have he : energy m γ = -(m*γ) := by unfold energy; ring
  rw [turn,he]
  exact exchange (generator_hermitian F γ) ht hd hx hy

/-- A unitary evolution preserves the input error. -/
theorem input_error (F : Finset (Vertex m)) (γ t : ℝ) (x y : Vec m) :
    ‖walk (generator F γ) t x - walk (generator F γ) t y‖ = ‖x-y‖ := by
  rw [← map_sub,walk_norm (generator_hermitian _ _)]

/-- Include the errors at both endpoints for a resonant transfer. -/
theorem approximate_transfer {u v : Vec m} (ht : 0 ≤ t) (hd : δ*t = Real.pi/2)
    (hu : ‖shifted F γ u + (δ:ℂ) • v‖ ≤ ε)
    (hv : ‖shifted F γ v + (δ:ℂ) • u‖ ≤ ε)
    (hx : ‖x-u‖ ≤ a) (hy : ‖v-y‖ ≤ b) :
    ‖walk (generator F γ) t x - turn m γ t • y‖ ≤ a + 2*t*ε + b := by
  apply endpoint γ t _ hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (walk (generator F γ) t u) _).trans
    (add_le_add ?_ (transfer ht hd hu hv))
  rwa [input_error]

/-- An approximation up to phase of any certain state gives success. -/
theorem measured {z : ℂ} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hc : chance F y = 1) (he : ‖x - z • y‖ ≤ ε) : |chance F x - 1| ≤ 2*ε := by
  have hr : ‖z • y‖ = 1 := by rw [norm_smul,hz,hy,one_mul]
  have h := chance_error F hx hr he
  rwa [chance_phase F y hz,hc] at h

/-- For consecutive pulses errors add, including their complex phases. -/
theorem concatenate {u v : Vec m} {z w : ℂ} (hz : ‖z‖ = 1)
    (h₁ : ‖x-z • u‖ ≤ a) (h₂ : ‖walk (generator F γ) t u - w • v‖ ≤ b) :
    ‖walk (generator F γ) t x - (z*w) • v‖ ≤ a+b := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (walk (generator F γ) t (z • u)) _).trans
    (add_le_add ?_ ?_)
  · rwa [input_error]
  · rwa [map_smul,mul_smul,← smul_sub,norm_smul,hz,one_mul]

end Qatlib.Papers.WongMultimark16.Search.Physical
