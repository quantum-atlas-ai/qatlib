/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.WrongRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of the input at a mismatched rate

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

/-- Error between the physical input and its corrected mode. -/
def trapInput (m p k : ℕ) (β : ℝ) :=
  (ρ m)^2*(1 + 2*Real.sqrt ((p:ℝ)*k)) +
  |response k β| * ((ρ m)^2*rowCap p k + ρ m*Real.sqrt p)

/-- The row contribution is small compared with the uniform input. -/
theorem Layout.small_row (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    (ρ m)^2 * ‖outgoing R F β‖ ≤ (ρ m)^2*rowCap R.card k + ρ m*Real.sqrt R.card := by
  have he := (norm_le_norm_sub_add _ (indicator (rows R))).trans
    (add_le_add (h.row_change hm hb) le_rfl)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [mul_add,sq,mul_assoc (ρ m) _ ‖_‖,scaled_rows hm]

/-- Quantitative closeness of the off-resonant mode to the initial state. -/
theorem Layout.trap_input (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖start m - trapped R F k β‖ ≤ trapInput m R.card k β := by
  rw [trapInput]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (initialMode F β) _).trans
    (add_le_add (h.input_bound hm hb) ?_)
  rw [norm_sub_rev,trapped,initialMode,smul_add,add_sub_cancel_left,rho2_norm,real_norm,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.small_row hm hb) (abs_nonneg _)

/-- The corrected state changes only by a phase, up to a controlled error. -/
theorem Layout.trap_phase (h : Layout R F k) (hm : 0 < m) (hb : Near k β)
    (hne : β ≠ firstCenter k) (he : (m:ℝ)*γ = β) (ht : 0 ≤ t) :
    ‖walk (generator F γ) t (trapped R F k β) -
      phase (-(m*γ)) t • trapped R F k β‖ ≤ t*((ρ m)^4*|β| * trapCap R.card k β) := by
  apply approximate (generator_hermitian F γ) ht
  rw [← shifted_eq,h.trap_eq hm hb.one_lt hne he,norm_smul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (rho_pos hm)]
  exact mul_le_mul_of_nonneg_left (h.trap_bound hm hb) (by positivity)

variable {p' k' : ℕ}

/-- Propagation through the long first pulse with the wrong configuration's clock. -/
theorem Layout.trap_walk (h : Layout R F k) (hm : 0 < m) (hb : Near k β)
    (hne : β ≠ firstCenter k) (he : (m:ℝ)*γ = β) (p' k' : ℕ) :
    ‖walk (generator F γ) (firstTime m p' k') (start m) -
      phase (-(m*γ)) (firstTime m p' k') • start m‖ ≤
      2*trapInput m R.card k β +
      ρ m*(Real.pi*ρ p'/firstCenter k'/2 * |β| * trapCap R.card k β) := by
  have hi := h.trap_input hm hb
  have hd := h.trap_phase hm hb hne he (firstTime_nonneg m p' k')
  have hu := propagate (generator_hermitian F γ) _ hi hd
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (phase (-(m*γ)) (firstTime m p' k') • trapped R F k β) _).trans ?_
  rw [← smul_sub,phase_action,norm_sub_rev (trapped _ _ _ _)]
  refine (add_le_add hu hi).trans_eq ?_
  rw [← time_scale hm]
  ring

end Qatlib.Papers.WongMultimark16.Search.Physical
