/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LevelPair
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedThreshold
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical energy shift and splitting for the packed resonance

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

/-- The residual at the Table 2 packed rate is at most 16/M. -/
theorem packed_residual (hm : 0 < m) : fullResidual m (1+3/m) ≤ 16*(ρ m)^2 := by
  have he : (3:ℝ)/m = 3*(ρ m)^2 := by rw [rho_sq];ring
  have hp : (ρ m)^2 ≤ 1 := by nlinarith [rho_le hm,rho_pos hm]
  rw [fullResidual,he,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 3*(ρ m)^2),
    abs_of_nonneg (by positivity : 0 ≤ 1+3*(ρ m)^2)]
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (ρ m))]

/-- Genuine energies at −M−3 ± 1/√M, including the common shift
needed when the absolute energies are quoted. -/
theorem packed_spectrum (hm : 0 < m) (hv : v.1 ≠ i) (hr : 64*ρ m < 1) :
    Splitting (generator (packed i v) (1+3/m)) (-(m:ℝ)-3) (ρ m) (64*(ρ m)^2) := by
  have hh : ‖op (oracle (packed i v)) (club i)‖ = 1 := by
    rw [packed_club,club_norm hm]
  have hs := pair_size (contract _) hh (flat_error hm) (full_target hm i).le
    (full_input hm hv) (by nlinarith [rho_le hm,rho_pos hm])
  have ht := full_first_bound hm hv (1+3/m)
  have hu := full_return_bound hm i v (1+3/m)
  have he : -((m:ℝ)*(1+3/m)) = -(m:ℝ)-3 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    ring
  rw [shifted_eq,he] at ht hu
  refine splitting (generator_hermitian _ _) hs ht hu (by linarith [packed_residual hm]) ?_
  rw [sq,← mul_assoc]
  exact mul_lt_of_lt_one_left (rho_pos hm) hr

/-- The two levels of the explicit packed family have the quoted
leading splitting, and their center retains the extensive term. -/
theorem sixB_spectrum :
    ∀ᶠ m : ℕ in atTop, Splitting (generator (figureSixB m) (1+3/m))
      (-(m:ℝ)-3) (ρ m) (64*(ρ m)^2) := by
  have he := rho_limit.const_mul 64
  rw [mul_zero] at he
  filter_upwards [eventually_gt_atTop 0,he.eventually_lt_const zero_lt_one] with m hm hr
  rw [figureSixB,dite_eq_left hm]
  exact packed_spectrum hm (extra_out hm) hr

end Qatlib.Papers.WongMultimark16.Search.Physical
