/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Shapes
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Law
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary condition for the jumping rate from the exact walk

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {w : V} {γ t : ℝ}

/-- The evolved prepared vector in the Laplacian convention. -/
def run (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ t : ℝ) :=
  walk (generator G w γ) t (initial V)

/-- The evolved marked vector at the same rate and time. -/
def probe (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ t : ℝ) :=
  walk (generator G w γ) t (ket w)

/-- The mismatch on the search scale. -/
def mismatch (n k m : ℕ) (γ : ℝ) :=
  Real.sqrt n * |deviation n k m γ|

/-- Conservation of the generator applied to the prepared vector. -/
theorem response (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    op (generator G w γ) (run G w γ t) = -((ρ n:ℂ) • probe G w γ t) := by
  rw [run,commute_walk,initial_action h,map_neg,map_smul,probe]

/-- Exact identity for the rate mismatch. The two terms on the right
become small when the hit probability tends to one. -/
theorem balance (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ t : ℝ) :
    (deviation n k m γ:ℂ) * (run G w γ t w -
        (ρ n:ℂ)*⟪initial V,run G w γ t⟫_ℂ) =
      (ρ n:ℂ)*(⟪initial V,run G w γ t⟫_ℂ -
        ⟪partner G w n k m,probe G w γ t⟫_ℂ) := by
  have he := test_hermitian (generator_hermitian h w γ) (run G w γ t) (partner G w n k m)
  rw [eq_sub_of_add_eq (partner_action h hk hb hm w γ),response h,inner_sub_left,
    inner_smul_left,inner_smul_left,inner_sub_left,inner_smul_left,Spectrum.read_at,
    inner_neg_right,inner_smul_right] at he
  simp only [Complex.conj_ofReal] at he
  linear_combination he

/-- Testing with the corrected rather than bare mark resolves the
inverse-square-root relative precision of the jumping rate. -/
theorem test (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (γ t : ℝ) :
    mismatch n k m γ * (‖run G w γ t w‖ - ρ n) ≤
      ‖⟪initial V,run G w γ t⟫_ℂ‖ + ‖⟪partner G w n k m,probe G w γ t⟫_ℂ‖ := by
  have hn : 0 < n := by omega
  have hp := rho_pos hn
  have hx := initial_norm h hn
  have hr : ‖run G w γ t‖ = 1 := (walk_norm (generator_hermitian h w γ) t _).trans hx
  have hu := norm_inner_le_norm (𝕜 := ℂ) (initial V) (run G w γ t)
  rw [hx,hr,mul_one] at hu
  have he := congrArg norm (balance h hk hb hm w γ t)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,mismatch,← mul_assoc,show ρ n * Real.sqrt n = 1 from
    inv_mul_cancel₀ (by positivity),one_mul]
  refine le_trans ?_ (he.le.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le))
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left hu hp.le]

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
