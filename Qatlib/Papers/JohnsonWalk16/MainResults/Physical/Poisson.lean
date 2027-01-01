/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Trial
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact radial response to a point source with its mean removed

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

/-- Reference rate fixed by the solution vanishing on shell three.
It is not defined by finite-size perfect transfer. -/
def refRate (n : ℕ) := mass n / (36*(n.choose 3:ℝ))

/-- The reference rate is a valid positive jumping rate. -/
theorem refRate_pos (hn : 6 ≤ n) : 0 < refRate n :=
  div_pos (mass_pos n) (mul_pos (by norm_num) (count_pos (by omega)))

/-- Verification of the four rows before division by the vertex count. -/
theorem response_row (hn : 6 ≤ n) (v w : JohnsonVertex n 3) :
    mass n * (valency n 3 * trial n (exchangeDistance v w) - radial v w (trial n)) =
      36 * (n.choose 3 : ℝ) * (if exchangeDistance v w = 0 then 1 else 0) - 36 := by
  rw [row hn,valency]
  have hp := mass_pos n
  have hN := three_count (n:=n) (by omega)
  have hd : exchangeDistance v w ≤ 3 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  interval_cases i <;> norm_num [trial] <;> field_simp <;> (try unfold mass) <;>
    first | ring1 | linarith only [hN]

/-- Real Poisson equation, with the uniform component removed exactly. -/
theorem response (hn : 6 ≤ n) (v w : JohnsonVertex n 3) :
    refRate n * (valency n 3 * trial n (exchangeDistance v w) - radial v w (trial n)) =
      (if v = w then 1 else 0) - (ρ (n.choose 3))^2 := by
  have hp := count_pos (n:=n) (by omega)
  rw [refRate,div_mul_eq_mul_div,response_row hn,rho_sq]
  simp only [zero_iff]
  field_simp

/-- At the reference rate the shifted marked Hamiltonian maps the
corrected state to exactly minus the uniform ket times its marked amplitude. -/
theorem exact_action (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    op (shifted (search w (refRate n)) (refEnergy n 3 (refRate n))) (corrected w) =
      -((ρ (n.choose 3):ℂ) • start n 3) := by
  rw [action,corrected_at,one_smul]
  ext v
  rw [PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,PiLp.smul_apply,
    PiLp.sub_apply,PiLp.smul_apply,corrected,act,ket_at,start_at]
  have he := congrArg Complex.ofReal (response hn v w)
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] at he
  change (refRate n:ℂ) * ((valency n 3:ℂ) * (trial n (exchangeDistance v w):ℂ) -
    (radial v w (trial n):ℂ)) - _ = -((ρ (n.choose 3):ℂ)*(ρ (n.choose 3):ℂ))
  rw [he]
  ring

/-- Detuning affects only two directions in this action formula. -/
theorem detuned (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    let q := γ / refRate n
    op (shifted (search w γ) (refEnergy n 3 γ)) (corrected w) =
      ((q-1:ℝ):ℂ) • ket w - (q:ℂ) • ((ρ (n.choose 3):ℂ) • start n 3) := by
  dsimp only
  have h := exact_action hn w
  rw [action,corrected_at,one_smul] at h
  rw [action,corrected_at,one_smul,Complex.ofReal_sub,Complex.ofReal_one]
  let q : ℝ := γ / refRate n
  have rate : (q:ℂ) * (refRate n:ℂ) = γ := by
    rw [← Complex.ofReal_mul,show q * refRate n = γ from div_mul_cancel₀ _ (refRate_pos hn).ne']
  have hr := congrArg (fun z : Vec n 3 => (q:ℂ) • z) h
  rw [smul_sub, smul_smul,rate,smul_neg] at hr
  rw [← sub_add_cancel
    ((γ:ℂ) • ((valency n 3:ℂ) • corrected w - op (links n 3) (corrected w)))
    ((q:ℂ) • ket w),hr]
  dsimp only [q]
  module

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
