/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Projection
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sizes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite transfer is impossible on the tetrahedral graph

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

/-- The image of the marked ket under the unweighted adjacency is the
indicator of the first distance shell. -/
theorem ket_row (v w : JohnsonVertex n 3) :
    op (links n 3) (ket w) v = if exchangeDistance v w = 1 then 1 else 0 := by
  rw [at_vertex,mulVec,dotProduct]
  simp only [ket_at,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

/-- The full shifted ket has one diagonal coordinate and one entry per neighbor. -/
theorem target_action (w : JohnsonVertex n 3) (γ : ℝ) :
    op (shifted (search w γ) (refEnergy n 3 γ)) (ket w) =
      profile w (fun i => if i = 0 then γ*valency n 3-1 else if i = 1 then -γ else 0) := by
  rw [action,ket_at,ite_eq_left rfl,one_smul]
  ext v
  rw [PiLp.sub_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,ket_row,ket_at]
  change _ = ((if exchangeDistance v w = 0 then γ*valency n 3-1 else
    if exchangeDistance v w = 1 then -γ else 0:ℝ):ℂ)
  by_cases h : v = w
  · subst v
    simp [(zero_iff w w).mpr rfl]
  by_cases h₁ : exchangeDistance v w = 1 <;> simp [zero_iff,h,h₁]

/-- At every rate the squared energy residual at the mark is a quadratic
in the rate, with the true degree in both terms. -/
theorem target_square (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    ‖op (shifted (search w γ) (refEnergy n 3 γ)) (ket w)‖^2 =
      (γ*valency n 3-1)^2 + valency n 3*γ^2 := by
  rw [target_action,profile_norm,Fin.sum_univ_four]
  obtain ⟨h₀,h₁,_,_⟩ := counts hn w
  norm_num [h₀,h₁,valency]

/-- A tetrahedral graph is strictly sparser than a complete graph. -/
theorem sparse (hn : 6 ≤ n) : valency n 3 + 1 < (n.choose 3:ℝ) := by
  have hx : 0 ≤ (n:ℝ) - 6 := sub_nonneg.mpr (by exact_mod_cast hn)
  have h := three_count (n:=n) (by omega)
  simp only [valency,Nat.cast_ofNat]
  linarith only [h,hx,sq_nonneg ((n:ℝ)-6),pow_nonneg hx 3]

/-- Completing the square shows that the residual is always too large
for exact transfer from the uniform state. -/
theorem mismatch_energy (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    (ρ (n.choose 3))^2 < ‖op (shifted (search w γ) (refEnergy n 3 γ)) (ket w)‖^2 := by
  have hD : 0 < valency n 3 := by
    have h : (6:ℝ) ≤ n := by exact_mod_cast hn
    norm_num [valency]
    linarith
  rw [rho_sq,target_square hn]
  refine (one_div_lt_one_div_of_lt (by positivity) (sparse hn)).trans_le ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hD.le (sq_nonneg (γ*(valency n 3+1)-1))]

/-- No finite instance with n≥6 can have probability one for any constant
rate and any time. This includes the numerical example in Figure 5. -/
theorem strict (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) : hit w γ t < 1 := by
  apply lt_of_le_of_ne (hit_bounds (by omega) w γ t).2
  intro h
  let u := walk (search w γ) t (start n 3)
  have hu : ‖u‖ = 1 := (walk_norm (hermitian w γ) _ _).trans (start_norm (by omega))
  have he : ‖u w‖ = 1 := by
    have hp : ‖u w‖^2 = 1 := h
    nlinarith only [hp,norm_nonneg (u w)]
  have hf : ‖op (shifted (search w γ) (refEnergy n 3 γ)) u‖ = ρ (n.choose 3) :=
    (conserved (hermitian w γ) (refEnergy n 3 γ) t (start n 3)).trans (speed hn w γ)
  rw [at_one w u hu h,map_smul,norm_smul,he,one_mul] at hf
  exact (mismatch_energy hn w γ).ne (congrArg (fun x : ℝ => x^2) hf.symm)

/-- The Figure 5 rate gives strictly less than unit hit probability at all times. -/
theorem figure_five (w : JohnsonVertex 100 3) (t : ℝ) : hit w 0.003455 t < 1 :=
  strict (by decide) w _ t

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
