/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.RotatedRun
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Normalize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limit of the unmarked direction under the four-state dynamics

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

open BasisChange

/-- Near-resonant direction reinserted between the columns of the
full Fig. 7a matrix, using the source sign convention. -/
def direction4 (v : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun i => (liftThree v i:ℂ)

/-- Distance to the marked ket in the actual four-state norm. -/
theorem direction_norm {v : Fin 3 → ℝ} (h : oriented v) :
    ‖direction4 v - ket 0‖^2 = 2 - 2 * v 0 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
  norm_num [direction4,ket_at,liftThree,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [h.2]

/-- The true unit eigenvectors of the three-state block, lifted to the
four-state calculation, converge in norm to the target column. -/
theorem direction_limit {l : ℕ → ℝ} {v : ℕ → Fin 3 → ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, mode n (l n) (v n)) :
    Tendsto (fun n => ‖direction4 (v n) - ket 0‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n => Real.sqrt (2-2*v n 0)) atTop (𝓝 0) := by
    simpa using (((mode_limits hm).1.const_mul 2).const_sub 2).sqrt
  refine h.congr' (hm.mono fun n hn => ?_)
  rw [← direction_norm hn.2.2,Real.sqrt_sq (norm_nonneg _)]

/-- Output of the complete four-coordinate approximation from r. -/
def predicted (n : ℕ) : EuclideanSpace ℂ (Fin 4) :=
  walk (cx (HprimeLead (gammaC n) n)) (clock n) (ket 1)

/-- Norm conservation in the retained four-coordinate model. -/
theorem predicted_norm (hn : 6 ≤ n) : ‖predicted n‖ = 1 :=
  (walk_norm (hermitians (by exact_mod_cast hn : (6:ℝ) ≤ n) (gammaC n)).2 _ _).trans (ket_norm _)

/-- Projection onto the marked coordinate, with no assumption on phase. -/
theorem discarded (hn : 6 ≤ n) :
    ‖predicted n - predicted n 0 • ket 0‖ = Real.sqrt (1-surrogate n (clock n)) := by
  have h : ⟪ket 0,predicted n⟫_ℂ = predicted n 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [ket_at,mul_ite]
  have he : ‖predicted n - predicted n 0 • ket 0‖^2 = 1-surrogate n (clock n) := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,ket_norm,predicted_norm hn,
      inner_smul_left,h,RCLike.re_to_complex,Complex.conj_mul',← Complex.ofReal_pow,
      Complex.ofReal_re]
    change _ = 1 - ‖predicted n 0‖^2
    ring
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- The r-to-u transfer in the retained four-dimensional walk. The
phase is tracked by the actual marked amplitude, whose norm tends to one. -/
theorem unmarked_to_mode {l : ℕ → ℝ} {v : ℕ → Fin 3 → ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, mode n (l n) (v n)) :
    Tendsto (fun n => ‖predicted n 0‖) atTop (𝓝 1) ∧
    Tendsto (fun n => ‖predicted n - predicted n 0 • direction4 (v n)‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => ‖predicted n 0‖) atTop (𝓝 1) := by
    have h := rotated_success.sqrt
    rw [Real.sqrt_one] at h
    exact h.congr fun _ => Real.sqrt_sq (norm_nonneg _)
  have he : Tendsto (fun n => Real.sqrt (1-surrogate n (clock n)) +
      ‖predicted n 0‖ * ‖direction4 (v n)-ket 0‖) atTop (𝓝 0) := by
    simpa using (rotated_success.const_sub 1).sqrt.add (hp.mul (direction_limit hm))
  refine ⟨hp,squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (predicted n 0 • ket 0) _).trans_eq ?_
  rw [discarded hn,← smul_sub,norm_smul,norm_sub_rev (ket 0)]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
