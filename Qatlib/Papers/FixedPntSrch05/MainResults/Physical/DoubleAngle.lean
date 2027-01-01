/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Rotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The prepared-plane parameterization and Figure 3

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

open Real

omit [DecidableEq I] in
/-- Choose a first-quadrant angle from the actual prepared target mass.
The convention remains meaningful at either endpoint. -/
theorem angle (M : I → Bool) (h : Normalized ψ) :
    ∃ θ ∈ Set.Icc (0:ℝ) (π/2), sin θ = √(mass M true ψ) ∧ cos θ = √(mass M false ψ) := by
  have hp := mass_nonneg M true ψ
  have hm := mass_nonneg M false ψ
  have hu : mass M true ψ ≤ 1 := by rw [missed M h] at hm; linarith
  have hs : √(mass M true ψ) ≤ 1 := by nlinarith only [Real.sq_sqrt hp,hu]
  refine ⟨arcsin (√(mass M true ψ)),
    ⟨arcsin_nonneg.mpr (sqrt_nonneg _),arcsin_le_pi_div_two _⟩,?_,?_⟩
  · exact sin_arcsin (by linarith [sqrt_nonneg (mass M true ψ)]) hs
  · rw [cos_arcsin,sq_sqrt hp,missed M h]

/-- The unmarked reflection of Section 2 and of Figure 3, with the
sin(2θ) and cos(2θ) coefficients on normalized directions. -/
theorem doubled (M : I → Bool) (h : Normalized ψ) (hd : 0 < mass M false ψ)
    {θ : ℝ} (hs : sin θ = √(mass M true ψ)) (hc : cos θ = √(mass M false ψ)) :
    diffuse ψ *ᵥ direction M false ψ =
      (sin (2*θ) : ℂ) • direction M true ψ + (cos (2*θ) : ℂ) • direction M false ψ := by
  have he : cos (2*θ) = gain M ψ := by
    rw [cos_two_mul',hs,hc,sq_sqrt (mass_nonneg M true ψ),sq_sqrt hd.le,missed M h,gain]
    ring
  rw [turn M h hd,sin_two_mul,hs,hc,he,mul_right_comm (2:ℝ)]

/-- The geometrical description always applies to the joint non-target,
with the target direction normalized whenever it is populated. -/
theorem diagram (M : I → Bool) (h : Normalized ψ) :
    let φ := joint (coin (1/2)) ψ
    ∃ θ ∈ Set.Icc (0:ℝ) (π/2), sin θ ^ 2 = (1-mass M false ψ)/2 ∧
      cos (2*θ) = mass M false ψ ∧
      φ = (sin θ : ℂ) • direction (select M) true φ +
        (cos θ : ℂ) • direction (select M) false φ ∧
      diffuse φ *ᵥ direction (select M) false φ =
        (sin (2*θ) : ℂ) • direction (select M) true φ +
        (cos (2*θ) : ℂ) • direction (select M) false φ := by
  have hn := normalized half_coin.1 h
  obtain ⟨θ,ht,hs,hc⟩ := angle (select M) hn
  have hθ : sin θ ^ 2 = (1-mass M false ψ)/2 := by
    rw [hs,sq_sqrt (mass_nonneg _ _ _),half_joint M h]
  refine ⟨θ,ht,hθ,?_,?_,doubled _ hn (reject_pos M h) hs hc⟩
  · rw [cos_two_mul']
    linarith only [sin_sq_add_cos_sq θ,hθ]
  · rw [hs,hc]
    exact plane _ _

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
