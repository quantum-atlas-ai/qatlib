/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ranges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex states and a real driver moment

We use the physical Euclidean norm to compare measurement statistics.
The real transition estimates are transferred to the same complex
Hamiltonian that generates the Schrödinger trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open LinearEvolution
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι]

/-- View a real amplitude vector in the physical complex Hilbert space. -/
def ket (x : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (Complex.ofRealHom ∘ x)

omit [Fintype ι] in
/-- Each individual probability agrees with the real squared amplitude. -/
theorem ket_prob (x : ι → ℝ) (i : ι) : ‖ket x i‖^2 = (x i)^2 := by
  change ‖(x i:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Passage to complex states preserves the squared norm. -/
theorem ket_norm (x : ι → ℝ) : ‖ket x‖^2 = ∑ i, (x i)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,ket_prob]

/-- A real unit vector gives a normalized physical state. -/
theorem ket_unit {x : ι → ℝ} (hx : ∑ i, (x i)^2 = 1) : ‖ket x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [ket_norm,hx,one_pow]

/-- The real matrix action is the restriction of its complex lift. -/
theorem ket_action [DecidableEq ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    lift A (ket v) = ket (A *ᵥ v) := by
  apply WithLp.ofLp_injective
  funext i
  change (Complex.ofRealHom.mapMatrix A *ᵥ (Complex.ofRealHom ∘ v)) i = _
  rw [RingHom.mapMatrix_apply,← RingHom.map_mulVec]
  rfl

/-- Uniform second moment of the transverse driver in a unit state. -/
theorem driver_square (hd : 0 ≤ d) (hu : strength n d ≤ n)
    {x : Site n → ℝ} (hx : ∑ i, (x i)^2 = 1) :
    (∑ z, ((bushH0Lam n d *ᵥ x) z)^2) ≤ (2*(n:ℝ))^2 := by
  have hh := (lift (bushH0Lam n d)).le_of_opNorm_le (driver_norm hd hu) (ket x)
  rw [ket_unit hx,mul_one,ket_action] at hh
  rw [← ket_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

/-- The ℓ¹ measurement distance of two normalized states is at most
twice their Euclidean distance. -/
theorem measurement {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∑ i, |‖u i‖^2-‖v i‖^2|) ≤ 2*‖u-v‖ := by
  have h₁ : ∑ i, (‖u i‖+‖v i‖)^2 ≤ 4 := by
    have he (i) : (‖u i‖+‖v i‖)^2 ≤ 2*(‖u i‖^2+‖v i‖^2) := by
      linarith [sq_nonneg (‖u i‖-‖v i‖)]
    refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
    rw [← mul_sum,sum_add_distrib,← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq,hu,hv]
    norm_num
  have he (i) : |‖u i‖^2-‖v i‖^2| ≤ (‖u i‖+‖v i‖)*‖(u-v) i‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖u i‖+‖v i‖ by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  refine (sum_le_sum (s := univ) (fun i _ => he i)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖+‖v i‖)
    (fun i => ‖(u-v) i‖)).trans ?_
  rw [← EuclideanSpace.norm_sq_eq,mul_pow]
  exact mul_le_mul_of_nonneg_right (h₁.trans_eq (by norm_num)) (sq_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
