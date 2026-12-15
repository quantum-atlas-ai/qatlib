/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DissipVarFw26.FrameworkCost.PL
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.PauliRealMoments

@[expose] public section

/-!
# Bounded objectives under global Polyak–Łojasiewicz

[YaoEtAl2026], Appendix B, places both smoothness and the
Polyak–Łojasiewicz inequality on the whole parameter space. For the
trace objective in Equation (48), a uniformly bounded cost with these
two assumptions is constant. An ascent iteration proves the
obstruction from any positive gap.
-/

set_option autoImplicit false

open scoped Gradient InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.DissipVarFw26.FrameworkCost

open Qatlib.Papers.DissipVarFw26.FrameworkCost.Descent
open Qatlib.Papers.DissipVarFw26.FrameworkCost.PL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under the printed global smoothness and PL conditions, any point with positive gap
generates an ascent trajectory whose cost is unbounded above. -/
theorem global_pl_unbounded (f : E → ℝ) (β μ fstar : ℝ)
    (hβ : 0 < β) (hμ : 0 < μ) (hsmooth : SmoothGrad f β) (hpl : PLCond f μ fstar)
    (x : E) (hx : fstar < f x) (M : ℝ) : ∃ y, M < f y := by
  let η := 1 / β
  have hη : 0 < η := one_div_pos.mpr hβ
  have hηβ : β * η = 1 := by
    dsimp [η]
    field_simp
  have step (z : E) : f z + η * μ * (f z - fstar) ≤ f (z + η • ∇ f z) := by
    have quad := quadratic_lower_bound f β hβ.le hsmooth z (η • ∇ f z)
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη, mul_pow] at quad
    have hp := mul_le_mul_of_nonneg_left (hpl z) hη.le
    have he : β / 2 * (η ^ 2 * ‖∇ f z‖ ^ 2) = η / 2 * ‖∇ f z‖ ^ 2 := by
      calc
        _ = (β * η) * (η / 2 * ‖∇ f z‖ ^ 2) := by ring
        _ = _ := by rw [hηβ, one_mul]
    rw [he] at quad
    linarith
  let y (n : ℕ) := (fun z => z + η • ∇ f z)^[n] x
  let c := η * μ * (f x - fstar)
  have hc : 0 < c := mul_pos (mul_pos hη hμ) (sub_pos.mpr hx)
  have hb (n : ℕ) : f x + (n : ℝ) * c ≤ f (y n) := by
    induction n with
    | zero => simp [y]
    | succ n hn =>
      have hmono : f x ≤ f (y n) :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc.le)).trans hn
      have hinc : c ≤ η * μ * (f (y n) - fstar) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hmono fstar) (mul_pos hη hμ).le
      have hy : y (n + 1) = y n + η • ∇ f (y n) :=
        Function.iterate_succ_apply' _ _ _
      rw [hy, Nat.cast_succ]
      linarith [step (y n)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - f x) / c)
  have hn' := (div_lt_iff₀ hc).mp hn
  exact ⟨y n, by linarith [hb n]⟩

/-- A bounded quantum expectation with the source's all-parameter smoothness and PL
assumptions has zero gap everywhere whenever the reference value is a global lower bound. -/
theorem global_pl_gap_zero (f : E → ℝ) (β μ fstar M : ℝ)
    (hβ : 0 < β) (hμ : 0 < μ) (hsmooth : SmoothGrad f β) (hpl : PLCond f μ fstar)
    (hlower : ∀ x, fstar ≤ f x) (hupper : ∀ x, f x ≤ M) (x : E) : f x = fstar := by
  have hx : f x ≤ fstar := by
    by_contra! hx
    obtain ⟨y, hy⟩ := global_pl_unbounded f β μ fstar hβ hμ hsmooth hpl x hx M
    exact (not_lt_of_ge (hupper y)) hy
  exact le_antisymm hx (hlower x)

/-- The actual trace expectation in Eq. (48) has zero gap under the two global assumptions
when the reset evolution produces density states for every input parameter. -/
theorem trace_cost_global_pl_gap_zero {I : Type} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (ρ : E → Matrix I I ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, Matrix.trace (ρ x) = 1)
    (β μ fstar : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hsmooth : SmoothGrad (fun x => (Matrix.trace (O * ρ x)).re) β)
    (hpl : PLCond (fun x => (Matrix.trace (O * ρ x)).re) μ fstar)
    (hlower : ∀ x, fstar ≤ (Matrix.trace (O * ρ x)).re) (x : E) :
    (Matrix.trace (O * ρ x)).re = fstar := by
  exact global_pl_gap_zero _ β μ fstar ‖O‖ hβ hμ hsmooth hpl hlower
    (fun y => (le_abs_self _).trans
      (Qatlib.Concepts.ShadowModels.ShadowChannel.abs_trace_density_le_norm O (ρ y) (hρ y) (ht y))) x

end Qatlib.Papers.DissipVarFw26.FrameworkCost
