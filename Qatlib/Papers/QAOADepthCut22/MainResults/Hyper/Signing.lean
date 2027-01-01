/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Objective
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite signing bound for the worst-case comparison

An independent exponential-moment estimate supplies a comparison
instance on the very same hypergraph. The estimate avoids an appeal
to existence of large-girth random graphs and holds for arbitrary
arity. It does not give the sharp generalized Parisi constant.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

variable {V E : Type} [Fintype E] (H : E → Finset V)

omit [Fintype E] in
/-- Evaluate the exponential moment of one spin product over both signs. -/
theorem single_moment (t : ℝ) (x : V → Bool) (e : E) :
    ∑ s, Real.exp (t * (spin s * parity (H e) x)) = 2 * Real.cosh t := by
  have hp : parity (H e) x ^ 2 = 1 := by
    rw [parity,← Finset.prod_pow]
    exact Finset.prod_eq_one fun v _ => by cases hv : x v <;> simp [spin]
  rw [sq_eq_one_iff] at hp
  rcases hp with hp|hp <;> simp [hp,spin,Real.cosh_eq] <;> ring

/-- The full exponential moment over all assignments of edge signs. -/
theorem sign_moment [DecidableEq E] (t : ℝ) (x : V → Bool) :
    ∑ J : E → Bool, Real.exp (t * ∑ e, signedSpin H J e x) =
      (2 * Real.cosh t)^Fintype.card E := by
  let g (e : E) (s : Bool) := Real.exp (t * (spin s * parity (H e) x))
  have he (e : E) : ∑ s, g e s = 2 * Real.cosh t := single_moment H t x e
  simp only [Finset.mul_sum,Real.exp_sum,signedSpin]
  rw [← Fintype.prod_sum g]
  simp only [he,Finset.prod_const,Finset.card_univ]

variable [Fintype V] [DecidableEq V]

/-- Exponential sum over the configurations for one signing. -/
def partition (t : ℝ) (J : E → Bool) :=
  ∑ x, Real.exp (t * ∑ e, signedSpin H J e x)

open scoped Classical in
private theorem low_partition (t : ℝ) :
    ∃ J, partition H t J ≤ (2:ℝ)^Fintype.card V * Real.cosh t ^ Fintype.card E := by
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun J _ => h J)
  unfold partition at hh
  rw [Finset.sum_comm] at hh
  simp only [sign_moment,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow] at hh
  linarith only [hh]

/-- A single signing controls all assignments x at once. -/
theorem signing (t : ℝ) :
    ∃ J, ∀ x, t * (∑ e, signedSpin H J e x) ≤
      Fintype.card V * Real.log 2 + Fintype.card E * (t^2/2) := by
  obtain ⟨J,hJ⟩ := low_partition H t
  refine ⟨J,fun x => Real.exp_le_exp.mp ?_⟩
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hx : Real.exp (t * ∑ e, signedSpin H J e x) ≤ partition H t J :=
    Finset.single_le_sum (f := fun x => Real.exp (t * ∑ e, signedSpin H J e x))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ x)
  exact hx.trans (hJ.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) _) (by positivity)))

omit [Fintype V] [DecidableEq V] in
/-- The fraction satisfied by each assignment is affine in the
signed product sum, including signs unfavorable to that assignment. -/
theorem signed_score (J : E → Bool) (x : V → Bool) :
    score H J x = (Fintype.card E + (∑ e, signedSpin H J e x : ℝ)) / 2 := by
  rw [score,← Finset.sum_div,Finset.sum_add_distrib]
  simp

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
