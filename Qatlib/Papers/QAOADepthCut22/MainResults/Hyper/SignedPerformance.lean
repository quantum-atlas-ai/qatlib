/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Objective
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.DegreeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Performance of QAOA on large-girth signed hypergraphs

Theorem 2 of arXiv:2110.14206v3 for q = k+1 ≥ 2, D > 0 and a
nonempty edge set. This is the fraction obtained by actual Born
sampling of the full QAOA circuit. The result holds at every
fixed choice of angles and for every assignment of the signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Circuit Filter Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {H : E → Finset V} {k D p : ℕ} [NeZero k]
variable (J : E → Bool) (β γ : Fin p → ℝ)
variable (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p)
include hu hd hg

/-- The average over the whole hypergraph equals a single signed
central readout in the contracted formula. -/
theorem average_central :
    (fraction H J D β γ : ℂ) = (1 + central k β γ D true) / 2 := by
  have he : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  rw [fraction_eq,Complex.ofReal_div,Complex.ofReal_sum]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_ofNat,signed_expectation J β γ hu hd hg]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_natCast]
  field_simp

/-- Equality of expected scores for any two choices of the couplings. -/
theorem sign_independent (J' : E → Bool) :
    fraction H J D β γ = fraction H J' D β γ := by
  apply Complex.ofReal_inj.mp
  rw [average_central J β γ hu hd hg,average_central J' β γ hu hd hg]

/-- Eq. (8.5) on any chosen edge r, with the reference circuit
prepared using only negative couplings. -/
theorem all_negative (r : E) :
    fraction H J D β γ = 1/2 - (∑ x, probability β γ (cost H (fun _ => true) D) x *
      parity (H r) x) / 2 := by
  apply Complex.ofReal_inj.mp
  rw [average_central J β γ hu hd hg,
    ← signed_expectation (fun _ => true) β γ hu hd hg r]
  simp only [signedSpin,spin,ite_true,neg_one_mul,mul_neg,Finset.sum_neg_distrib,
    Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit hu hd hg [NeZero k] in
private theorem scale_product (k : ℕ) (hD : 0 < D) :
    Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) *
      Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) = 1/2 := by
  rw [← Real.sqrt_mul (by positivity),
    show (D:ℝ) / (2 * ((k:ℝ)+1)) * (((k:ℝ)+1) / (2 * (D:ℝ))) = (1/2:ℝ)^2 by field_simp,
    Real.sqrt_sq (by norm_num)]

/-- Eq. (8.4) with exactly the finite-degree recurrence (8.7)–(8.8).
The cost operator contains the factor 1/√D, so D is positive. -/
theorem finite_formula (hD : 0 < D) :
    (fraction H J D β γ : ℂ) = 1/2 + finiteValue k β γ D *
      (Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) : ℂ) := by
  have hs : (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) *
      (Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul,scale_product k hD,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [average_central J β γ hu hd hg,← central_value k β γ D true,
    mul_right_comm (_ : ℂ) (central k β γ D true),hs]
  ring

/-- The expectation, J-independence and the pointwise large-degree
limit of the coefficient in Theorem 2, for one fixed pair of angle lists. -/
theorem theorem_two (hD : 0 < D) :
    (fraction H J D β γ : ℂ) = 1/2 + finiteValue k β γ D *
        (Real.sqrt (((k:ℝ)+1) / (2 * (D:ℝ))) : ℂ) ∧
      (∀ J' : E → Bool, fraction H J D β γ = fraction H J' D β γ) ∧
      Tendsto (finiteValue k β γ) atTop (𝓝 (infiniteValue k β γ)) :=
  ⟨finite_formula J β γ hu hd hg hD,sign_independent J β γ hu hd hg,degree_limit k β γ⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
