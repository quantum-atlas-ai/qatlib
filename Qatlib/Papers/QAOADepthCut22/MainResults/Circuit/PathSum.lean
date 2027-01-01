/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Paths
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full-register path sum for arbitrary cost and readout

Evaluating the bra and ket kernels pairs the two mixer entries
at each site. The only dependence on the classical cost is the
phase containing the signed angles `Gamma`. This yields Eq. (4.4)
of arXiv:2110.14206v3 before any restriction of the graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {V : Type} {p : ℕ}

/-- Signed sum of the cost at the complete configurations. -/
def pathAngle (γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (z : V → Bits p) : ℝ :=
  ∑ i, Gamma γ i * c (slice z i)

/-- The accumulated phase of a bra and ket path. -/
def pathPhase (γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (z : V → Bits p) : ℂ :=
  Complex.exp (Complex.I * (pathAngle γ c z : ℂ))

/-- Positive angles belong to the bra, negative angles to the ket. -/
theorem pathPhase_layers (γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (z : V → Bits p) :
    pathPhase γ c z = ∏ r, Complex.exp
      (Complex.I * (γ r : ℂ) * (c (slice z (left r)) : ℂ) +
        -Complex.I * (γ r : ℂ) * (c (slice z (right r)) : ℂ)) := by
  rw [pathPhase,pathAngle,sum_sites,center_angle,zero_mul,zero_add,
    Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [(angles γ r).1,(angles γ r).2]
  congr 1
  push_cast
  ring

private theorem star_phase (t c : ℝ) :
    star (Complex.exp (-Complex.I * (t : ℂ) * (c : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  simp

variable [Fintype V]

/-- The two uniform amplitudes contribute one factor `1/2` per site. -/
theorem plus_weight (x : V → Bool) :
    star (plus V x) * plus V x = ∏ _ : V, (1/2 : ℂ) := by
  have h : (Real.sqrt (2:ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold plus
  rw [star_pow,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_pow,← sq,
    inv_pow,h,Finset.prod_const,Finset.card_univ,one_div]

private theorem weight_layers (β : Fin p → ℝ) (z : V → Bits p) :
    ∏ v, f β (z v) = (∏ _ : V, (1/2 : ℂ)) *
      ∏ r, ∏ v, Message.pair β (z v) r := by
  simp only [paired,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]

variable [DecidableEq V]

private theorem step_pair (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ)
    (z : V → Bits p) (r : Fin p) :
    star (step (β r) (γ r) c (slice z (innerLeft r)) (slice z (left r))) *
      step (β r) (γ r) c (slice z (innerRight r)) (slice z (right r)) =
    (∏ v, Message.pair β (z v) r) * Complex.exp
      (Complex.I * (γ r : ℂ) * (c (slice z (left r)) : ℂ) +
        -Complex.I * (γ r : ℂ) * (c (slice z (right r)) : ℂ)) := by
  rw [step_entry,step_entry,star_mul,star_phase,star_prod,Complex.exp_add]
  simp only [Message.pair, Finset.prod_mul_distrib, slice, q_adjoint,star_star]
  ring

/-- Eq. (4.4) term by term. -/
theorem amplitudePair_eq (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (z : V → Bits p) :
    amplitudePair β γ c z = (∏ v, f β (z v)) * pathPhase γ c z := by
  dsimp only [amplitudePair,chain]
  rw [star_mul,star_prod,weight_layers,pathPhase_layers]
  simp only [next_left,next_right]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = b * c * (a * d) by intros; ring,
    plus_weight,← Finset.prod_mul_distrib]
  simp only [step_pair,Finset.prod_mul_distrib,mul_assoc]

/-- Inserting the basis resolutions in the actual circuit of Eq. (2.1)
gives this joint sum over the paths of all sites. No depth, graph
or locality assumptions are needed. -/
theorem path_sum (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (O : (V → Bool) → ℂ) :
    expectation β γ c O = ∑ z : V → Bits p, (∏ v, f β (z v)) *
      (pathPhase γ c z * O (slice z (middle p))) := by
  rw [expectation_pairs]
  simp only [amplitudePair_eq,mul_assoc]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
