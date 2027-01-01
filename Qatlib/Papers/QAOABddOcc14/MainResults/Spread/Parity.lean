/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Success
public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Moments of the full signed parity sum before the cost phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Moments

/-- Twice the centered score equals the sum of the signed parities. -/
def score (A : E3Instance n) (x : Basis n) := ∑ p ∈ presentTriples A, term A p x

/-- Agreement with the physical cost used by the circuit. -/
theorem centered (A : E3Instance n) (x : Basis n) :
    A.objectiveValue x = score A x / 2 := by
  rw [objective_sum,score]
  ring

/-- Complementing every input bit negates every cubic parity. -/
theorem negate (A : E3Instance n) (x : Basis n) :
    score A (flip Finset.univ x) = -score A x := by
  simp only [score,term,spin_flip,Finset.inter_univ,Triple.sites_card]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Parseval for distinct present triples. This uses no randomness in
the constraint signs, only a uniform assignment of the variables. -/
theorem second (A : E3Instance n) : (𝔼 x, score A x ^ 2) = A.numEquations := by
  simp only [score,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  have h (p : Triple n) (hp : p ∈ presentTriples A) :
      ∑ q ∈ presentTriples A, (𝔼 x, term A p x * term A q x) = 1 := by
    rw [Finset.sum_eq_single_of_mem p hp (fun q _ ne => Expansion.orthogonal A ne.symm)]
    have he (x : Basis n) : term A p x * term A p x = 1 := by
      rcases term_cases hp x with e|e <;> simp [e]
    simp only [he,Fintype.expect_const]
  rw [Finset.sum_comm,Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- Every support occurs once, so the fourth moment grows at most
quadratically even for variables present in every equation. -/
theorem fourth (A : E3Instance n) :
    (𝔼 x, score A x ^ 4) ≤ 729 * (A.numEquations:ℝ)^2 := by
  let a (p : Triple n) := (A.d p : ℝ)
  have hc : capped (presentTriples A) Triple.sites (fun _ => 1) := by
    intro j _
    exact Finset.card_le_one.mpr fun p hp q hq =>
      Triple.sites_injective ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have he (x : Basis n) : score A x = form (presentTriples A) Triple.sites a x := by
    simp only [score,form,a,term,spin_product,chi]
  have hs (p : Triple n) (hp : p ∈ presentTriples A) : a p ^ 2 = 1 := by
    rcases A.dval p with e|e|e
    · simp [a,e]
    · exact ((Finset.mem_filter.mp hp).2 e).elim
    · simp [a,e]
  simp_rw [he]
  refine (even_moment _ _ a _ (l := 2) (by decide) hc).trans_eq ?_
  unfold energy
  simp only [Triple.sites_card,Nat.cast_one,one_mul]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ) * Moments.weight 2 ^ 3)
    (fun p hp => by rw [hs p hp]),Finset.sum_const,nsmul_eq_mul]
  rw [show (presentTriples A).card = A.numEquations from rfl]
  norm_num [Moments.weight]
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
