/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BiasedWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Using the full binomial sum in the cut bound

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- The normalization of the biased terms, including both endpoints. -/
theorem sum_weights (x₀ : ℝ) (L : ℕ) :
    ∑ t ∈ Finset.range (L+1), weight L x₀ t = (1+x₀)^L := by
  rw [add_comm 1 x₀,add_pow]
  simp [weight,mul_comm]

/-- A single term is controlled by the generating polynomial. -/
theorem weight_le (hx : 0 ≤ x₀) (ht : t ≤ L) : weight L x₀ t ≤ (1+x₀)^L := by
  rw [← sum_weights]
  exact Finset.single_le_sum (f := weight L x₀) (fun _ _ => by unfold weight; positivity)
    (Finset.mem_range.mpr (by omega))

/-- Squared sum from Cauchy–Schwarz. No estimate for the location of
the maximum term is needed. -/
theorem Progression.normalized (h : Progression N Z x₀ L) (hr : stage j ≤ L/2) :
    N j * (1+x₀)^(2*L) ≤ Z*((L+1:ℕ):ℝ)^2*(weight L x₀ (stage j))^2 := by
  let F := Finset.range (L+1)
  have hc : (∑ t ∈ F, weight L x₀ t)^2 ≤
      ((L+1:ℕ):ℝ) * ∑ t ∈ F, (weight L x₀ t)^2 := by
    simpa only [F,one_mul,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (weight L x₀)
  have hh (t : ℕ) (ht : t ∈ F) : N j*(weight L x₀ t)^2 ≤ Z*(weight L x₀ (stage j))^2 :=
    h.each hr (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have ht := Finset.sum_le_sum hh
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at ht
  rw [Nat.mul_comm 2 L,pow_mul,← sum_weights]
  refine (mul_le_mul_of_nonneg_left hc (h.nonneg j)).trans ?_
  have hf : (F.card:ℝ) = ((L+1:ℕ):ℝ) := by rw [show F = Finset.range (L+1) from rfl,
    Finset.card_range]
  rw [hf] at ht
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (L+1))]

/-- The actual labelled counts inherit the squared generating-function
bound with no loss of the relative side size. -/
theorem CutData.binomial (S : Finset V) (h : CutData (Fintype.card V) k S.card)
    (hr : stage j ≤ trials S.card/2) :
    ((stratum k S j).card:ℝ)*(1+ratio (Fintype.card V) S.card)^(2*trials S.card) ≤
      (family V k).card*((trials S.card+1:ℕ):ℝ)^2 *
        (weight (trials S.card) (ratio (Fintype.card V) S.card) (stage j))^2 :=
  (h.progression S).normalized hr

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
