/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Coins
public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Population
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite input precision and the conditional success guarantee

The ideal rounding uses the true weights. The implemented
rounding uses only supplied cell indices, fractional numerators
and mb fair bits. A linear perturbation estimate relates the two.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Variation

variable {m N b : ℕ} {B ε a : ℝ} (hB : 0 < B) (hN : 0 < N)

/-- One rounded weight has at most N+1 output symbols.
The integer coding error changes every probability by at most 2⁻ᵇ. -/
theorem one_error {q : Code N b} {w : Input B} (he : accurate q w) :
    distance (law hB hN w) (discrete q hN) ≤ ((N:ℝ)+1)/2^b := by
  have hi (j : Fin (N+1)) :
      |(law hB hN w).prob j - (discrete q hN).prob j| ≤ 1/(2:ℝ)^b :=
    (stable (index N w) (position q) j).trans he
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring)

/-- Linear growth of the distributional error in m. -/
theorem product_error {q : Fin m → Code N b} {w : Fin m → Input B}
    (he : ∀ i, accurate (q i) (w i)) :
    distance (sample hB hN w) (samples q hN) ≤ m*((N:ℝ)+1)/2^b := by
  refine (joint (fun i => law hB hN (w i)) (fun i => discrete (q i) hN)).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => one_error hB hN (he i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

/-- Transfer from an ideal good event to the measured conditional
success function of the actual algorithm. -/
theorem transfer {q : Fin m → Code N b} {w : Fin m → Input B}
    (he : ∀ i, accurate (q i) (w i)) (E : (Fin m → Fin (N+1)) → Prop) [DecidablePred E]
    (f : (Fin m → Fin (N+1)) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ha : 0 ≤ a) (hg : ∀ x, E x → 0 < (sample hB hN w).prob x → a ≤ f x)
    (hE : 1-ε ≤ eventMass (sample hB hN w) E) :
    a * (1-ε-m*((N:ℝ)+1)/2^b) ≤
      (coins m b).expect (fun bits => f (draw q bits)) := by
  let L := sample hB hN w
  let K := samples q hN
  rw [run q hN]
  have hd := (sub_le_sub hE (product_error hB hN he)).trans (retain L K E)
  refine (mul_le_mul_of_nonneg_left hd ha).trans ?_
  rw [eventMass,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · next hx =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hg x hx.1 hx.2) (K.nonneg _)
  · rw [mul_zero]
    exact mul_nonneg (K.nonneg _) (hf x)

/-- Precision need only grow logarithmically in m and N to keep
the total variation contribution below 1/16. -/
def bits (m N : ℕ) := Nat.clog 2 (16*m*(N+1))

/-- The prescribed finite input and coin budget suffices. -/
theorem precision (m N : ℕ) :
    (m:ℝ)*((N:ℝ)+1)/2^(bits m N) ≤ 1/16 := by
  have he : 16*(m:ℝ)*((N:ℝ)+1) ≤ (2:ℝ)^(bits m N) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (16*m*(N+1)))
  rw [div_le_iff₀ (by positivity)]
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
