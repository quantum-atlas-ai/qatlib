/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Dyadic

@[expose] public section

/-!
# The simultaneous rounding procedure uses exactly mb fair bits

One independent b-bit block supplies an integer threshold for
each term. The joint statement applies to any score or success
probability subsequently evaluated on the rounded record.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open PredicateFour.Typicality Greedy

variable {m b N : ℕ} (q : Fin m → Code N b)

/-- Independent b-bit blocks. -/
def coins (m b : ℕ) : FinDist (Fin m → Fin b → Bool) :=
  independentSampleLaw (fun _ => uniformCube)

/-- One output integer per coefficient, using integer comparisons only. -/
def draw (bits : Fin m → Fin b → Bool) (i : Fin m) := pick (q i) (bits i)

/-- The finite product law generated from the supplied rounded positions. -/
def samples (hN : 0 < N) := independentSampleLaw fun i => discrete (q i) hN

/-- Each mb-bit block has the claimed uniform weight. -/
theorem coin_probability (bits : Fin m → Fin b → Bool) :
    (coins m b).prob bits = 1/(2:ℝ)^(m*b) := by
  simp only [coins,independentSampleLaw,uniformCube,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Finset.prod_const,Finset.card_univ,
    div_pow,one_pow,← pow_mul,Nat.mul_comm]

/-- Probability of one complete grid record under the bit algorithm. -/
theorem atom (hN : 0 < N) (z : Fin m → Fin (N+1)) :
    (coins m b).expect (fun bits => if draw q bits = z then 1 else 0) =
      (samples q hN).prob z := by
  let hit (i : Fin m) (s : Fin b → Bool) : ℝ := if pick (q i) s = z i then 1 else 0
  have he (s) : (if draw q s = z then (1:ℝ) else 0) = ∏ i, hit i (s i) := by
    by_cases h : draw q s = z
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  rw [funext he,coins,independentSampleLaw_expect_prod _ hit]
  change _ = ∏ i, (discrete (q i) hN).prob (z i)
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := pick_expect (q i) hN (fun x => if x = z i then 1 else 0)
  conv_rhs at h =>
    unfold FinDist.expect
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact h

/-- The distributional identity for any subsequent bounded experiment. -/
theorem run (hN : 0 < N) (f : (Fin m → Fin (N+1)) → ℝ) :
    (coins m b).expect (fun s => f (draw q s)) = (samples q hN).expect f := by
  have hs (s) : f (draw q s) =
      ∑ z, f z * (if draw q s = z then (1:ℝ) else 0) := by simp
  rw [funext hs,Avg.collect (coins m b) Finset.univ
    (fun z s => f z * if draw q s = z then 1 else 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Avg.mul,atom q hN,mul_comm]

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
