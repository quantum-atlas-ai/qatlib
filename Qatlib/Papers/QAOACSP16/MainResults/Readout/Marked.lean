/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Drive
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging a marked monomial

One predicate parameter controls both the measured coefficient
and the term selected for evolution at that clause. This parameter
is averaged jointly. Independence is used only across different
constraints.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Drive

variable {V P : Type} [Fintype P] {m : ℕ} (A : Drive V P m)
variable (u : Fin m) (b : P → ℝ) (γ : ℝ)

/-- Marked phase response, including the readout coefficient. -/
def marked (x : V → Bool) :=
  mean (A.law u) fun p => (b p : ℂ) * A.turn u γ x p

/-- The unmarked responses can be summed independently. -/
def cloud (I : Finset (Fin m)) (x : V → Bool) :=
  ∏ i ∈ I, mean (A.law i) (A.turn i γ x)

variable [DecidableEq P]

private theorem single_out (I : Finset (Fin m)) (x : V → Bool)
    (hb : (A.law u).expect b = 0) :
    mean A.samples (fun ω => (b (ω u) : ℂ) * ∏ i ∈ I, A.turn i γ x (ω i)) =
      (if u ∈ I then A.marked u b γ x else 0) * A.cloud γ (I.erase u) x := by
  let f (i : Fin m) (p : P) :=
    (if i = u then (b p : ℂ) else 1) * (if i ∈ I then A.turn i γ x p else 1)
  have he (ω : Fin m → P) :
      (b (ω u) : ℂ) * ∏ i ∈ I, A.turn i γ x (ω i) = ∏ i, f i (ω i) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      ← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [he]
  rw [samples,mean_product A.law f,← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
  congr 1
  · by_cases hu : u ∈ I
    · simp [f,hu,marked]
    · simp only [f,hu,ite_false,ite_true,mul_one,mean_real,hb,Complex.ofReal_zero]
  · have hset : I.erase u = (Finset.univ.erase u).filter (· ∈ I) := by
      ext i
      simp [Finset.mem_erase]
    rw [cloud,hset,Finset.prod_filter]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hn := (Finset.mem_erase.mp hi).1
    by_cases h : i ∈ I
    · simp [f,hn,h]
    · simp [f,hn,h,mean_const]

variable [Fintype V] [DecidableEq V]

/-- Averaged contribution of a single flip subset before including
the real sine and cosine factors from the mixer. -/
def branch (S F : Finset V) :=
  mean A.samples fun ω => (b (ω u) : ℂ) * term (A.cost ω) γ S F

/-- Exact product identity at one chosen set of Y positions.
When the marked term is unchanged the entire contribution vanishes. -/
theorem branch_eq (hb : (A.law u).expect b = 0) (S F : Finset V) :
    A.branch u b γ S F = mean uniformCube (fun x =>
      (charFun S x : ℂ) * ((if u ∈ A.crossed F then A.marked u b γ x else 0) *
      A.cloud γ (A.rest u F) x)) := by
  let f (ω : Fin m → P) (x : V → Bool) := (charFun S x : ℂ) *
    ((b (ω u) : ℂ) * ∏ i ∈ A.crossed F, A.turn i γ x (ω i))
  have h : A.branch u b γ S F = mean A.samples (fun ω => mean uniformCube (f ω)) := by
    unfold branch term
    congr 1
    funext ω
    rw [← mean_mul]
    congr 1
    funext x
    rw [phase]
    unfold f
    ring
  rw [h,mean_comm]
  congr 1
  funext x
  unfold f
  rw [mean_mul,single_out A u b γ _ x hb]
  rfl

/-- Averaged measured contribution of b times the monomial on S. -/
def contribution (S : Finset V) (β : ℝ) :=
  A.samples.expect fun ω => b (ω u) * born (A.cost ω) β γ (charFun S)

/-- Sum all the flip subsets to recover the true expectation. -/
theorem contribution_eq (S : Finset V) (β : ℝ) :
    (A.contribution u b γ S β : ℂ) =
      ∑ F ∈ S.powerset, weight β S F * A.branch u b γ S F := by
  rw [contribution,← mean_real]
  simp only [Complex.ofReal_mul,expansion,Finset.mul_sum]
  rw [mean_sum _ _ (fun F ω => (b (ω u) : ℂ) *
    (weight β S F * term (A.cost ω) γ S F))]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [branch,← mean_mul]
  exact congrArg (mean A.samples) (funext fun ω => mul_left_comm _ _ _)

end Drive

end Qatlib.Papers.QAOACSP16.MainResults.Readout
