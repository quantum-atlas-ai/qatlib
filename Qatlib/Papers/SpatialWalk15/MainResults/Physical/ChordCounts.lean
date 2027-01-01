/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChordImages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite labelled counts for a defective tree neighborhood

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}


omit [Fintype V] [DecidableEq V] in
/-- Regularity gives a deterministic bound on the size of every ball. -/
theorem UniformDegree.cap (hg : UniformDegree G k) : Capped G k :=
  fun i => (hg i).le

/-- At most this many vertices are too close for the second edge. -/
def guardSize (k R : ℕ) := (1+(k:ℝ))^(R+2)

/-- Uniform bound on the number of output records per graph. -/
def recordSize (k R : ℕ) := ((1+(k:ℝ))^R)^2*(k:ℝ)^2

omit [DecidableEq V] in
/-- Bound the number of ways to encode the chord by its two
former endpoints and their two new neighbors. -/
theorem marker_count (hg : UniformDegree G k) (i : V) (R : ℕ) :
    ((markers G i R).card:ℝ) ≤ recordSize k R := by
  have hn (x : V) : (G.neighborFinset x).card = k := by
    exact_mod_cast ((neighbor_count G x).trans (hg x))
  rw [markers,Finset.card_sigma]
  simp only [Finset.card_product,hn,Finset.sum_const,smul_eq_mul,Nat.cast_mul]
  rw [recordSize,← sq,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hg.cap.ball_card i R) _)
    (sq_nonneg _)

/-- Total possible encodings of a switch at this root. -/
theorem image_count (k : ℕ) (i : V) (R : ℕ) :
    ((images k i R).card:ℝ) ≤ (family V k).card*recordSize k R := by
  rw [images,Finset.card_sigma,Nat.cast_sum]
  refine (Finset.sum_le_sum fun _ h => marker_count (in_family.mp h) i R).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

/-- Labelled samples with a chord visible from i. -/
def defective (k : ℕ) (i : V) (R : ℕ) := (family V k).filter fun G => chord G i R

/-- Many choices of a distant vertex are available at every bad root. -/
theorem source_count (k : ℕ) (i : V) (R : ℕ) :
    ((defective k i R).card:ℝ)*(Fintype.card V-guardSize k R) ≤ (sources k i R).card := by
  have he (G : SimpleGraph V) (hg : G ∈ defective k i R) :
      (Fintype.card V:ℝ)-guardSize k R ≤ (((Forest.ball G i (R+2))ᶜ).card:ℝ) := by
    have ht := (in_family.mp (Finset.mem_filter.mp hg).1).cap.ball_card i (R+2)
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)]
    exact sub_le_sub_left ht _
  have hs := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  rw [sources,Finset.card_sigma,Nat.cast_sum]
  exact hs

/-- A direct switch bound at each root under labelled uniform counting. -/
theorem defective_bound (hk : 0 < k) (i : V) (R : ℕ) :
    ((defective k i R).card:ℝ)*(Fintype.card V-guardSize k R) ≤
      (family V k).card*recordSize k R :=
  (source_count _ _ _).trans ((Nat.cast_le.mpr (injection hk i R)).trans (image_count _ _ _))

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
