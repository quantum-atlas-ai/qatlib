/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.SkewAverages
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating a Cayley derivative on a dense difference range
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Cayley
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}


/-- On a difference vector the velocity error consists of
two unitary averages. -/
theorem slope_apply (G : Gate H₁) (hn : 0 < n) (u : H₁) :
    slope G n (u - G u) =
      average G.symm n u + average G n (G u) - (u+G u) := by
  rw [slope,smul_apply,sum_apply,Complex.coe_smul,average_apply,average_apply]
  simp only [oddSum_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,smul_sub,smul_add]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,inv_mul_cancel₀ (show (n:ℝ) ≠ 0 by positivity),one_smul]

/-- The limiting derivative on Ran(I−G) is given explicitly
by the negative sum vector. -/
theorem slope_limit (h : DenseRange (fun u : H₁ => u - G u)) (u : H₁) :
    Tendsto (fun n => slope G n (u - G u)) atTop (𝓝 (-(u+G u))) := by
  have hh := ((average_limit (dense_reverse h) u).add (average_limit h (G u))).sub
    (tendsto_const_nhds (x := u+G u))
  rw [zero_add,zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (slope_apply G hn u).symm

variable [CompleteSpace H₁]

/-- Bounded skew exponentials giving a convergent family of
auxiliary groups. -/
def approximant (G : Gate H₁) (n : ℕ) : Flow H₁ :=
  boundedFlow (slope_skew G n)

/-- A velocity commutes with every approximating group. -/
theorem compatible (G : Gate H₁) (u : H₁) (n m : ℕ) (t : ℝ) :
    (approximant G m).gen ((approximant G n).act t u) =
      (approximant G n).act t ((approximant G m).gen u) := by
  have hi : Commute (slope G m) (t • slope G n) := (slope_pair G m n).smul_right t
  exact DFunLike.congr_fun hi.exp_right.eq u

/-- Strong Cauchy convergence first on the difference range,
then everywhere by density and the isometry property. -/
theorem cauchy (h : DenseRange (fun u : H₁ => u - G u)) (t : ℝ) (v : H₁) :
    CauchySeq (fun n => (approximant G n).act t v) := by
  refine cauchy_dense h (fun u s => ?_) t v
  exact cauchy_at _ _ (compatible G _) (slope_limit h u).cauchySeq s

/-- A unitary group with the specified Cayley derivative on
the whole difference range. -/
def Generates (G : Gate H₁) (U : ℝ → Gate H₁) :=
  (∀ v, U 0 v = v) ∧ (∀ s t v, U (s+t) v = U s (U t v)) ∧
  ∀ u, HasDerivAt (fun t => U t (u-G u)) (-(u+G u)) 0

/-- Existence of a genuine group for each dense Cayley
difference range. This uses only bounded exponentials and
strong convergence of the unitary averages. -/
theorem generated (h : DenseRange (fun u : H₁ => u - G u)) :
    ∃ U, Generates G U := by
  obtain ⟨U,hu,h₀,ha⟩ := group_limit (cauchy h)
  exact ⟨U,h₀,ha,fun u =>
    limit_derivative (compatible G _) (slope_limit h u) (fun t => hu t _) (h₀ _)⟩

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
