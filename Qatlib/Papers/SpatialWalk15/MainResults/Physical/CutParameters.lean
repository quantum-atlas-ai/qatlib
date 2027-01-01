/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parameters for rescaling the counting recurrence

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


/-- The index advances by one when two crossing edges are added. -/
def stage (j : ℕ) := (j+1)/2

/-- Number of comparison steps, just below 3s/2. -/
def trials (s : ℕ) := 149*s/100

/-- The relative size of the two sides enters through its square root. -/
def ratio (n s : ℕ) := Real.sqrt ((n:ℝ)/s-1)

/-- Parameters uniform over all cuts of one size and every graph
in the regular sample. -/
structure CutData (n k s : ℕ) : Prop where
  /-- Minimum eligible degree. -/
  degree : 3 ≤ k
  /-- Nontrivial side. -/
  positive : 0 < s
  /-- Use the smaller side. -/
  half : 2*s ≤ n
  /-- Room for the two excluded endpoint neighborhoods. -/
  room : 200*k^2 ≤ n

/-- The stage parametrizes both parities of the boundary count. -/
theorem advance (j : ℕ) : stage (j+2) = stage j+1 := by unfold stage; omega

/-- Uniform real upper bound on the number of trials. -/
theorem trials_le (s : ℕ) : (200:ℝ)*trials s ≤ 298*s := by
  exact_mod_cast (show 200*trials s ≤ 298*s by unfold trials; omega)

/-- Inequality of the two sides of the cut. -/
theorem CutData.ratio_one (h : CutData n k s) : 1 ≤ ratio n s := by
  have hp := h.positive
  have ht : (2:ℝ)*s ≤ n := by exact_mod_cast h.half
  rw [ratio,Real.one_le_sqrt,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith

/-- Exact conversion between vertex count and the square of the ratio. -/
theorem CutData.ratio_sq (h : CutData n k s) : (1+ratio n s^2)*(s:ℝ) = n := by
  have hp := h.positive
  have ht : (2:ℝ)*s ≤ n := by exact_mod_cast h.half
  have hh : 0 ≤ (n:ℝ)/s-1 := sub_nonneg.mpr
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
  rw [ratio,Real.sq_sqrt hh,add_sub_cancel,div_mul_cancel₀ _ (by positivity)]

/-- A lower bound on the number of available first edges. -/
theorem CutData.left (h : CutData n k s) (hl : stage j ≤ trials s) :
    2*(trials s-stage j) ≤ s*k-j := by
  have hk := Nat.mul_le_mul_left s h.degree
  unfold trials stage at *
  omega

/-- The same lower bound on the other side comes with the square
of the ratio, even after excluding both forbidden neighborhoods. -/
theorem CutData.right (h : CutData n k s) (hl : stage j ≤ trials s) :
    2*((trials s-stage j:ℕ):ℝ)*ratio n s^2 ≤ (((n-s)*k-j-2*k^2:ℕ):ℝ) := by
  have ht : (2:ℝ)*s ≤ n := by exact_mod_cast h.half
  have hm : (200:ℝ)*(k:ℝ)^2 ≤ n := by exact_mod_cast h.room
  have hd : (3:ℝ) ≤ k := by exact_mod_cast h.degree
  have hc : (j:ℝ) ≤ 2*stage j := by
    exact_mod_cast (show j ≤ 2*stage j by unfold stage; omega)
  have hx := h.ratio_sq
  have hh : 1 ≤ ratio n s^2 := one_le_pow₀ h.ratio_one
  have hg : (n:ℝ) - s ≥ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) s)]
  have hn : (n:ℝ) - s = ((n-s:ℕ):ℝ) :=
    (Nat.cast_sub (show s ≤ n by have := h.half; omega)).symm
  have hf : ((n:ℝ)-s)*k - j - 2*(k:ℝ)^2 ≤ (((n-s)*k-j-2*k^2:ℕ):ℝ) := by
    have hb : (n-s)*k ≤ (n-s)*k-j-2*k^2+j+2*k^2 := by omega
    have hu : (((n-s)*k:ℕ):ℝ) ≤ (((n-s)*k-j-2*k^2:ℕ):ℝ) + j + 2*(k:ℝ)^2 := by
      exact_mod_cast hb
    rw [Nat.cast_mul,← hn] at hu
    linarith
  refine le_trans ?_ hf
  rw [Nat.cast_sub hl]
  linarith [mul_le_mul_of_nonneg_right (trials_le s) (sq_nonneg (ratio n s)),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (stage j)),
    mul_le_mul_of_nonneg_left hd hg]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
