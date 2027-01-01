/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sum
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Uniform
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Sector
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized distance embedding for all admissible shell counts

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n k : ℕ} {v w : JohnsonVertex n k} {i j : Fin (k+1)}

/-- Every actual subset belongs to one distance layer. -/
def cell (w v : JohnsonVertex n k) : Fin (k+1) :=
  ⟨exchangeDistance v w,Nat.lt_succ_of_le (distance_le _ _)⟩

/-- The multiplicity of each distance in the finite graph. -/
def size (w : JohnsonVertex n k) (i : Fin (k+1)) : ℝ := shellCount w i

/-- An explicit formula for every multiplicity, independent of the mark. -/
theorem multiplicity (w : JohnsonVertex n k) (i : Fin (k+1)) :
    size w i = (k.choose i:ℝ) * ((n-k).choose i : ℝ) := by
  rw [size,shellCount_eq_choose w i (Nat.le_of_lt_succ i.isLt),Nat.cast_mul]

/-- The zero-distance layer consists only of the marked point. -/
theorem marked (w v : JohnsonVertex n k) : cell w v = 0 ↔ v = w := by
  rw [Fin.ext_iff]
  exact zero_iff v w

/-- There is just one marked point. -/
theorem size_zero (w : JohnsonVertex n k) : size w 0 = 1 := by
  simp [multiplicity]

/-- For n at least twice k all the k+1 layers are nonempty. -/
theorem positive (hn : 2*k ≤ n) (w : JohnsonVertex n k) (i : Fin (k+1)) :
    0 < size w i :=
  Nat.cast_pos.mpr (shellCount_pos w i (by omega) (by omega))

/-- The linear embedding in the physical state space. -/
def lift (w : JohnsonVertex n k) := colors (cell w) (size w)

/-- Every coordinate is divided by the square root of its own multiplicity. -/
theorem apply_lift (w v : JohnsonVertex n k) (x : EuclideanSpace ℂ (Fin (k+1))) :
    lift w x v = (Real.sqrt (size w (cell w v)):ℂ)⁻¹ * x (cell w v) := rfl

/-- Summation of real weights over the finite distance index. -/
theorem group (w : JohnsonVertex n k) (g : Fin (k+1) → ℝ) :
    ∑ v : JohnsonVertex n k, g (cell w v) = ∑ i : Fin (k+1), size w i * g i := by
  let f : ℕ → ℝ := fun d => if h : d < k+1 then g ⟨d,h⟩ else 0
  refine Eq.trans ?_ ((sum_shells w f).trans ?_)
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f, Nat.lt_succ_of_le (distance_le v w),dite_true,cell]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : f i = g i := by simp only [f,i.isLt,dite_true,Fin.eta]
  rw [hf]
  rfl

/-- The normalized embedding preserves the full complex norm. -/
theorem norm_lift (hn : 2*k ≤ n) (w : JohnsonVertex n k)
    (x : EuclideanSpace ℂ (Fin (k+1))) : ‖lift w x‖ = ‖x‖ := by
  have h : ‖lift w x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine (group w (fun i => ‖(Real.sqrt (size w i):ℂ)⁻¹ * x i‖^2)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := positive hn w i
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le,
      ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The embedded basis column is the shell state used by the existing real model. -/
theorem column (w : JohnsonVertex n k) (i : Fin (k+1)) :
    lift w (ket i) = profile w (fun r => if r = i then (Real.sqrt (size w i))⁻¹ else 0) := by
  ext v
  rw [apply_lift,ket_at]
  change _ = ((if (cell w v).val = i then (Real.sqrt (size w i))⁻¹ else 0 : ℝ):ℂ)
  by_cases h : cell w v = i
  · simp [h]
  simp [h,Fin.val_inj]

/-- Exact expansion of the uniform state in the distance basis. -/
theorem uniform (hn : 2*k ≤ n) (w : JohnsonVertex n k) :
    lift w (groupedInput (size w) (ρ (n.choose k))) = start n k :=
  initial (cell w) (positive hn w) start_at

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
