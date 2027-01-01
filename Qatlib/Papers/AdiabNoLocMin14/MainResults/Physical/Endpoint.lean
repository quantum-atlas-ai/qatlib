/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakPath
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LateEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground energy and gap of the terminal diagonal matrix

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


/-- A lower separation from a designated minimum, with the scale explicit. -/
def AtLeast (W : V → ℝ) (x : V) (d : ℝ) :=
  ∀ y, y ≠ x → W x+d ≤ W y

omit [Fintype V] [DecidableEq V] in
/-- A positive separation singles out the minimum. -/
theorem minimal (hd : 0 ≤ d) (h : AtLeast W x d) (y : V) : W x ≤ W y := by
  by_cases hy : y = x
  · exact hy ▸ le_rfl
  linarith [h y hy]

omit [DecidableEq V] in
/-- The separation of the two least costs never exceeds their total range. -/
theorem lower_width [Nontrivial V] (h : AtLeast W x d) : d ≤ width W := by
  obtain ⟨y,hy⟩ := exists_ne x
  linarith [h y hy,inside_width W y x]

/-- At the endpoint every computational vector is an eigenvector with its site cost. -/
theorem diagonal_mode (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (x : V) :
    pathOp G W 1 *ᵥ Pi.single x 1 = W x • Pi.single x 1 := by
  funext i
  by_cases hi : i = x
  · subst i
    simp [pathOp,mulVec_diagonal]
  simp [pathOp,mulVec_diagonal,hi]

/-- The last lowest level is the designated minimum value. -/
theorem final_energy [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 ≤ d)
    (h : AtLeast W x d) : low (path_real G W 1) = W x := by
  let hr := path_real G W 1
  let u := ground hr
  refine le_antisymm (by simpa using path_trial G W 1 x) ?_
  have he : qform (pathOp G W 1) u = low hr := by
    rw [qform_of_eigenvector _ _ _ (ground_eq hr),ground_unit,mul_one]
  have hu : u ⬝ᵥ u = 1 := ground_unit _
  have hz : W x*(u ⬝ᵥ u) ≤ qform (pathOp G W 1) u := by
    rw [path_form,dotProduct,Finset.mul_sum,sub_self,zero_mul,zero_add,one_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (minimal hd h i) (sq_nonneg _)
  rwa [he,hu,mul_one] at hz

/-- The terminal gap is exactly the specified cost separation when that value occurs. -/
theorem final_gap [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < d) (hx : AtLeast W x d) (hy : W y = W x+d) : pathGap G W 1 = d := by
  have hlo := final_energy G hd.le hx
  have ht := late_bound (d := d) (x := x) (W := W) G
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) hx
  refine le_antisymm ?_ (by simpa using ht)
  let h := path_real G W 1
  have hev := ground_eq h
  have h1 := congrFun hev y
  have hz : ground h y = 0 := by
    rw [Pi.smul_apply,smul_eq_mul,show low h = W x from hlo] at h1
    have hf (u : V → ℝ) : (pathOp G W 1 *ᵥ u) y = W y*u y := by
      simp [pathOp,mulVec_diagonal]
    rw [hf,hy,add_mul] at h1
    exact (mul_eq_zero.mp (show d*ground h y = 0 by linarith)).resolve_left hd.ne'
  have he := penalty h (Pi.single y 1)
  rw [qform_of_eigenvector _ _ _ (diagonal_mode G W y),single_dotProduct,
    single_dotProduct,Pi.single_eq_same,hz,one_mul,one_mul,zero_pow
    (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,mul_one,mul_one] at he
  change second h - low h ≤ _
  rw [show low h = W x from hlo]
  linarith

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
