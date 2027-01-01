/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicBounds
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both directions of the finite ground equation

The first row controls forward growth when the driver is significant.
In the tail of large weights we instead use the next row to control
the backward coupling, including the boundary at weight n.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent Finset
variable {n w q : ℕ} {s E : ℝ} {x : Fin (n+1) → ℝ}

/-- The coupling adjacent to a valid weight is positive before the
endpoint and bounded above by n times the field. -/
theorem edge_scale (hn : 4 ≤ n) (hs : s < 1) (hw : w < n) :
    0 < hopping n w s ∧ hopping n w s ≤ field n s*n := by
  have hp := (field_lower hn hs).1.trans_le (field_lower hn hs).2
  have he := edge_range hw
  change 0 < field n s*(1/2*edge n w) ∧ _
  have hh := zero_lt_one.trans_le he.1
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (by linarith [he.2]) hp.le⟩

/-- Signed entries of the Hamiltonian on adjacent layers. -/
theorem adjacent (q : ℕ) (s : ℝ) (i : Fin n) :
    -(symH q n s i.castSucc i.succ) = hopping n i.val s := by
  have hh : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  rw [symH,spinH0,unitDriver,spin_split,symHP,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.smul_apply,one_apply_ne hh,diagonal_apply_ne _ hh]
  simp [upper,hopping,mul_assoc,show i.val+1+1 ≠ i.val by omega]

/-- The symmetric interpolation is stoquastic through the endpoint. -/
theorem symmetric_off (q n : ℕ) (hs : s ≤ 1) : OffNonpos (symH q n s) := by
  intro i j hij
  rw [symH,spinH0,symHP,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.smul_apply,diagonal_apply_ne _ hij,smul_zero,add_zero,
    smul_eq_mul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (driver_off n i j hij))

/-- A uniform lower estimate for the possible eigenvalue of a
normalized ground state, in the field units of the current point. -/
theorem energy_lower (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hx : Ground (symH q n s) x) : -(field n s*n/2) ≤ mean x (symH q n s) := by
  have hh : mean x (spinSx n) ≤ n := by
    apply (Tracking.spin_bound x).trans
    have hu (i : Fin (n+1)) : Tracking.radius n i.val ≤ 1 := by
      have ht : 1/(n:ℝ) ≤ 1/4 := by gcongr; exact_mod_cast hn
      apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one,by linarith [sq_nonneg (Tracking.position n i.val-1/2)]⟩
    calc
      _ ≤ ∑ i, (x i)^2*n := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hu i)) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hx.1,one_mul]
  have hp : 0 ≤ mean x (symHP q n) := by
    rw [symHP,mean_diag]
    exact sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _)
      ((show 0 ≤ (n:ℝ)^2*i.val/24 by positivity).trans
        (cubic_lower hn hq (Nat.le_of_lt_succ i.isLt))))
  have ho : mean x 1 = 1 := by simpa only [mean,one_mulVec,← sq] using hx.1
  rw [symH,spinH0,unitDriver,sub_eq_add_neg _ (spinSx n),← neg_one_smul ℝ (spinSx n),
    mean_add,mean_smul,mean_smul,mean_smul,mean_add,mean_smul,mean_smul,ho,
    ← mul_assoc (1-s)]
  have hf := (field_lower hn hs.2).1.trans_le (field_lower hn hs.2).2
  unfold field at *
  linarith only [mul_nonneg hs.1 hp,mul_le_mul_of_nonneg_left hh hf.le]

private theorem kinetic_row (he : symH q n s *ᵥ x = E • x) (i : Fin (n+1)) :
    (onsite q n i.val s-E)*x i = field n s*(spinSx n *ᵥ x) i := by
  have h := congrFun he i
  simp only [symH,spinH0,unitDriver,symHP,add_mulVec,smul_mulVec,sub_mulVec,
    one_mulVec,mulVec_diagonal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
  unfold onsite field
  linarith only [h]

private theorem previous (x : Fin (n+1) → ℝ) (i : Fin n) :
    ((upper n)ᵀ *ᵥ x) i.succ = 1/2 * edge n i.val*x i.castSucc := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [upper]
  · intro j _ hj
    have hh : j.val+1 ≠ i.succ.val := fun h => hj (Fin.ext (by simpa using h))
    simp only [transpose_apply,upper,of_apply,ite_eq_right hh,zero_mul]

/-- The forward term is at most the diagonal excess times the
amplitude at the present site. -/
theorem forward_row (hn : 4 ≤ n) (hs : s < 1) (hx : ∀ i, 0 < x i)
    (he : symH q n s *ᵥ x = E • x) (i : Fin n) :
    hopping n i.val s*x i.succ ≤ (onsite q n i.val s-E)*x i.castSucc := by
  have hp := (field_lower hn hs).1.trans_le (field_lower hn hs).2
  rw [← Fin.val_castSucc i,kinetic_row he,spin_split,add_mulVec,Pi.add_apply]
  have hh : (upper n *ᵥ x) i.castSucc = 1/2*edge n i.val*x i.succ := by
    rw [upper_apply,dite_eq_left (show i.castSucc.val < n from i.isLt)]
    rfl
  have hl : 0 ≤ ((upper n)ᵀ *ᵥ x) i.castSucc := by
    unfold mulVec dotProduct
    apply sum_nonneg
    intro j _
    have hu := hx j
    simp only [transpose_apply,upper,of_apply,edge]
    split <;> positivity
  rw [hh,Fin.val_castSucc,hopping,mul_assoc _ _ (x i.succ)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) hp.le

/-- If the next step already decreases, its contribution in this row
is at most n times the field times the current amplitude. The condition
is vacuous at the last layer. -/
theorem backward_row (hn : 4 ≤ n) (hs : s < 1) (hx : ∀ i, 0 < x i)
    (he : symH q n s *ᵥ x = E • x) (i : Fin n)
    (hh : ∀ j : Fin n, j.val = i.val+1 → x j.succ ≤ x j.castSucc) :
    (onsite q n i.succ.val s-E)*x i.succ ≤
      hopping n i.val s*x i.castSucc + field n s*n*x i.succ := by
  have hp := (field_lower hn hs).1.trans_le (field_lower hn hs).2
  have hu : (upper n *ᵥ x) i.succ ≤ (n:ℝ)*x i.succ := by
    rw [upper_apply]
    split
    · rename_i h
      let j : Fin n := ⟨i.succ.val,h⟩
      have hg : 1/2*edge n j.val ≤ (n:ℝ) := by linarith [(edge_range h).2]
      exact mul_le_mul hg (hh j rfl) (hx _).le (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (hx _).le
  rw [kinetic_row he,spin_split,add_mulVec,Pi.add_apply,previous,hopping]
  unfold field at *
  linarith only [mul_le_mul_of_nonneg_left hu hp.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
