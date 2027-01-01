/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Capacity
public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Pulse

@[expose] public section

/-!
# Return probability of the full indicator reflection on retained records
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PurifierRank

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

set_option synthInstance.maxSize 4096

theorem probability (f : Table n) (s : SignCube (Fin n)) (k : Fin r) :
    mass (parallel r (load false f r)) (accepts false) (pulse s k) = base false r ^ (r-1) := by
  have hr : 0 < r := Nat.zero_lt_of_lt k.isLt
  rw [mass,Finset.sum_eq_single (input s k)]
  · rw [ite_eq_left (selected _ _),parallel,Matrix.of_apply,norm_prod,← Finset.prod_pow,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have he (i : Fin r) (hi : i ∈ Finset.univ.erase k) :
        ‖load false f r (pulse s k i) (input s k i)‖^2 = base false r := by
      rw [input,pulse,ite_eq_right (Finset.mem_erase.mp hi).1]
      exact zero_entry false f r
    rw [Finset.prod_congr rfl he,Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin,
      input,pulse,ite_eq_left rfl,active f s hr,one_mul]
  · intro y _ hy
    split
    next ha => rw [vanishing f s k y ha hy]; simp
    next => rfl
  · simp

theorem vacuum (hr : 2 ≤ r) :
    1/4 ≤ base false r ^ (r-1) ∧ base false r ^ (r-1) ≤ 7/8 := by
  have hn : 0 < r := by omega
  have ht := step_nonneg r
  have hp : 0 < 1+step r/2 := by positivity
  have hu : base false r ≤ 1 := (div_le_one hp).mpr (by linarith only [ht])
  refine ⟨(base_bound false hn).trans
    (pow_le_pow_of_le_one (base_pos false r).le hu (Nat.sub_le _ _)),?_⟩
  have hcount : (r:ℝ) ≤ 2*((r-1:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  have hm := mul_le_mul_of_nonneg_right hcount ht
  rw [accumulated hn] at hm
  have hb := one_add_mul_le_pow (a:=step r/2) (by linarith only [ht]) (r-1)
  rw [base,ite_eq_right (by decide),div_pow,one_pow,div_le_iff₀ (pow_pos hp _)]
  linarith only [hb,hm,Real.log_two_gt_d9]

/-- In the uncompressed register the single-jump probe has
probability at most nine sixteenths of returning unchanged. -/
theorem low_return (f : Table n) (s : SignCube (Fin n)) (k : Fin r) (hr : 2 ≤ r) :
    ‖mirror false f r (pulse s k) (pulse s k)‖^2 ≤ 9/16 := by
  rw [mirror,return_probability _ _
    (parallel_unitary (load_unitary false f r) _),probability]
  obtain ⟨ha,hb⟩ := vacuum hr
  rw [← sq_abs]
  have he : |1 - 2 * base false r ^ (r-1)| ≤ 3/4 :=
    abs_le.mpr ⟨by linarith only [hb],by linarith only [ha]⟩
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq (by norm_num)

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
