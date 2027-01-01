/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The final two rows, including the sole exterior coupling
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- Coupling within the terminal pair at full transverse field. -/
def joint (n : ℕ) := hopping n (n-1) 0

/-- Coupling from n−2 to n−1 at full transverse field. -/
def feed (n : ℕ) := hopping n (n-2) 0

/-- Both coefficients are polynomially bounded, while the internal one
is bounded away from zero in the unscaled matrix. -/
theorem joint_bounds (hn : 10000 ≤ n) :
    1/2 ≤ joint n ∧ joint n ≤ (n:ℝ)^3 ∧ 0 ≤ feed n ∧ feed n ≤ (n:ℝ)^3 := by
  have hw := width_range hn (by norm_num : (0:ℝ) ≤ 1)
  rw [sub_zero,one_mul] at hw
  have hf (w) (hb : w < n) :
      1/2 ≤ hopping n w 0 ∧ hopping n w 0 ≤ (n:ℝ)^3 := by
    have he := edge_range hb
    have hp : 0 ≤ width n 0 := by linarith only [hw.1]
    have hi : hopping n w 0 = width n 0*edge n w := by unfold width hopping; ring
    rw [hi]
    constructor
    · simpa only [mul_one] using mul_le_mul hw.1 he.1 zero_le_one hp
    · linarith only [mul_le_mul hw.2 he.2 (zero_le_one.trans he.1) (by positivity),
        (show 0 ≤ (n:ℝ)^3 by positivity)]
  exact ⟨(hf (n-1) (by omega)).1,(hf (n-1) (by omega)).2,
    hopping_nonneg _ _ (by norm_num),(hf (n-2) (by omega)).2⟩

private theorem diag_tied (hn : 10000 ≤ n) (hw : paired n w) (s : ℝ) :
    onsite 3 n w s+s*penalty n w = tied n s := by
  have h := paired_eq hn hw
  unfold site at h
  rw [tied,fieldCost,← h,onsite]
  ring

private theorem last_entry (hn : 10000 ≤ n) (s : ℝ) (j : Fin (n+1)) :
    well n s (Fin.last n) j =
      (if Fin.last n = j then tied n s else 0) -
      (if penult n = j then (1-s)*joint n else 0) := by
  have hf : ¬(Fin.last n).val+1=j.val := by simp; omega
  have hb : j.val+1=(Fin.last n).val ↔ penult n=j := by
    rw [Fin.ext_iff]
    simp only [Fin.val_last,penult]
    omega
  rw [well_eq,Matrix.add_apply,physical_entry,Matrix.smul_apply,Matrix.diagonal_apply,
    ite_eq_right hf]
  simp only [hb]
  by_cases h : Fin.last n=j
  · subst j
    have hp : penult n ≠ Fin.last n := by rw [Ne,Fin.ext_iff];simp [penult];omega
    simp only [ite_eq_right hp,sub_zero,smul_eq_mul,Fin.val_last]
    exact diag_tied hn (Or.inl rfl) s
  simp only [ite_eq_right h,smul_zero,add_zero,sub_zero]
  split
  · rename_i e
    subst j
    simp [penult,hopping,joint,mul_assoc]
  rfl

/-- Exact equation even at the degenerate endpoint. -/
theorem last_row (hn : 10000 ≤ n) (s : ℝ) (v : Sector n) :
    aux n s v (Fin.last n) = tied n s • v (Fin.last n) -
      ((1-s)*joint n) • v (penult n) := by
  rw [aux,component]
  simp only [last_entry hn,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_zero,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  simp only [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_sub,sub_mul]

private theorem penult_entry (hn : 10000 ≤ n) (s : ℝ) (j : Fin (n+1)) :
    well n s (penult n) j =
      (if penult n = j then tied n s else 0) -
      (if Fin.last n = j then (1-s)*joint n else 0) -
      (if bridge n = j then (1-s)*feed n else 0) := by
  have hf : (penult n).val+1=j.val ↔ Fin.last n=j := by
    rw [Fin.ext_iff]
    simp only [Fin.val_last,penult]
    omega
  have hb : j.val+1=(penult n).val ↔ bridge n=j := by
    rw [Fin.ext_iff]
    simp only [penult,bridge]
    omega
  have hl : hopping n (penult n).val s = (1-s)*joint n := by
    simp [penult,hopping,joint,mul_assoc]
  have hr : (if bridge n=j then hopping n j.val s else 0) =
      (if bridge n=j then (1-s)*feed n else 0) := by
    split
    · rename_i e
      subst j
      simp [bridge,hopping,feed,mul_assoc]
    rfl
  rw [well_eq,Matrix.add_apply,physical_entry,Matrix.smul_apply,Matrix.diagonal_apply]
  simp only [hf,hb,hr,hl,smul_eq_mul]
  by_cases h : penult n=j
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    have ht := diag_tied hn (show paired n (penult n).val from Or.inr rfl) s
    linarith only [ht]
  simp [h]

/-- The single forcing term entering the pair comes from n−2. -/
theorem penult_row (hn : 10000 ≤ n) (s : ℝ) (v : Sector n) :
    aux n s v (penult n) = tied n s • v (penult n) -
      ((1-s)*joint n) • v (Fin.last n) - ((1-s)*feed n) • v (bridge n) := by
  rw [aux,component]
  simp only [penult_entry hn,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_zero,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  simp only [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_sub,sub_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
