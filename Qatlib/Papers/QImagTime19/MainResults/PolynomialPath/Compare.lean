/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Occurrences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summed numerical error along a selected subtrajectory
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (retained)
open Qatlib.Papers.QImagTime19.MainResults.ClusterReadout (restrict)

variable {N m n h b L : ℕ} [NeZero m] {B : Finset (Fin m)} {H K : Fin m → Op N}
    {ψ : State (Bits N)} {τ δ β : ℝ}

def allowance (τ δ : ℝ) (t : ℕ) := Real.exp (2*t*|τ|) * t * (4*δ)

omit [NeZero m] in
theorem next_bound (hd : 0 ≤ δ) (τ : ℝ) (t : ℕ) :
    Real.exp (2*|τ|) * allowance τ δ t + 4*δ ≤ allowance τ δ (t+1) := by
  have hp : 1 ≤ Real.exp (2*↑(t+1:ℕ)*|τ|) := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (2*↑(t+1:ℕ)*|τ|) = Real.exp (2*|τ|) * Real.exp (2*t*|τ|) := by
    rw [←Real.exp_add,Nat.cast_succ]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_right hp hd
  unfold allowance
  rw [he,Nat.cast_succ]
  rw [he] at hh
  linarith only [hh]

omit [NeZero m] in
private theorem identity (h : ‖ψ‖ = 1) : normalize (act 1 ψ) = ψ := by
  rw [act_one,normalize,h]
  simp

theorem compare_path (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (hK : ∀ i, ‖filterOp (H i) τ - K i‖ ≤ δ) (hd : δ ≤ 1/4)
    (hδ : 0 ≤ δ) (hψ : ‖ψ‖ = 1) (B : Finset (Fin m)) (L : ℕ) :
    ‖trotterSeq (restrict H B) τ ψ L - path (selected K B) ψ L‖ ≤
      allowance τ δ (occurrences B L) := by
  have hu := valid hH ht hK hd B
  induction L with
  | zero => simp [trotterSeq,path,count_zero,allowance]
  | succ t ih =>
    have hx := trotterSeq_norm_eq_one (restrict H B) τ hψ t
    have hy := unit hu hψ t
    rw [trotterSeq,path,selected,count_next]
    change ‖imaginaryStep (restrict H B (index m t)) τ _ - _‖ ≤ _
    rw [ClusterReadout.restrict]
    by_cases hi : index m t ∈ B
    · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi]
      exact (compare (hH _) ht hx hy (hK _) hd).trans
        ((add_le_add_left (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) _).trans
          (next_bound hδ τ _))
    rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,Nat.add_zero,identity hy]
    have he : imaginaryStep (0 : Op N) τ (trotterSeq (restrict H B) τ ψ t) =
        trotterSeq (restrict H B) τ ψ t := by
      simpa [imaginaryStep] using identity hx
    rw [he]
    exact ih

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
