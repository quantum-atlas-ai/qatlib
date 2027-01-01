/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy

@[expose] public section

/-!
# Uniqueness for the actual spectral branch

The data entering the original expansion interface need agree with the
Hamiltonian and its full spectral projection only. The order-by-order
uniqueness assertion from [ElgartHagedorn2012SwitchAdiab, Section II] then
identifies the entire sequence.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Hierarchy Finset

/-- Every solution of (II.2a,b) with the same Hamiltonian H and leading projection
P equals the constructed sequence, even without an a priori regularity bound on its terms. -/
theorem unique (D : ExpansionModel.ExpansionData (E →L[ℂ] E))
    (hH : D.H = A.H) (hP : D.P = A.P) (h : D.SolvesHierarchy) :
    D.B = A.B := by
  have h0 : D.B 0 = A.P := h.1.trans hP
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [h0, A.B_zero]
    | succ n =>
      funext s
      let X := D.B (n + 1) s
      have hc : A.H s * X - X * A.H s = Complex.I • deriv (A.B n) s := by
        have hder := (h.2.1 n s).deriv
        rw [hH, ih n (by omega)] at hder
        rw [hder, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      have hi : interiorSum (fun j => D.B j s) n = interiorSum (fun j => A.B j s) n := by
        unfold interiorSum
        refine sum_congr rfl fun i hi => ?_
        have ht := mem_range.mp hi
        dsimp only
        rw [ih (i + 1) (by omega), ih (n - i) (by omega)]
      have he : X - A.P s * X - X * A.P s = interiorSum (fun j => A.B j s) n := by
        have ht := h.2.2 (n + 1) s
        rw [Hierarchy.split (fun j => D.B j s) n, h0, hi] at ht
        change X = _ + A.P s * X + X * A.P s at ht
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        exact ht.trans (by abel)
      have ht : correction (A.P s) (A.R s) (X - A.P s * X - X * A.P s)
          (A.H s * X - X * A.H s) = X := (A.isolated s).recover_operator X
      rw [hc, he, ← A.B_succ] at ht
      exact ht.symm

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
