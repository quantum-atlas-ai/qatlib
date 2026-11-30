/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Smallest positive eigenvalue of a tensor sum

[ChildsLiuOstrander2021], [fixed preprint](https://arxiv.org/pdf/2002.07868v2),
Lemma 3 behind Eq. (3.28). The magnitude of each nonpositive Laplacian
eigenvalue becomes a nonnegative coordinate of the tensor-sum spectrum.
A positive sum contains a positive coordinate. A mode supported in one
coordinate attains the one-dimensional positive gap.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.QuantumPDE20

variable {K : Type*}

/-- Eigenvalue magnitude of a coordinatewise tensor sum in its tensor eigenbasis. -/
noncomputable def tensorModeMagnitude {d : ℕ} (eig : K → ℝ) (mode : Fin d → K) : ℝ :=
  ∑ i, eig (mode i)

/-- Any positive tensor-mode magnitude has at least the one-dimensional positive gap. -/
theorem tensor_mode_gap {d : ℕ} (eig : K → ℝ) (δ : ℝ)
    (h0 : ∀ k, 0 ≤ eig k) (hgap : ∀ k, 0 < eig k → δ ≤ eig k)
    (mode : Fin d → K) (hmode : 0 < tensorModeMagnitude eig mode) :
    δ ≤ tensorModeMagnitude eig mode := by
  have hindex : ∃ i : Fin d, 0 < eig (mode i) := by
    by_contra! hbad
    have hz : ∀ i : Fin d, eig (mode i) = 0 :=
      fun i => le_antisymm (hbad i) (h0 _)
    simp [tensorModeMagnitude, hz] at hmode
  obtain ⟨i, hi⟩ := hindex
  exact (hgap _ hi).trans (Finset.single_le_sum (fun j _ => h0 (mode j)) (Finset.mem_univ i))

/-- A zero mode in every other coordinate preserves the one-dimensional gap. -/
theorem tensor_mode_gap_attained {d : ℕ} (eig : K → ℝ) (δ : ℝ) (zeroMode gapMode : K)
    (hz : eig zeroMode = 0) (hg : eig gapMode = δ) (i : Fin d) :
    ∃ mode : Fin d → K, tensorModeMagnitude eig mode = δ := by
  refine ⟨fun j => if j = i then gapMode else zeroMode, ?_⟩
  simp [tensorModeMagnitude, apply_ite eig, hz, hg]

/-- Coordinate maxima give the scaled condition bound on every positive tensor mode. -/
theorem tensor_mode_condition_bound {d : ℕ} (eig : K → ℝ) (δ M : ℝ)
    (hδ : 0 < δ) (h0 : ∀ k, 0 ≤ eig k) (hgap : ∀ k, 0 < eig k → δ ≤ eig k)
    (hM : ∀ k, eig k ≤ M) (v w : Fin d → K) (hw : 0 < tensorModeMagnitude eig w) :
    tensorModeMagnitude eig v / tensorModeMagnitude eig w ≤ d * M / δ := by
  have hnum : tensorModeMagnitude eig v ≤ d * M := by
    calc
      _ ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun i _ => hM (v i)
      _ = _ := by simp [nsmul_eq_mul]
  have hnonneg : 0 ≤ tensorModeMagnitude eig v := Finset.sum_nonneg fun i _ => h0 (v i)
  exact (div_le_div_of_nonneg_left hnonneg hδ (tensor_mode_gap eig δ h0 hgap w hw)).trans
    (div_le_div_of_nonneg_right hnum hδ.le)

end Qatlib.Papers.QuantumPDE20
