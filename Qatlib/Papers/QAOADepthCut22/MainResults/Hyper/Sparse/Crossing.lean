/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Gauge
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Tests
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A path of prefix gauge changes forces an overlap crossing

All comparisons use one fixed pair of assignments, transporting only
the second assignment as its signs change. One step changes the signed
overlap numerator by at most two.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {n : ℕ} {a b : ℝ}

/-- Prefix of the fixed ordering of the vertices. -/
def initial (j : ℕ) (v : Fin n) : Bool := decide (v.val < j)

/-- Unnormalized signed overlap after the indicated prefix is flipped. -/
def drift (x y : Fin n → Bool) (j : ℕ) :=
  ∑ v, spin (x v) * spin (transform (initial j) y v)

/-- Flipping every spin reverses the signed overlap. -/
theorem drift_end (x y : Fin n → Bool) : drift x y n = -drift x y 0 := by
  unfold drift
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [transform,initial,i.isLt,spin_not]

/-- Each prefix update changes a single sign and costs at most two. -/
theorem drift_step (x y : Fin n → Bool) (j : ℕ) (hj : j < n) :
    |drift x y (j+1) - drift x y j| ≤ 2 := by
  unfold drift
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
  · let i : Fin n := ⟨j,hj⟩
    change |spin (x i) * spin (transform (initial (j+1)) y i) -
      spin (x i) * spin (transform (initial j) y i)| ≤ 2
    cases hx : x i <;> cases hy : transform (initial (j+1)) y i <;>
      cases hz : transform (initial j) y i <;> norm_num [spin]
  · intro v _ hv
    have hne : v.val ≠ j := fun he => hv (Fin.ext he)
    have h : initial (j+1) v = initial j v := by
      simp only [initial,decide_eq_decide]
      omega
    simp only [transform,h,sub_self]
  · simp

/-- The signed path cannot go from strictly above b to its negative
while missing the closed forbidden interval in absolute value. -/
private theorem no_positive (ha : 0 < a) (hn : 0 < (n:ℝ)) (hs : 2 ≤ (b-a)*n)
    (f : ℕ → ℝ) (he : f n = -f 0)
    (step : ∀ j < n, |f (j+1) - f j| ≤ 2)
    (skip : ∀ j ≤ n, |f j| / n ∉ Set.Icc a b) : f 0 ≤ a*n := by
  by_contra! h
  have ht (j) (hj : j ≤ n) : a*(n:ℝ) < f j → b*n < f j := by
    intro hj'
    by_contra! hb
    apply skip j hj
    rw [abs_of_pos (lt_trans (mul_pos ha hn) hj')]
    exact Set.mem_Icc.mpr ⟨(le_div_iff₀ hn).mpr hj'.le,(div_le_iff₀ hn).mpr hb⟩
  have hl (j) (hj : j ≤ n) : b*(n:ℝ) < f j := by
    induction j with
    | zero => exact ht 0 hj h
    | succ j ih =>
      apply ht _ hj
      have hb := (abs_le.mp (step j hj)).1
      linarith only [hs,hb,ih (by omega)]
  linarith only [he,h,hl n le_rfl,hs,mul_pos ha hn]

/-- Missing the overlap interval along all n+1 gauge choices forces
low initial overlap. -/
theorem crossing (ha : 0 < a) (hn : 0 < n) (hs : 2 ≤ (b-a)*n)
    (x y : Fin n → Bool)
    (h : ∀ j ≤ n, overlap x (transform (initial j) y) ∉ Set.Icc a b) :
    overlap x y ≤ a := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hr (j) (hj : j ≤ n) : |drift x y j| / n ∉ Set.Icc a b := by
    simpa only [overlap,Fintype.card_fin,drift] using h j hj
  have h₁ := no_positive ha hn' hs (drift x y) (drift_end x y) (drift_step x y) hr
  have h₂ := no_positive ha hn' hs (fun j => -drift x y j)
    (by rw [drift_end]) (fun j hj => by
      rw [neg_sub_neg,abs_sub_comm];exact drift_step x y j hj)
    (fun j hj => by rw [abs_neg];exact hr j hj)
  rw [overlap,Fintype.card_fin,div_le_iff₀ hn']
  have h₀ : (∑ v, spin (x v) * spin (y v)) = drift x y 0 := by
    simp [drift,transform,initial]
  rw [h₀]
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
