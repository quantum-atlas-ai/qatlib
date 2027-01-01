/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Measured
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Volumes
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance of the measured subset of clauses

Expand the variance by pairs just as in Regular.Variance. The pairs are
now indexed only by original labels and their readout balls are taken
in the larger graph. Injectivity bounds the number of overlapping pairs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Circuit Regular

section Finite

variable {Ω E : Type}
variable [Fintype Ω] (w : Ω → ℝ)

private def covar (X Y : Ω → ℝ) :=
  (∑ x, w x * (X x * Y x)) - (∑ x, w x * X x) * (∑ x, w x * Y x)

private theorem covar_le (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (X Y : Ω → ℝ) (hx : ∀ x, 0 ≤ X x ∧ X x ≤ 1)
    (hy : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1) : covar w X Y ≤ 1 := by
  refine (sub_le_self _ (mul_nonneg
    (Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (hx x).1)
    (Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (hy x).1))).trans ?_
  refine (Finset.sum_le_sum fun x _ => ?_).trans_eq ht
  exact mul_le_of_le_one_right (hn x) ((mul_le_of_le_one_right (hx x).1 (hy x).2).trans (hx x).2)

variable [Fintype E]

private theorem covariance_sum (ht : ∑ x, w x = 1) (X : E → Ω → ℝ) :
    (∑ x, w x * ((∑ e, X e x) - ∑ y, w y * (∑ e, X e y))^2) =
      ∑ r, ∑ s, covar w (X r) (X s) := by
  let F (x : Ω) := ∑ e, X e x
  let m := ∑ y, w y * F y
  have hm : m = ∑ e, ∑ y, w y * X e y := by
    simp only [m,F,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hs : ∑ x, w x * (F x * F x) =
      ∑ r, ∑ s, ∑ x, w x * (X r x * X s x) := by
    simp only [F,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ = ∑ x, (w x * (F x * F x) - 2*m*(w x * F x) + (m*m)*w x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change w x * (F x - m)^2 = _
      ring
    _ = (∑ x, w x * (F x * F x)) - m*m := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,ht]
      change _ - 2*m*m + _ = _
      ring
    _ = _ := by
      rw [hs,hm,Finset.sum_mul_sum]
      simp only [covar,Finset.sum_sub_distrib]

end Finite

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)

/-- The variance of the original score is linear in the original
number of clauses for fixed degree and depth. -/
theorem variance (hu : uniform H k) (hd : capped H D) :
    ∑ x, K.law H J β γ x * (K.tally H J x - K.mean H J β γ)^2 ≤
      (Fintype.card E : ℝ) * (((k+1)*(D+1))^(p+p+1) : ℕ) := by
  let P := K.law H J β γ
  let X (e : E) := reward (K.graph H) (K.signs J) (K.labels e)
  let A := K.graph H
  let M := ((k+1)*(D+1))^(p+p+1)
  simp only [mean,K.tally_eq]
  change (∑ x, P x * ((∑ e, X e x) - ∑ y, P y * (∑ e, X e y))^2) ≤
    (Fintype.card E : ℝ) * M
  rw [covariance_sum P (probability_total _ _ _) X,← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro r _
  let B := edges A (K.labels r) (p+p+1)
  let S := Finset.univ.filter fun e => K.labels e ∈ B
  have hb : S.card ≤ M := by
    have hs : S.map K.labels ⊆ B := by
      intro f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
      exact (Finset.mem_filter.mp he).2
    rw [← Finset.card_map (f := K.labels)]
    exact (Finset.card_le_card hs).trans
      (Sparse.edge_volume _ (K.width H hu) (K.degree H hd) _)
  have he : ∑ s ∈ S, covar P (X r) (X s) = ∑ s, covar P (X r) (X s) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have h : Disjoint (vertices A (K.labels r) p) (vertices A (K.labels s) p) :=
      Finset.disjoint_left.mpr fun _ hv hv' => hs (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,meeting _ _ hv hv'⟩)
    exact sub_eq_zero.mpr (separate β γ D (K.signs J) (K.width H hu) _ _ h
      (reward_reads _ _ _) (reward_reads _ _ _))
  rw [← he]
  have hbound := Finset.sum_le_card_nsmul S (fun s => covar P (X r) (X s)) 1
    (fun s _ => covar_le P (probability_nonneg _ _ _) (probability_total _ _ _)
      _ _ (reward_unit _ _ _) (reward_unit _ _ _))
  rw [nsmul_eq_mul,mul_one] at hbound
  exact hbound.trans (Nat.cast_le.mpr hb)

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
