/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Backward comparison near the final endpoint

In the tail where the diagonal cost dominates the full kinetic row,
the positive ground amplitudes decrease. In particular the incoming
edge weighted by the preceding amplitude stays large compared with
the next amplitude, uniformly even as the field vanishes.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent
variable {n q : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ}

/-- Edges entering the region where the lower diagonal estimate
dominates the maximal transverse row. -/
def TailEdge (s : ℝ) (i : Fin n) : Prop :=
  48*field n s*n ≤ s*(n:ℝ)^2*((i.val:ℝ)+1)

private theorem scale_lower (hn : 4 ≤ n) (hs : 0 ≤ s) (i : Fin n) :
    s*n ≤ s*(n:ℝ)^2*((i.val:ℝ)+1) := by
  have hv : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hh hs).trans
    (le_mul_of_one_le_right (by positivity) (by simp))

/-- Any edge before this tail still sees a nonnegligible field. -/
theorem field_before_tail (hn : 4 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (i : Fin n) (hi : ¬ TailEdge s i) : 1 ≤ 49*field n s := by
  unfold TailEdge at hi
  have hu : s < 48*field n s := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) n)
    exact (scale_lower hn hs.1 i).trans_lt (lt_of_not_ge hi)
  linarith only [hu,(field_lower hn hs.2).2]

private theorem dominant (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hg : Ground (symH q n s) x) (i : Fin n) (hi : TailEdge s i) :
    let g := field n s*n
    let D := onsite q n i.succ.val s-mean x (symH q n s)
    g ≤ D-g ∧ 1/49 ≤ D-g := by
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hv := field_lower hn hs.2
  have hm : 1 ≤ field n s*n+s*n := by
    linarith only [ht,mul_le_mul_of_nonneg_right hv.2 (Nat.cast_nonneg n)]
  have hc := mul_le_mul_of_nonneg_left (cubic_lower hn hq (Nat.le_of_lt_succ i.succ.isLt)) hs.1
  rw [Fin.val_succ,Nat.cast_succ] at hc
  have hu := energy_upper hg
  have hz := scale_lower hn hs.1 i
  dsimp only [onsite]
  unfold TailEdge at hi
  unfold field at *
  rw [Fin.val_succ]
  constructor <;> linarith only [hc,hu,hz,hi,hm]

/-- The component just beyond a tail edge is no larger than its
predecessor. Its ratio to the incoming edge weight is controlled
by a constant independent of s. -/
theorem tail_decrease (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hx : ∀ i, 0 < x i) (hg : Ground (symH q n s) x)
    (he : symH q n s *ᵥ x = mean x (symH q n s) • x) (i : Fin n) (hi : TailEdge s i) :
    x i.succ ≤ x i.castSucc ∧ x i.succ ≤ 49*hopping n i.val s*x i.castSucc := by
  suffices h : ∀ a : ℕ, ∀ j : Fin n, n-j.val = a → TailEdge s j →
      x j.succ ≤ x j.castSucc ∧ x j.succ ≤ 49*hopping n j.val s*x j.castSucc from h _ i rfl hi
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro j hja hj
    have hh (k : Fin n) (hk : k.val = j.val+1) : x k.succ ≤ x k.castSucc := by
      apply (ih (n-k.val) (by omega) k rfl ?_).1
      unfold TailEdge at hj ⊢
      exact hj.trans (mul_le_mul_of_nonneg_left
        (by rw [hk,Nat.cast_succ]; linarith)
        (mul_nonneg hs.1 (sq_nonneg _)))
    have hb := backward_row hn hs.2 hx he j hh
    obtain ⟨h₁,h₂⟩ := dominant hn hq hs hg j hj
    obtain ⟨hu,hv⟩ := edge_scale hn hs.2 j.isLt
    constructor
    · apply le_of_mul_le_mul_left _ hu
      linarith only [hb,mul_le_mul_of_nonneg_right (hv.trans h₁) (hx j.succ).le]
    · linarith only [hb,mul_le_mul_of_nonneg_right h₂ (hx j.succ).le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
