/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Trials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Near-optimality of the two balanced restrictions for arbitrary q
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking
variable {x y z : Fin (n+1) → ℝ}

/-- The quadratic splitting identity uses the new penalty only in the
matrix entries. Both signs and supports are inherited from the fixed cut. -/
theorem sum_identity (q : ℕ) (x : Fin (n+1) → ℝ) (s : ℝ) :
    E q (left x) s+E q (right x) s = E q x s+E q (Tunneling.flip x) s := by
  let A := symH q n s
  have h (i j : Fin (n+1)) :
      left x i*(A i j*left x j)+right x i*(A i j*right x j) =
        x i*(A i j*x j)+Tunneling.flip x i*(A i j*Tunneling.flip x j) := by
    have he : √2^2*(x i*A i j*x j) = 2*(x i*A i j*x j) := by rw [sq_sqrt (by norm_num)]
    by_cases hi : i.val ≤ cut n <;> by_cases hj : j.val ≤ cut n <;>
      simp only [left,right,Tunneling.flip,hi,hj,ite_true,ite_false] <;> linarith only [he]
  unfold E
  rw [← mul_add,← mul_add]
  congr 1
  simp only [mean,mulVec,dotProduct,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j

/-- The signed-cut bound for every q implies that the two normalized
restrictions are each within the same exponentially small excess. -/
theorem restrictions (hq : 3 ≤ q) (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Ground (symH q n s) x) (he : symH q n s *ᵥ x = mean x (symH q n s) • x)
    (hb : imbalance x = 0) :
    E q (left x) s ≤ E q x s+32*width n^2 ∧ E q (right x) s ≤ E q x s+32*width n^2 := by
  obtain ⟨hl,hr⟩ := split_norm hx.1 hb
  have hu := shift_bound hq (by omega : 10000 ≤ n) hs hx he
  have hn' : 0 < n := by omega
  have hh : E q (Tunneling.flip x) s - E q x s ≤ 32*width n^2 := by
    rw [E,E,← mul_sub]
    apply (mul_le_mul_of_nonneg_left hu (by unfold scale; positivity : 0 ≤ scale n)).trans_eq
    rw [scale,width,mul_comm 2 (n/100),pow_mul]
    field_simp
    ring
  constructor <;> linarith only [hh,sum_identity q x s,minimum hx hl,minimum hx hr]

/-- A balanced pair of restricted low states forces an interior
interpolation point with room for the two comparison parameters. -/
theorem interior (hq : 3 ≤ q) (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hz : Ground (symH q n s) z)
    (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1)
    (hl : ∀ i, cut n < i.val → x i = 0) (hr : ∀ i, i.val ≤ cut n → y i = 0)
    (he : E q x s ≤ E q z s+32*width n^2) (hf : E q y s ≤ E q z s+32*width n^2)
    (hw : 32*width n^2 ≤ 1/1000) :
    1/1000 ≤ s*((q:ℝ)/2+2) ∧ s ≤ 9/10 := by
  obtain ⟨h₁,_,h₂⟩ := left_average hn hx hl
  obtain ⟨h₃,h₄⟩ := right_average hn hy hr
  obtain ⟨h₅,h₆⟩ := end_tests hn hs hz
  rw [affine] at he hf
  have hn₁ := sub_nonneg.mpr hs.2
  constructor
  · linarith only [hw,he,h₅,hs.1,mul_le_mul_of_nonneg_left h₁ hn₁,
      mul_nonneg hs.1 (h₂.trans (P_three hq x))]
  · linarith only [hw,hf,h₆,mul_le_mul_of_nonneg_left h₃ hn₁,
      mul_le_mul_of_nonneg_left (h₄.trans (P_three hq y)) hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
