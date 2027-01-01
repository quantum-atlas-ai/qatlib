/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.PathCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted costs from a selected low site to the pin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- Conductance of a root flip in the positive physical profile. -/
def rootMass (n : ℕ) (s : ℝ) (X : Shape) (i : ℕ) := rootHop n s*X 1 i*X 0 i

/-- Uniform edge allowances from a single chosen low row to the pin.
The root edge is needed only if the row is on branch zero. -/
def Charges (n : ℕ) (s : ℝ) (X : Shape) (i j : ℕ) (c : Fin 2) (q K : ℝ) :=
  (c = 0 → q*X c i^2 ≤ K*rootMass n s X i) ∧
  ∀ k, i ≤ k → k < j → q*X c i^2 ≤ K*edgeMass n s X k

/-- At the two endpoints of the distinguished-bit flip, the transformed
gradient costs at most four times the physical gap. -/
theorem Pin.root (h : Pin n s X Y j) (hi : i ≤ n) :
    rootMass n s X i*(quotient X Y 0 i-quotient X Y 1 i)^2 ≤ 4*bushGapAt n s := by
  let l : Fin (n+1) := ⟨i,by omega⟩
  have he := edge_form (bushHLam_isHermitian n 1 s) (off_sign n zero_le_one h.band.path.time.2.le)
    (fun z => show 0 < Critical.restrict n X z from h.band.pos _ _) h.band.eigen h.unit (1,l) (0,l)
  rw [formTerm,root_entry,sub_sq_comm] at he
  have ht : drive s*strength n 1 = rootHop n s := by simp [strength,rootHop,N]
  rw [ht] at he
  apply he.trans
  change 2*(energy n s Y-energy n s X) ≤ _
  linarith only [h.low]

/-- The pinned comparison vanishes at the far end of this segment.
The path-length factor is linear because all squared gradients are summed. -/
theorem Pin.segment (h : Pin n s X Y j) (hi : i ≤ j) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hc : Charges n s X i j c₀ d M) :
    (d*X c₀ i^2)*(quotient X Y 1 i)^2 ≤ ((j:ℝ)-i)*(M*(4*bushGapAt n s)) := by
  let f (k : ℕ) := quotient X Y 1 (k+1)-quotient X Y 1 k
  have he : ∑ k ∈ Ico i j, f k = -quotient X Y 1 i := by
    unfold f
    rw [sum_Ico_eq_sub _ hi,sum_range_sub,sum_range_sub,sub_sub_sub_cancel_right]
    simp [quotient,h.zero]
  have hh := sum_mul_sq_le_sq_mul_sq (Ico i j) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,he,neg_sq,sum_const,Nat.card_Ico,nsmul_eq_mul,
    Nat.cast_sub hi,mul_one] at hh
  have hl : d*X c₀ i^2*∑ k ∈ Ico i j, f k^2 ≤ M*(4*bushGapAt n s) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.rows i) hM)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    apply (mul_le_mul_of_nonneg_right (hc.2 k h₁ h₂) (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.leaf (h₂.trans_le h.end_le)) hM
  have hp : (i:ℝ) ≤ j := by exact_mod_cast hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp))
  rw [mul_left_comm _ (d*X c₀ i^2)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sq_nonneg _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
