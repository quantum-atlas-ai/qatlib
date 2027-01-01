/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The gradient budget on a path through branch one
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

/-- The total transformed gradient contributions from a single branch-one vertex. -/
def rowCost (n : ℕ) (s : ℝ) (X Y : Shape) (k : ℕ) :=
  ∑ z, formTerm (bushHLam n 1 s) (Critical.restrict n X) (Critical.restrict n Y)
    (1,⟨min k n,by omega⟩) z

/-- Every ordered edge has nonnegative transformed weight. -/
theorem Pin.nonneg (h : Pin n s X Y j) (u v : Site n) :
    0 ≤ formTerm (bushHLam n 1 s) (Critical.restrict n X) (Critical.restrict n Y) u v :=
  term_nonneg (off_sign n zero_le_one h.band.path.time.2.le) (fun _ => h.band.pos _ _) _ _

/-- The accumulated row costs along any segment do not exceed four times the gap. -/
theorem Pin.rows (h : Pin n s X Y j) (i : ℕ) :
    ∑ k ∈ Ico i j, rowCost n s X Y k ≤ 4*bushGapAt n s := by
  let W (p : Site n) := ∑ z, formTerm (bushHLam n 1 s)
    (Critical.restrict n X) (Critical.restrict n Y) p z
  have hw (p : Site n) : 0 ≤ W p := sum_nonneg fun z _ => h.nonneg p z
  have hc (k : ℕ) : 0 ≤ rowCost n s X Y k := hw _
  have he : (∑ k ∈ range (n+1), rowCost n s X Y k) = ∑ k : Fin (n+1), W (1,k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp [rowCost,W,min_eq_left (Nat.le_of_lt_succ k.isLt)]
  have hl : ∑ k ∈ Ico i j, rowCost n s X Y k ≤ ∑ z, W z := by
    apply (sum_le_sum_of_subset_of_nonneg (t := range (n+1))
      (fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le (h.end_le.trans (Nat.le_succ _))))
      (fun _ _ _ => hc _)).trans
    rw [he,Fintype.sum_prod_type]
    exact single_le_sum (f := fun a => ∑ k, W (a,k))
      (fun a _ => sum_nonneg fun _ _ => hw _) (mem_univ _)
  apply hl.trans
  unfold W
  rw [ground_form (x := Critical.restrict n X) (bushHLam_isHermitian n 1 s) (fun _ => h.band.pos _ _) h.band.eigen,
    h.unit,mul_one]
  change 2*(energy n s Y-energy n s X) ≤ _
  linarith only [h.low]

/-- The physical conductance of one ordinary edge on the path. -/
def edgeMass (n : ℕ) (s : ℝ) (X : Shape) (k : ℕ) :=
  drive s*edge n k*X 1 k*X 1 (k+1)

/-- One branch-one gradient contribution is bounded by its row total. -/
theorem Pin.leaf (h : Pin n s X Y j) (hk : k < n) :
    edgeMass n s X k*(quotient X Y 1 (k+1)-quotient X Y 1 k)^2 ≤ rowCost n s X Y k := by
  let p : Fin n := ⟨k,hk⟩
  have hh := single_le_sum (f := fun z => formTerm (bushHLam n 1 s)
    (Critical.restrict n X) (Critical.restrict n Y) (1,p.castSucc) z)
    (fun _ _ => h.nonneg _ _) (mem_univ (1,p.succ))
  rw [formTerm,leaf_entry,sub_sq_comm] at hh
  simp only [rowCost,min_eq_left hk.le]
  exact hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
