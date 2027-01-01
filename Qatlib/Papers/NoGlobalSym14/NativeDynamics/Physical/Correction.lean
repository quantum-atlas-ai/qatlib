/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Feasibility
public import Qatlib.Papers.NoGlobalSym14.ScalarModels.Perturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coefficients of the physical exchange partner

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open ScalarModels
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The same positive numerator as in the exact identity (8). -/
def total (n k m : ℕ) := ((n:ℝ)-1)*m + k

/-- Amplitude of each neighbor in the trial state. -/
def offset (n k m : ℕ) := (k:ℝ) / total n k m

/-- A Poisson reference rate, kept separate from the two rates in
the source. It makes the partner equation exact. -/
def matching (n k m : ℕ) := total n k m / ((n:ℝ)*k*m)

/-- Relative change of rate in units of the reference rate. -/
def deviation (n k m : ℕ) (γ : ℝ) := γ / matching n k m - 1

/-- Denominator positivity. -/
theorem total_pos (hn : 1 < n) (hk : 0 < k) (m : ℕ) : 0 < total n k m := by
  have hs : (1:ℝ) < n := by exact_mod_cast hn
  unfold total
  positivity

/-- The auxiliary rate is positive. -/
theorem matching_pos (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) : 0 < matching n k m :=
  div_pos (total_pos hn hk m) (by positivity)

/-- The rate in Eq. (7) exceeds the reference by exactly the
inverse unmarked population in relative units. -/
theorem second (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) :
    deviation n k m (gammaC2 k n m) = 1/((n:ℝ)-1) := by
  have ht := total_pos hn hk m
  have he : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  rw [deviation,gammaC2,matching]
  field_simp
  unfold total
  ring

/-- The first rate has a different finite relative mismatch. -/
theorem first (hn : 1 < n) (hk : 0 < k) :
    deviation n k m (gammaC1 k) = ((m:ℝ)-k)/total n k m := by
  have ht := total_pos hn hk m
  rw [deviation,gammaC1,matching]
  field_simp
  unfold total
  ring

/-- The nonedge parameter is at most the degree on any noncomplete
instance. This includes complete multipartite graphs. -/
theorem multiplicity (h : G.IsSRGWith n k l m) (hb : k+1 < n) (hm : 0 < m) : m ≤ k := by
  obtain ⟨_,u,v,huv,hn,_,_⟩ := wedge h hb hm
  rw [← h.of_not_adj huv hn,← h.regular.degree_eq u]
  exact G.card_commonNeighbors_le_degree_left _ _

/-- The correction amplitude and the error of (6) admit the same
dimension-free bound in terms of the degree. -/
theorem offset_bound (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    0 ≤ offset n k m ∧ offset n k m ≤ 2/(k:ℝ) ∧
      |deviation n k m (gammaC1 k)| ≤ offset n k m := by
  have ht := total_pos (n:=n) (by omega) hk m
  have he : (m:ℝ) ≤ k := by exact_mod_cast multiplicity h hb hm
  rw [first (n:=n) (by omega) hk,offset]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ ht (by positivity)]
    unfold total
    linarith only [square_bound h hb hm,Nat.cast_nonneg (α:=ℝ) k]
  · rw [abs_div,abs_of_pos ht,abs_of_nonpos (sub_nonpos.mpr he)]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) m]) ht.le

omit [DecidableEq V] in
/-- The three real equations of the centered graph Laplacian. -/
theorem factors (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n) (hm : 0 < m) :
    let a := offset n k m
    let r := matching n k m
    r * (k-k*a) = 1-1/n ∧ r * (k*a-1-l*a) = -1/n ∧ r * (-(m:ℝ)*a) = -1/n := by
  have ht := total_pos (n:=n) (by omega) hk m
  have hn : 0 < n := by omega
  have hr := numerator h hb hm
  dsimp only [offset,matching]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold total <;> first | ring1 | linarith only [hr]

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
