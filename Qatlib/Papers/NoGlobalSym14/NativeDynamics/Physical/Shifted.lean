/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Centering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two columns of the shifted physical generator at the second rate

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- The shifted generator at the exact rate of (7). -/
def driven (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) :=
  generator G w (gammaC2 k n m)

/-- The rank-one target column, with the true neighbor shell. -/
theorem column (h : G.IsSRGWith n k l m) (w : V) :
    op (driven G w n k m) (ket w) =
      ((gammaC2 k n m*k-1:ℝ):ℂ) • ket w - (gammaC2 k n m:ℂ) • neighbors G w := by
  rw [driven,action h,adjacent,ket_at,ite_eq_left rfl,one_smul,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one]
  module

/-- On the corrected column the remaining error of the Poisson
equation has the fixed finite coefficient 1/(n−1). -/
theorem trial (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    op (driven G w n k m) (partner G w n k m) =
      (small n:ℂ) • ket w - (((1+small n)*ρ n:ℝ):ℂ) • initial V := by
  have e := partner_action h hk hb hm w (gammaC2 k n m)
  rw [second (by omega) hk hm] at e
  rw [driven,eq_sub_iff_add_eq.mpr e,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,small]
  module

/-- The trial column and the marked ket give an exact eigenvector when
the scaled energy satisfies the scalar equation. -/
def candidate (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) (s : ℝ) :=
  partner G w n k m - ((gain n k m*(ρ n*s):ℝ):ℂ) • ket w -
    (((1+small n)/s:ℝ):ℂ) • initial V

/-- A candidate is nonzero as soon as s is nonzero. The nonneighbor
cell measures the coefficient of the input directly. -/
theorem nonzero (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (w : V) (hs : s ≠ 0) : candidate G w n k m s ≠ 0 := by
  have hc : (insert w (G.neighborFinset w)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self w),
      card_neighborFinset_eq_degree,h.regular.degree_eq,Finset.card_univ,h.card]
    exact hb
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert,mem_neighborFinset,not_or] at hv
  have hn : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hp : 0 < 1+small n := by unfold small; positivity
  have hz : (((1+small n)/s:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hp.ne' hs)
  have hd : (ρ n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos (by omega)).ne'
  intro e
  have he := congrArg (fun u : EuclideanSpace ℂ V => u v) e
  have ha : ¬G.Adj v w := fun z => hv.2 z.symm
  simp only [candidate,partner,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    PiLp.zero_apply,ket_at,neighbors_at,initial_at h,ite_eq_right hv.1,ite_eq_right ha,
    smul_zero,add_zero,sub_zero,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero hz hd he

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
