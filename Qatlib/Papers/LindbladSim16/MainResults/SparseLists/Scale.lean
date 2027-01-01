/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Padding

@[expose] public section

/-!
# Exact normalization from row magnitudes

With one pair per matching a row needs just 2d² terms and may
use its own coefficient. This also handles vanishing rows, without
assuming a lower bound on any operator norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

/-- Exact coefficient mass with one pair for every matching. -/
theorem flat (hs : Sparse d A) (hm : 0 ≤ M) (hb : ∀ i j, ‖A i j‖ ≤ M) :
    ∃ u : Terms D (2*d^2), Encodes A (M/2) u ∧ coefficientMass u.coeff = d^2*M := by
  rcases hm.eq_or_lt with h | h
  · subst M
    have he : A = 0 := by
      ext i j
      exact norm_eq_zero.mp (le_antisymm (hb i j) (norm_nonneg _))
    refine ⟨⟨fun _ => 0,fun _ => 1,fun _ => one_mem _⟩,?_⟩
    simp [Encodes,Terms.op,identity_sparse,coefficientMass,he]
  · have hc : count d (M/2) M = 2*d^2 := by
      simp [count,copies,show 2*(M/2) = M by ring,h.ne']
    obtain ⟨u,hu,he⟩ := row hs (half_pos h) h hb hc.le
    exact ⟨u,hu,by rw [he,hc]; push_cast; ring⟩

/-- The algebraic cost of the supplied entry bounds. Taking the
actual maximum in each row gives the corresponding max-entry size. -/
def cost (H : ℝ) (J : Fin m → ℝ) := H + ∑ i, J i^2

theorem cost_mono {H H' : ℝ} {J J' : Fin m → ℝ} (hh : H ≤ H')
    (h0 : ∀ i, 0 ≤ J i) (hj : ∀ i, J i ≤ J' i) :
    cost H J ≤ cost H' J' :=
  add_le_add hh (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (hj i) 2)

/-- Controlling row masses by B controls the Lindblad scale by B². -/
theorem scale_le (L : Lists D m q) {H B : ℝ} {J : Fin m → ℝ}
    (hb : 1 ≤ B) (h₀ : 0 ≤ H) (hh : L.h ≤ B*H) (hj : ∀ i, L.c i ≤ B*J i) :
    L.scale ≤ B^2 * cost H J := by
  have ha : B ≤ B^2 := le_self_pow₀ hb (by decide)
  rw [Lists.scale,Lists.v,cost,mul_add,Finset.mul_sum]
  refine add_le_add (hh.trans (mul_le_mul_of_nonneg_right ha h₀)) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (L.c_nonneg i) (hj i) 2).trans_eq (mul_pow _ _ _)

/-- Each input matrix is sparse in both orientations. -/
def Promised (d : ℕ) (S : Spec D m) := Sparse d S.ham ∧ ∀ i, Sparse d (S.jump i)

/-- A common label width even when some matrix is zero. -/
theorem from_bounds {S : Spec D m} (hs : Promised d S) (hd : 0 < d)
    {H : ℝ} {J : Fin m → ℝ} (h₀ : 0 ≤ H) (h₁ : ∀ i, 0 ≤ J i)
    (hh : ∀ x y, ‖S.ham x y‖ ≤ H) (hj : ∀ i x y, ‖S.jump i x y‖ ≤ J i) :
    ∃ L : Lists D m (2*d^2), L.spec = S ∧ L.scale ≤ d^4 * cost H J ∧
      Encodes S.ham (H/2) L.energy ∧ ∀ i, Encodes (S.jump i) (J i/2) (L.jumps i) := by
  obtain ⟨u,hu,hue⟩ := flat hs.1 h₀ hh
  choose V hV hVe using fun i => flat (hs.2 i) (h₁ i) (hj i)
  let L : Lists D m (2*d^2) := ⟨u,hu.1.symm ▸ S.hermitian,V⟩
  have he : L.spec = S := by
    have hv : (fun i => (V i).op) = S.jump := funext fun i => (hV i).1
    simp only [L,Lists.spec,hu.1,hv]
  refine ⟨L,he,?_,hu,hV⟩
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [show (d:ℝ)^4 = ((d:ℝ)^2)^2 by ring]
  exact scale_le L (one_le_pow₀ h) h₀ hue.le (fun i => (hVe i).le)

/-- In particular this proves the estimate for Eq. (12) exactly. -/
theorem from_operator_norms {S : Spec D m} (hs : Promised d S) (hd : 0 < d) :
    ∃ L : Lists D m (2*d^2), L.spec = S ∧ L.scale ≤ d^4 * S.size ∧
      Encodes S.ham (‖S.ham‖/2) L.energy ∧
      ∀ i, Encodes (S.jump i) (‖S.jump i‖/2) (L.jumps i) :=
  from_bounds hs hd (norm_nonneg _) (fun _ => norm_nonneg _) (entry _) (fun _ => entry _)

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
