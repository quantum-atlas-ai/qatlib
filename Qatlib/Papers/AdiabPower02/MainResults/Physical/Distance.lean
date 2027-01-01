/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RootGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A comparison for actual trajectories using only the reference state

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H G : ℝ → Matrix V V ℂ} {φ ψ : ℝ → QState V}

namespace Motion

/-- A Hermitian expectation has zero imaginary part. -/
theorem expectation {A : Matrix V V ℂ} (h : A.IsHermitian) (v : QState V) :
    (QInner v (A *ᵥ v)).im = 0 := by
  have he := inner_mulVec_left_rect A v v
  rw [h.eq] at he
  change QInner (A *ᵥ v) v = QInner v (A *ᵥ v) at he
  rw [Qatlib.Papers.AdiabLimit07.MainResults.inner_conj_symm] at he
  have hi := congrArg Complex.im he
  rw [RCLike.star_def, Complex.conj_im] at hi
  linarith

/-- The overlap derivative is controlled by the state difference rather than
a possibly much larger individual norm. -/
theorem flux {A : Matrix V V ℂ} (h : A.IsHermitian) (v w : QState V)
    (hc : Real.sqrt (nrmSq (A *ᵥ w)) ≤ d) :
    2 * (QInner v (A *ᵥ w)).im ≤ 2 * Real.sqrt (nrmSq (v-w)) * d := by
  have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm
    (QInner (v-w) (A *ᵥ w))).trans (inner_norm_le _ _))
  rw [Qatlib.Papers.AdiabLimit07.MainResults.inner_sub_left, Complex.sub_im, expectation h w,
    sub_zero] at hi
  linarith [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (nrmSq (v-w)))]

/-- Duhamel comparison on a subinterval, including nonidentical initial data.
Only the action of the Hamiltonian difference on the reference trajectory is charged. -/
theorem compare (hφ : Evolves G φ T) (hψ : Evolves H ψ T)
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hg : ∀ t ∈ Ioo a b, (G t).IsHermitian)
    (hh : ∀ t ∈ Ioo a b, (H t).IsHermitian) (hd : 0 ≤ d)
    (hc : ∀ t ∈ Ioo a b, Real.sqrt (nrmSq ((G t - H t) *ᵥ ψ t)) ≤ d) :
    Real.sqrt (nrmSq (φ b - ψ b)) ≤ Real.sqrt (nrmSq (φ a - ψ a)) + (b-a)*d := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  refine growth (g := fun t => nrmSq (φ t - ψ t))
    (u := fun t => 2 * (QInner (φ t) ((G t-H t) *ᵥ ψ t)).im) hab hd ?_
    (fun _ _ => nrmSq_nonneg _) ?_ ?_
  · exact nrmSq_continuous.comp_continuousOn
      ((hφ.continuous.mono hsub).sub (hψ.continuous.mono hsub))
  · intro t ht
    exact hφ.distance_derivative hψ ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩ (hg _ ht) (hh _ ht)
  · exact fun t ht => flux ((hg _ ht).sub (hh _ ht)) (φ t) (ψ t) (hc t ht)

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
