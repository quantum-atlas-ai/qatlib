/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainBudget
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A contracting root of the characteristic polynomial

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {u₀ : ℕ → ℝ} {κ : ℝ}

/-- The smaller positive root at an energy strictly above two. -/
theorem positive_root (hk : 0 < κ) (hu : κ ≤ 1) (he : 2+κ < E) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1-κ/4 ∧ E = q+1/q := by
  let θ := 1-κ/4
  have ht : 0 < θ := by unfold θ; linarith
  let F : ℝ → ℝ := fun q => q*E - q^2
  have hc : Continuous F := by unfold F; fun_prop
  have hl : F 0 ≤ 1 := by simp [F]
  have hh : 1 ≤ F θ := by
    have hm := mul_le_mul_of_nonneg_left he.le ht.le
    unfold F
    unfold θ at hm ⊢
    nlinarith
  obtain ⟨q,⟨hq,ht'⟩,hf⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show (1:ℝ) ∈ Icc (F 0) (F θ) from ⟨hl,hh⟩)
  have hp : 0 < q := hq.lt_of_ne fun hn => by
    rw [← hn] at hf
    norm_num [F] at hf
  refine ⟨q,hp,ht',?_⟩
  unfold F at hf
  field_simp
  linarith

/-- One real nonzero root contracts uniformly at energies on either
side of the excluded band. -/
theorem contracting_root (hk : 0 < κ) (hu : κ ≤ 1) (he : 2+κ < |E|) :
    ∃ q : ℝ, q ≠ 0 ∧ |q| ≤ 1-κ/4 ∧ E = q+1/q := by
  rcases le_or_gt 0 E with h|h
  · rw [abs_of_nonneg h] at he
    obtain ⟨q,hq,ht,hf⟩ := positive_root hk hu he
    exact ⟨q,hq.ne',by rwa [abs_of_pos hq],hf⟩
  rw [abs_of_neg h] at he
  obtain ⟨q,hq,ht,hf⟩ := positive_root hk hu he
  refine ⟨-q,neg_ne_zero.mpr hq.ne',by rwa [abs_neg,abs_of_pos hq],?_⟩
  rw [div_neg]
  linarith

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
