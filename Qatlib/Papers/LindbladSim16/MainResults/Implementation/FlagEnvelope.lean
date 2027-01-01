/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Label width from a single supplied bound on the original list

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {γ B₀ : ℝ}


namespace Padding

/-- The scaled energy fits the common envelope before taking the maximum with one. -/
theorem energy_bound (hb : 0 < B₀) {S : Spec D m} (hs : S.size ≤ B₀) :
    ‖((multiplier m B₀ : ℝ) : ℂ) • S.ham‖ ≤ (m+1 : ℝ) := by
  have hp := multiplier_pos m hb
  rw [norm_smul,Complex.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left ((ham_bound S).trans hs) hp.le).trans_eq ?_
  rw [multiplier,div_mul_cancel₀ _ hb.ne']

/-- The square root in the jump scaling is essential for a linear time bound. -/
theorem jump_bound (hb : 0 < B₀) {S : Spec D m} (hs : S.size ≤ B₀) (i : Fin m) :
    ‖(Real.sqrt (multiplier m B₀) : ℂ) • S.jump i‖ ≤ (m+1 : ℝ) := by
  have hp := multiplier_pos m hb
  have hl : ‖S.jump i‖^2 ≤ B₀ := by
    refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg S.ham)).trans hs)
    exact Finset.single_le_sum (f := fun j => ‖S.jump j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hp.le]
  refine (mul_le_mul_of_nonneg_left hl hp.le).trans ?_
  rw [multiplier,div_mul_cancel₀ _ hb.ne']
  exact le_self_pow₀ (by simp) (by decide)

/-- The padded instance admits common coefficient γ even when the original rows
have very different scales. Each row satisfies its own maximal-entry estimate. -/
theorem lists (hD : 0 < D) (hd : 0 < d) (hb : 0 < B₀)
    {S : Spec D m} (hs : S.size ≤ B₀) (hp : Promised d S) (hg : 0 < γ) (hu : γ ≤ 1) :
    let Y := raised S (multiplier m B₀)
    ∃ L : Lists (2*D) m (count d γ (m+1)), L.spec = Y ∧ L.scale ≤ 9*d^4*Y.size ∧
      Listed d γ Y.ham L.energy ∧ ∀ i, Listed d γ (Y.jump i) (L.jumps i) := by
  intro Y
  have h := promised hd hp (multiplier m B₀)
  have hh : ‖Y.ham‖ ≤ (m+1 : ℝ) := by
    change ‖pad (((multiplier m B₀ : ℝ) : ℂ) • S.ham)‖ ≤ _
    rw [pad_norm hD]
    exact max_le (energy_bound hb hs) (by simp)
  have hj (i : Fin m) : ‖Y.jump i‖ ≤ (m+1 : ℝ) := by
    change ‖pad ((Real.sqrt (multiplier m B₀) : ℂ) • S.jump i)‖ ≤ _
    rw [pad_norm hD]
    exact max_le (jump_bound hb hs i) (by simp)
  obtain ⟨U,hU,he⟩ := listed hD h.1 hg hu hh
  choose V hV hv using fun i => listed hD (h.2 i) hg hu (hj i)
  let L : Lists (2*D) m (count d γ (m+1)) := ⟨U,hU.1.1.symm ▸ Y.hermitian,V⟩
  have eq : L.spec = Y := by
    have heq : (fun i => (V i).op) = Y.jump := funext fun i => (hV i).1.1
    simp only [L,Lists.spec,hU.1.1,heq]
    rfl
  refine ⟨L,eq,?_,hU,hV⟩
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 1 ≤ 3*(d:ℝ)^2 := by linarith only [one_le_pow₀ h₀ (n := 2)]
  rw [show 9*(d:ℝ)^4 = (3*(d:ℝ)^2)^2 by ring]
  exact scale_le L h₁ (norm_nonneg Y.ham) he hv

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
