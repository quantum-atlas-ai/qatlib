/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Scale

@[expose] public section

/-!
# A common coefficient for the total specification

The entry bounds are explicit inputs. They can be operator norms as in
Eq. (12), or the separate maximum entry magnitudes when these are known.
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

/-- With sufficiently small γ each specified coefficient mass is at
most three times d² times the supplied bound. -/
theorem bounded_row (hs : Sparse d A) (hg : 0 < γ) (hm : γ ≤ M)
    (hb : ∀ i j, ‖A i j‖ ≤ M) {B : ℝ} (hu : M ≤ B) :
    ∃ u : Terms D (count d γ B), Encodes A γ u ∧ coefficientMass u.coeff ≤ 3*d^2*M := by
  obtain ⟨u,h,e⟩ := row hs hg (hg.trans_le hm) hb (count_mono d hg hu)
  exact ⟨u,h,e.le.trans ((le_div_iff₀ hg).mp (count_bound d hg hm))⟩

/-- One coefficient across the energy and all jump rows. Padding has
zero mass, including when the largest bound is unique. -/
theorem common {S : Spec D m} (hs : Promised d S) (hd : 0 < d)
    {H B : ℝ} {J : Fin m → ℝ} (hg : 0 < γ)
    (hh : ∀ x y, ‖S.ham x y‖ ≤ H) (hj : ∀ i x y, ‖S.jump i x y‖ ≤ J i)
    (hh' : γ ≤ H) (hj' : ∀ i, γ ≤ J i) (uh : H ≤ B) (uj : ∀ i, J i ≤ B) :
    ∃ L : Lists D m (count d γ B), L.spec = S ∧ L.scale ≤ 9*d^4 * cost H J ∧
      Encodes S.ham γ L.energy ∧ ∀ i, Encodes (S.jump i) γ (L.jumps i) := by
  obtain ⟨u,hu,hue⟩ := bounded_row hs.1 hg hh' hh uh
  choose V hV hVe using fun i => bounded_row (hs.2 i) hg (hj' i) (hj i) (uj i)
  let L : Lists D m (count d γ B) := ⟨u,hu.1.symm ▸ S.hermitian,V⟩
  have he : L.spec = S := by
    have hv : (fun i => (V i).op) = S.jump := funext fun i => (hV i).1
    simp only [L,Lists.spec,hu.1,hv]
  refine ⟨L,he,?_,hu,hV⟩
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb : 1 ≤ 3*(d:ℝ)^2 := by linarith only [one_le_pow₀ h (n := 2)]
  rw [show 9*(d:ℝ)^4 = (3*(d:ℝ)^2)^2 by ring]
  exact scale_le L hb (hg.le.trans hh') hue hVe

/-- The norm floors used explicitly on page 20. -/
def Floors (S : Spec D m) := 1 ≤ ‖S.ham‖ ∧ ∀ i, 1 ≤ ‖S.jump i‖

theorem ham_bound (S : Spec D m) : ‖S.ham‖ ≤ S.size :=
  le_add_of_nonneg_right S.rate_nonneg

theorem norm_bound {S : Spec D m} (hf : Floors S) (j : Fin m) : ‖S.jump j‖ ≤ S.size := by
  have hw : ‖S.jump j‖ ≤ ‖S.jump j‖^2 := le_self_pow₀ (hf.2 j) (by decide)
  have hj : ‖S.jump j‖^2 ≤ ∑ i, ‖S.jump i‖^2 :=
    Finset.single_le_sum (f := fun i => ‖S.jump i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact (hw.trans hj).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The common coefficient construction at the operator size. -/
theorem uniform {S : Spec D m} (hs : Promised d S) (hd : 0 < d)
    (hf : Floors S) (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ L : Lists D m (count d γ S.size), L.spec = S ∧ L.scale ≤ 9*d^4 * S.size ∧
      Encodes S.ham γ L.energy ∧ ∀ i, Encodes (S.jump i) γ (L.jumps i) :=
  common hs hd hg (entry _) (fun _ => entry _) (hu.trans hf.1)
    (fun i => hu.trans (hf.2 i)) (ham_bound S) (norm_bound hf)

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
