/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Common
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit label budgets for the resolution in Section 5

At fixed γ the expansions are exact. Choosing the proposed scale for γ
therefore gives the stated width estimate even without using perturbation
theory. The input size here is explicitly the operator size in Eq. (12).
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

/-- Clip the proposed resolution to accommodate coarse tolerances. -/
def resolution (d : ℕ) (T S ε : ℝ) := min 1 (ε/(T*d^3*S))

variable {T S ε : ℝ}

theorem resolution_pos (hd : 0 < d) (ht : 0 < T) (hs : 0 < S) (he : 0 < ε) :
    0 < resolution d T S ε := by
  rw [resolution]
  positivity

/-- In the small-error regime the stated power of d is sufficient. -/
theorem fine_count (hd : 0 < d) (ht : 0 < T) (hs : 1 ≤ S) (he : 0 < ε)
    (hf : ε ≤ T*d^3*S) :
    (count d (resolution d T S ε) S:ℝ) ≤ 3*T*d^5*S^2/ε := by
  have hs' : 0 < S := one_pos.trans_le hs
  have h := resolution_pos hd ht hs' he
  refine (count_bound d h ((min_le_left _ _).trans hs)).trans_eq ?_
  rw [resolution,min_eq_right ((div_le_one (by positivity)).mpr hf)]
  field_simp

/-- All positive tolerances admit the same estimate with a floor term. -/
theorem all_count (hd : 0 < d) (ht : 0 < T) (hs : 1 ≤ S) (he : 0 < ε) :
    (count d (resolution d T S ε) S:ℝ) ≤ max (3*d^2*S) (3*T*d^5*S^2/ε) := by
  rcases le_total ε (T*d^3*S) with h | h
  · exact le_max_of_le_right (fine_count hd ht hs he h)
  · have hs' := one_pos.trans_le hs
    rw [resolution,min_eq_left ((one_le_div (by positivity)).mpr h)]
    exact le_max_of_le_left ((count_bound d one_pos hs).trans_eq (div_one _))

/-- A one-sparse unitary specification with uniform active weight and
the full Lindblad specification restored exactly. -/
theorem resolution_spec {X : Spec D m} (hx : Promised d X) (hd : 0 < d)
    (hf : Floors X) (ht : 0 < T) (he : 0 < ε) :
    let g := resolution d T X.size ε
    let q := count d g X.size
    (q:ℝ) ≤ max (3*d^2*X.size) (3*T*d^5*X.size^2/ε) ∧
      ∃ L : Lists D m q, L.spec = X ∧ T*L.scale ≤ 9*T*d^4*X.size ∧
        Encodes X.ham g L.energy ∧ ∀ i, Encodes (X.jump i) g (L.jumps i) := by
  intro g q
  have hs := hf.1.trans (ham_bound X)
  have hg := resolution_pos hd ht (one_pos.trans_le hs) he
  obtain ⟨L,hl,hb,h₀,h₁⟩ := uniform hx hd hf hg (min_le_left _ _)
  exact ⟨all_count hd ht hs he,L,hl,by linarith only [mul_le_mul_of_nonneg_left hb ht.le],
    h₀,h₁⟩

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
