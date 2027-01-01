/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Correlation

import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.Theorem9SDPCharacterizationTransport
import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.LaurentGramRankOne

@[expose] public section

/-!
# Endpoint-compatible rank-one representatives of the prescribed SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n k : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm

variable [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- The endpoint `I/n` has the same Laurent data as the constant polynomial one. -/
theorem last (i : ℤ) :
    genTrace (gramOuter (fun j : Fin n => if j = 0 then 1 else 0)) i =
      genTrace (prescribedFinalGram n) i := by
  rw [terminal_gram_traces]
  have h : gramOuter (fun j : Fin n => if j = 0 then 1 else 0) = firstIndexGram n := by
    ext j l
    by_cases e : j = 0 <;> by_cases f : l = 0 <;> by_cases d : j = l <;>
      simp_all [firstIndexGram, gramOuter]
  rw [h]

/-- If the two prescribed endpoints coincide, the list has one position. -/
theorem trivial_size (h : SolvesPaperSDP n 0 A) : n = 1 := by
  have hn := NeZero.pos n
  by_contra hne
  let i : Fin n := ⟨1,by omega⟩
  have hi : i ≠ 0 := by simp [i,Fin.ext_iff]
  have he := h.2.2.1 i 0
  rw [h.2.2.2.2.1] at he
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp [hi] at he
  exact hc he.symm

/-- Choose a factor at every step with both endpoint phases fixed.
At every intermediate time it preserves all diagonal sums of the
particular input solution. -/
theorem factors (h : SolvesPaperSDP n k A) :
    ∃ p : ℕ → Fin n → ℂ, p 0 = tiDirichletVec n ∧
      p k = (fun j => if j = 0 then 1 else 0) ∧
      ∀ t ≤ k, ∀ i : ℤ, genTrace (gramOuter (p t)) i = genTrace (A t) i := by
  have hp (t : ℕ) : ∃ v : Fin n → ℂ,
      (t = 0 → v = tiDirichletVec n) ∧
      (t = k → v = fun j => if j = 0 then 1 else 0) ∧
      (t ≤ k → ∀ i : ℤ, genTrace (gramOuter v) i = genTrace (A t) i) := by
    by_cases ht : t = 0
    · subst t
      refine ⟨tiDirichletVec n,fun _ => rfl,?_,?_⟩
      · intro hk
        subst k
        have hn := trivial_size h
        subst n
        funext j
        rw [Subsingleton.elim j 0]
        simp [tiDirichletVec]
      · have e : gramOuter (tiDirichletVec n) = A 0 := by
          ext i j
          exact (tiDirichletVec_gram n i j).trans (h.2.2.1 i j).symm
        exact fun _ i => by rw [e]
    by_cases hk : t = k
    · subst t
      refine ⟨_,fun h' => (ht h').elim,fun _ => rfl,fun _ i => ?_⟩
      rw [h.2.2.2.2.1]
      exact last i
    by_cases hu : t ≤ k
    · have hA : A t ≠ 0 := by
        intro e
        have u := h.2.2.2.1 t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hu⟩)
        simp [e] at u
      obtain ⟨v,_,hv,_⟩ := exists_outer_gram (A t) (h.1 t) hA
      exact ⟨v,fun e => (ht e).elim,fun e => (hk e).elim,fun _ => hv⟩
    exact ⟨0,fun e => (ht e).elim,fun e => (hk e).elim,fun e => (hu e).elim⟩
  choose p h₀ h₁ hr using hp
  exact ⟨p,h₀ 0 rfl,h₁ k rfl,hr⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
