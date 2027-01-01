/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Readout

@[expose] public section

/-!
# Restriction to shorter lists with no extra oracle calls
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

variable {m : ℕ} [NeZero m]

/-- Retain an address in the short list. Every larger address becomes
the rightmost address, whose sign is always positive on this list. -/
def clamp (m : ℕ) [NeZero m] (x : Fin n) : Fin m :=
  ⟨min x.val (m-1),by have := NeZero.pos m;omega⟩

/-- Restricting thresholds does not change any of the clamped oracle signs. -/
theorem sign_clamp (h : m ≤ n) (x : Fin n) (j : Fin m) :
    sign (clamp m x) j = sign x (Fin.castLE h j) := by
  have he : clamp m x < j ↔ x < Fin.castLE h j := by
    change min x.val (m-1) < j.val ↔ x.val < j.val
    omega
  simp only [sign,he]

variable [DecidableEq ι]

/-- The circuit and every coherent workspace register can be kept verbatim. -/
theorem oracle_clamp (h : m ≤ n) (a : ι → Fin n) (s : ι → ℂ) (j : Fin m) :
    oracle (fun i => clamp m (a i)) s j = oracle a s (Fin.castLE h j) := by
  simp only [oracle,sign_clamp h]

variable [Fintype ι]

/-- On the smaller input set all designated measurement events remain
disjoint and all success probabilities are unchanged. -/
theorem restriction (h : m ≤ n) (a : ι → Fin n) (s : ι → ℂ) {E : Fin n → Finset ι}
    (hd : Separated E) (hu : FixedSpaceQueryUpperBound (oracle a s) E 0 k) :
    Separated (fun j => E (Fin.castLE h j)) ∧
    FixedSpaceQueryUpperBound (oracle (fun i => clamp m (a i)) s)
      (fun j => E (Fin.castLE h j)) 0 k := by
  obtain ⟨he,ho,C,ψ,hC,hp,hq,hsol⟩ := hu
  refine ⟨fun j l hj => hd _ _ (fun e => hj (Fin.ext (congrArg (fun x : Fin n => x.val) e))),
    he,?_,C,ψ,hC,hp,hq,?_⟩
  · intro j
    rw [oracle_clamp h]
    exact ho _
  · intro j
    rw [oracle_clamp h]
    exact hsol _

/-- A single infeasibility certificate excludes all larger input sizes
and all shorter unitary comparison words on any finite basis. -/
theorem lower (h : m ≤ n) (hno : ¬ PaperSDP m k)
    (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {E : Fin n → Finset ι} (hd : Separated E) :
    FixedSpaceQueryLowerBound (oracle a s) E 0 (k+1) := by
  refine ⟨⟨le_rfl,zero_lt_one⟩,oracle_unitary a hs,?_⟩
  intro C ψ hu hp hsol
  by_contra he
  have hb : FixedSpaceQueryUpperBound (oracle a s) E 0 k :=
    ⟨⟨le_rfl,zero_lt_one⟩,oracle_unitary a hs,C,ψ,hu,hp,by omega,hsol⟩
  obtain ⟨he',hb'⟩ := restriction h a s hd hb
  exact hno (necessary _ hs he' hb')

end Qatlib.Papers.OrderedSearch06.MainResults.General
