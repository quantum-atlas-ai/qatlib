/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Shared
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two overlapping neighborhoods at depth one

First integrate the private neighbors of one endpoint. Interchange the
endpoints and integrate the other private neighbors. This leaves only
their common neighbors and gives all three cases of Eq. (32).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions

/-- The parity times the product of both phase fans. -/
def pair (γ : ℝ) (u v : V) (s t : Finset V) : ℂ :=
  avg fun x => (sgn (x u) (x v) : ℂ) * (fan γ u s x * fan γ v t x)

/-- The observed edge is unordered. -/
theorem pair_symm (γ : ℝ) (u v : V) (s t : Finset V) :
    pair γ u v s t = pair γ v u t s := by
  unfold pair
  congr 1
  funext x
  rw [Message.sgn_symm,mul_comm (fan γ u _ _)]

/-- Exclusive neighbors at the first endpoint each supply an ordinary
cosine, independently of all phases incident on the second. -/
theorem split_pair (γ : ℝ) (s t : Finset V) (hu : u ∉ s) (hv : v ∉ s) :
    pair γ u v s t =
      (Real.cos γ : ℂ)^(s \ t).card * pair γ u v (s ∩ t) t := by
  let f := fun x : V → Bool =>
    (sgn (x u) (x v) : ℂ) * (fan γ u (s ∩ t) x * fan γ v t x)
  have eq (x : V → Bool) : fan γ u s x =
      fan γ u (s ∩ t) x * fan γ u (s \ t) x := by
    have hd : Disjoint (s ∩ t) (s \ t) := by
      rw [Finset.disjoint_left]
      exact fun i hi ht => (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mp hi).2
    rw [← fan_union γ u hd]
    congr 1
    ext i
    simp
    tauto
  have hx : (fun x : V → Bool => (sgn (x u) (x v) : ℂ) *
      (fan γ u s x * fan γ v t x)) = fun x => f x * fan γ u (s \ t) x := by
    funext x
    rw [eq]
    unfold f
    ring
  unfold pair
  rw [hx]
  refine fan_average γ _ (fun hj => hu (Finset.mem_sdiff.mp hj).1) f ?_
  intro i hi x
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hi
  have hiu : i ≠ u := fun e => hu (e ▸ hs)
  have hiv : i ≠ v := fun e => hv (e ▸ hs)
  have hn : i ∉ s ∩ t := fun h => ht (Finset.mem_inter.mp h).2
  unfold f
  rw [fan_fixed γ hiu hn,fan_fixed γ hiv ht]
  simp [toggle,hiu.symm,hiv.symm]

/-- The two-flip readout for arbitrary degrees and common-neighbor
count. Each neighbor set excludes both marked endpoints. -/
theorem two_flip (γ : ℝ) (h : u ≠ v) (s t : Finset V) (hu : u ∉ s) (hv : v ∉ s)
    (ht : u ∉ t) (hw : v ∉ t) :
    pair γ u v s t = (Real.cos γ : ℂ)^((s \ t).card + (t \ s).card) *
      (((Real.cos (2*γ) : ℂ)^(s ∩ t).card - 1) / 2) := by
  have he : t ∩ (s ∩ t) = s ∩ t := by ext; simp
  have hd : t \ (s ∩ t) = t \ s := by ext; simp
  rw [split_pair γ s t hu hv,pair_symm,split_pair γ t (s ∩ t) hw ht,he,hd,
    pair_symm γ v u,← mul_assoc,← pow_add]
  rw [pair,shared_average γ h _ (fun m => hu (Finset.mem_inter.mp m).1)
    (fun m => hv (Finset.mem_inter.mp m).1)]

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
