/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Trimming
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Radius

@[expose] public section

/-!
# Exact clipping of one mixer and one cost layer

A mixer only uses the current sites. Pulling an observable through
the cost layer requires every edge touching one of those sites and
introduces the opposite endpoints. Both statements hold as matrix
equalities, before evaluating in any state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
open SimpleGraph

variable {p k D : ℕ} {E : Finset (Sym2 V)}

/-- Mixer on only the given sites. -/
def mixAt (t : ℝ) (S : Finset V) := evolve t (∑ i ∈ S, bitX i)

/-- Cost evolution for a specified set of edges. -/
def driveAt (t : ℝ) (D : ℕ) (E : Finset (Sym2 V)) :=
  evolve t (driver (scaledCost D E))

theorem mix_support (t : ℝ) (S : Finset V) : ActsOn S (mixAt t S) :=
  (ActsOn.sum bitX _ (fun _ h => ActsOn.on_x h)).evolution t

theorem mix_trim (t : ℝ) (h : ActsOn S A) :
    pull (evolve t (mixer V)) A = pull (mixAt t S) A :=
  trim_evolution bitX t (Finset.subset_univ S) bitX_hermitian bitX_comm
    (fun i _ hi => (h i hi).1.symm)

theorem pair_support (hu : u ∈ S) (hv : v ∈ S) (D : ℕ) :
    ActsOn S (driver (interaction D s(u,v))) := by
  rw [interaction_driver]
  have h := (ActsOn.on_z hu).mul (ActsOn.on_z hv)
  exact fun _ hi => ⟨(h _ hi).1.smul_right _,(h _ hi).2.smul_right _⟩

variable {G : SimpleGraph V} [G.LocallyFinite]

theorem driver_support (u v : V) (p D : ℕ) :
    ActsOn (sitesAt G p u v) (driver (scaledCost D (treeEdges G p u v))) := by
  rw [scaled_driver]
  apply ActsOn.sum
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    exact pair_support (tree_ends h).1 (tree_ends h).2 D

theorem drive_support (t : ℝ) (u v : V) (p D : ℕ) :
    ActsOn (sitesAt G p u v) (driveAt t D (treeEdges G p u v)) :=
  (driver_support u v p D).evolution t

/-- Drop all interactions missing the current radius-`k` sites. -/
theorem drive_trim (t : ℝ) (D : ℕ) (h : ActsOn (sitesAt G k u v) A)
    (he : ∀ e ∈ E, e ∈ G.edgeSet) (hs : treeEdges G (k+1) u v ⊆ E) :
    pull (driveAt t D E) A = pull (driveAt t D (treeEdges G (k+1) u v)) A := by
  rw [driveAt,driveAt,scaled_driver,scaled_driver]
  refine trim_evolution _ t hs (fun _ => driver_hermitian _)
    (fun _ _ => diagonal_comm _ _) ?_
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hm hn
    have hxy : G.Adj x y := he _ hm
    have hx : x ∉ sitesAt G k u v := fun hx => hn (incident hx hxy)
    have hy : y ∉ sitesAt G k u v := fun hy => hn (Sym2.eq_swap ▸ incident hy hxy.symm)
    rw [interaction_driver]
    exact ((h x hx).2.symm.mul_right (h y hy).2.symm).smul_right _

/-- The clipped layer for a measurement still `k` subsequent layers
away. The first unitary applied is the truncated cost. -/
def localStep (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (k D : ℕ) (β γ : ℝ) :=
  mixAt β (sitesAt G k u v) * driveAt γ D (treeEdges G (k+1) u v)

theorem localStep_support (D : ℕ) (β γ : ℝ) (h : ActsOn (sitesAt G k u v) A) :
    ActsOn (sitesAt G (k+1) u v) (pull (localStep G u v k D β γ) A) := by
  rw [localStep,pull_mul]
  exact (drive_support _ _ _ _ _).pull (((mix_support β _).pull h).mono
    (fun x hx => sitesAt_mono (Nat.le_succ k) x hx))

theorem step_trim (D : ℕ) (β γ : ℝ) (h : ActsOn (sitesAt G k u v) A)
    (he : ∀ e ∈ E, e ∈ G.edgeSet) (hs : treeEdges G (k+1) u v ⊆ E) :
    pull (step β γ (scaledCost D E)) A = pull (localStep G u v k D β γ) A := by
  rw [step,localStep,pull_mul,pull_mul,mix_trim β h]
  exact drive_trim γ D ((mix_support β _).pull h) he hs

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
