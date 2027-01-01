/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Moments
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Ceiling
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single recursive block at a controlled local occupation cutoff
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount

/-- Approximation at the input by a finite superposition of
local levels up to n. The discarded norm is at most δ. -/
def NearLow (n : ℕ) (δ : ℝ) (z : Hilbert M) :=
  ∃ v : Wave M, Low position momentum n v ∧ ‖v‖ ≤ 1 ∧ dist z (inclusion M v) ≤ δ

/-- A dimension-independent height budget for a single short arc. -/
def allowance (n : ℕ) := (2*(n:ℝ)+3)*3

/-- This allowance is positive even when the local level is zero. -/
theorem allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance;positivity

variable {vs : List (Pair M → ℝ)} {gs : List (Flow (Wave M))}
variable {U : ℝ → Gate (Hilbert M)} {C m t ε : ℝ}

/-- Uniform accuracy applies to every list of domain groups
whose generators are the prescribed summands in order. -/
theorem any_realization (hg : gs.map Flow.gen = terms vs) (hl : 0 < vs.length)
    (hc : 0 < C) (hv : Bounded vs C) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (he : 0 < ε) (hr : ε ≤ C*m*t) (k : ℕ)
    (hu : Solves (terms vs).sum U) (z : Hilbert M) (hz : z ∈ heightClass U t m) :
    ‖U t z - product (steps gs k (segments vs k C m t ε) t) z‖ ≤ ε := by
  obtain ⟨_,X,γ,_,hx,hi,hB⟩ := realization hc hv
  have hgs : gs.length = vs.length := by
    simpa only [terms,List.length_map] using congrArg List.length hg
  have hi' : Invariant gs X (closing vs C) γ := by
    refine ⟨?_,hi.skew,hi.rows,by rw [hg,hx]⟩
    intro g h
    apply closing_active
    rw [← hg]
    exact List.mem_map.mpr ⟨g,h,rfl⟩
  have hN : Nonempty (Slot vs) := ⟨Sum.inr ⟨0,hl⟩⟩
  rw [← hx] at hu
  have hw := hi'.uniform hu.back hB (by positivity) (by positivity) ht
    (by rwa [hgs]) k he hr
  dsimp only at hw
  rw [hgs] at hw
  exact uniform_transfer hc.le hv hm hu hw z hz

/-- A single block of the original repeated word is accurate
on any near-cutoff input at its own start. The precision loss
from the tail is twice its Hilbert norm. -/
theorem low_block (hg : gs.map Flow.gen = terms vs) (hl : 0 < vs.length)
    (hc : 0 < C) (hv : Bounded vs C) (ht : 0 < t)
    (he : 0 < ε) {n k r : ℕ} (hy : ε ≤ C*allowance n*t) (hr : 0 < r)
    (hs : r = segments vs k C (allowance n) t ε)
    (hu : Solves (terms vs).sum U) {z : Hilbert M} {δ : ℝ} (hz : NearLow n δ z) :
    ‖U (t/r) z - product (steps gs k 1 (t/r)) z‖ ≤ ε/r + 2*δ := by
  have hm := allowance_pos n
  have hp : sourceSegmentReal (k+1) vs.length (4*C) (C*allowance n) t ε ≤ r := by
    rw [hs]
    exact Nat.le_ceil _
  have ho : segments vs k C (allowance n) (t/r) (ε/r) = 1 :=
    one_segment hl (by positivity) (by positivity) ht he hy hr hp
  have hi : inflation vs.length C (t/r) ≤ 3 :=
    small_inflation hl (by positivity) (by positivity) ht he hy hr hp
  obtain ⟨v,hlow,hn,hd⟩ := hz
  have hv' (a : Pair M) := low_height (canonical M) hlow hn a.1 a.2
  have hb := from_initial (t := t/r) (m := 2*(n:ℝ)+3) hc hv (by positivity) v hv' hu
  have hz' : inclusion M v ∈ heightClass U (t/r) (allowance n) :=
    enlarge (mul_le_mul_of_nonneg_left hi (by positivity)) hb
  have he' : ε/r ≤ C*allowance n*(t/r) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hy (by positivity)
  have hw := any_realization hg hl hc hv hm.le (by positivity) (by positivity) he' k hu _ hz'
  rw [ho] at hw
  exact perturbation _ _ hw hd

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
