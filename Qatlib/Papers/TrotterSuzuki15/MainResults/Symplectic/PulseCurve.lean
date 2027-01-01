/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Reach
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Control
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Velocity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact local product of admissible pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


variable {G : J → Flow D} {A : J → Vector J →L[ℝ] Vector J}

/-- The velocity matrix computes the actual strong derivative
of the ordered pulse product, with transported directions placed
on the output side. -/
theorem pulses_along [DecidableEq J] (hg : ∀ i, (G i).gen = H i)
    (hs : ∀ i, Stable (G i) H)
    (ha : ∀ i x, decode H (A i x) = ad (G i).gen (decode H x))
    {a : ℝ → Vector J} {d : Vector J} {t : ℝ} (hd : HasDerivAt a d t) (is : List J) :
    Along (fun s => pulses G is (a s)) t (decode H (speed A is (a t) d)) := by
  induction is with
  | nil =>
    intro v
    simp only [pulses,speed,_root_.zero_apply,map_zero,LinearMap.zero_apply]
    exact hasDerivAt_const t _
  | cons i is ih =>
    rw [speed_cons,map_add,map_smul,decode_single,← hg,← transport (hs i) (ha i)]
    exact pulse_product (G i) (hasDerivAt_pi.mp hd i) ih

/-- A finite set of implementable directions spanning a Lie
algebra produces a local strong solution for every element.
A single fixed pulse list suffices on the whole neighborhood. -/
theorem pulse_curve {S : Set (Operator D)} {V : Submodule ℝ (Operator D)}
    (h : Family V) {Y : Operator D} (hy : Y ∈ V)
    (he : hull (fun i => (G i).gen) = V)
    {n : J → ℕ} (hw : ∀ i t, Written S (n i) ((G i).act t)) :
    ∃ (W : ℝ → Gate D) (m : ℕ), W 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Along W t Y) ∧ ∀ s, Written S m (W s) := by
  classical
  let F := fun i => (G i).gen
  have hs (i) : Stable (G i) F := h.stable (he ▸ hull_mem F i) he
  choose B hb using fun i => generator_matrix (hs i)
  rw [← he] at hy
  obtain ⟨x,rfl⟩ := represented (H := F) hy
  let js : List J := Finset.univ.toList
  obtain ⟨a,ha,hv⟩ := velocity_curve (speed B js) (speed_origin B) (speed_smooth B js) x
  refine ⟨fun t => pulses G js (a t),(js.map n).sum,?_,?_,fun t => pulses_written hw js (a t)⟩
  · simp only [ha,pulses_zero]
  filter_upwards [hv] with t ht
  obtain ⟨d,hd,heq⟩ := ht
  rw [← heq]
  exact pulses_along (fun _ => rfl) hs hb hd js

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
