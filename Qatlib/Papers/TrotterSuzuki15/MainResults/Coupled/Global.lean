/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Subdivision
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical existence, uniqueness and exact products for every real duration
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

open UniformSpace (Completion)
variable {W : ℝ → Gate D} {Y : Operator D}

/-- On the original short arc the subdivided path has the same
action, since a single interval is a permissible subdivision. -/
theorem Short.local_eq (h : Short W Y) {t : ℝ} (ht : |t| ≤ 1/2) :
    joined W t = W t := by
  have hn : Fits t 1 := ⟨by decide,by simp only [Nat.cast_one];linarith⟩
  simpa only [Nat.cast_one,div_one,pow_one] using h.joined_eq hn

/-- A common sufficiently fine subdivision of three times shows
that the joined path is a group on the entire real line. -/
theorem Short.joined_add (h : Short W Y) (s t : ℝ) :
    joined W (s+t) = joined W s * joined W t := by
  let n := slices s + slices t + slices (s+t)
  have hs : Fits s n := (slices_fit _).mono (by unfold n;omega)
  have ht : Fits t n := (slices_fit _).mono (by unfold n;omega)
  have hh : Fits (s+t) n := (slices_fit _).mono (by unfold n;omega)
  have hsum := hh.small
  rw [add_div] at hsum
  have hc : Commute (W (s/n)) (W (t/n)) := by
    change W (s/n) * W (t/n) = W (t/n) * W (s/n)
    rw [← h.add hs.small ht.small hsum,← h.add ht.small hs.small
      (by rw [add_comm];exact hsum),add_comm]
  rw [h.joined_eq hh,h.joined_eq hs,h.joined_eq ht,add_div,h.add hs.small ht.small hsum,hc.mul_pow]

/-- A local isometric solution produces an actual generator flow
for every signed time, without assuming the target group exists. -/
def globalFlow (W : ℝ → Gate D) (Y : Operator D) (h : Short W Y) : Flow D where
  gen := Y
  act := joined W
  zero := by intro v;rw [h.local_eq (by norm_num),h.1];rfl
  add := by intro s t v;rw [h.joined_add];rfl
  origin := by
    intro v
    have hd := h.2 0 (by norm_num) v
    rw [h.1] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with s hs
    rw [h.local_eq (by
      have he := Metric.mem_ball.mp hs
      rw [Real.dist_eq,sub_zero] at he
      exact he.le)]

/-- A uniform bound on the local physical implementation gives a
global count on the exact unique full-space evolution. -/
theorem Short.execute (h : Short W Y) {S : Set (Operator D)} {n : ℕ}
    (hw : ∀ t, Written S n (W t)) (t : ℝ) :
    (∃! U, Generated Y U) ∧
    ∃ w : List (Gate (Completion D)), w.length ≤ slices t * n ∧
      (∀ G ∈ w, Physical S G) ∧ ∀ U, Generated Y U → product w = U t := by
  let g := globalFlow W Y h
  have hy : g.gen = Y := rfl
  have he : Written S (slices t*n) (g.act t) := (hw _).pow _
  obtain ⟨w,hn,hp,heq⟩ := he.physical
  refine ⟨⟨fun s => extend (g.act s),g.generated,fun U hU => ?_⟩,w,hn,hp,fun U hU => ?_⟩
  · rw [← hy] at hU
    exact hU.unique
  rw [← hy] at hU
  rw [hU.unique]
  exact heq

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
