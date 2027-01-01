/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Residues
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A coefficient-only sign test for paired real specializations

All real variables eliminated here range over [0,1]. In particular the
two outer boundaries need only the ordinary evaluations at 0 and 1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Polynomial
open scoped Classical

variable {R : Type} [CommRing R]

/-- The two specialized lists have matching real sign cells whenever
the two parameters agree on a fixed finite test list. -/
def Chart (s : Finset R[X]) : Prop :=
  ∃ t : Finset R, ∀ u v : R →+* ℝ, Tests t u v →
    Aligned s (atPoint u) (atPoint v) 0 1 0 1

/-- A specialized polynomial is continuous in the real coordinate. -/
theorem at_continuous (u : R →+* ℝ) (p : R[X]) : Continuous (atPoint u p) :=
  (show Differentiable ℝ (atPoint u p) from fun x =>
    ((p.map u).hasDerivAt x).differentiableAt).continuous

/-- Specialization gives a differentiable real function. -/
theorem at_differentiable (u : R →+* ℝ) (p : R[X]) : Differentiable ℝ (atPoint u p) :=
  fun x => ((p.map u).hasDerivAt x).differentiableAt

/-- The formal derivative specializes to the real derivative. -/
theorem at_derivative (u : R →+* ℝ) (p : R[X]) :
    atPoint u (derivative p) = deriv (atPoint u p) := by
  ext x
  unfold atPoint
  rw [← derivative_map, Polynomial.deriv]

/-- Specialization on the two outer endpoints requires no real root. -/
theorem endpoints (p : R[X]) (u : R →+* ℝ) :
    atPoint u p 0 = u (p.eval 0) ∧ atPoint u p 1 = u (p.eval 1) := by
  simp only [atPoint, eval_map, ← eval₂_hom, map_zero, map_one, and_self]

/-- Constant tests require only their constant coefficients. -/
theorem chart_zero (s : Finset R[X]) (hs : ∀ p ∈ s, p.natDegree ≤ 0) : Chart s := by
  refine ⟨s.image (fun p => p.coeff 0), fun u v h => ?_⟩
  have e (x y : ℝ) : Agree s (atPoint u) (atPoint v) x y := by
    intro p hp
    have ht := h _ (Finset.mem_image_of_mem (fun p => p.coeff 0) hp)
    rw [eq_C_of_natDegree_le_zero (hs _ hp)]
    simpa [atPoint] using ht
  exact .one zero_lt_one zero_lt_one (e _ _) (e _ _) (fun x _ y _ => e x y)

/-- Reduce insertion of a degree d+1 test to insertion of finitely many
tests of degree at most d and comparisons in the coefficient ring. -/
theorem chart_step (s : Finset R[X]) (p : R[X]) (d : ℕ)
    (hs : ∀ q ∈ s, q.natDegree ≤ d + 1) (hp : p.natDegree ≤ d + 1)
    (ih : ∀ a : Finset R[X], (∀ q ∈ a, q.natDegree ≤ d) → Chart (s ∪ a)) :
    Chart (insert p s) := by
  let b := insert (derivative p) s
  have hder : (derivative p).natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  have hb : ∀ q ∈ b, q.natDegree ≤ d + 1 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hder.trans d.le_succ
    exact hs q hq
  obtain ⟨t,a,ha,hr⟩ := residues p b (d+1) hb
  have hc : Chart (b ∪ a) := by
    rw [show b ∪ a = s ∪ insert (derivative p) a by ext; simp [b]]
    refine ih _ fun q hq => ?_
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hder
    exact Nat.le_of_lt_succ (ha q hq)
  obtain ⟨k,hk⟩ := hc
  refine ⟨insert (p.eval 0) (insert (p.eval 1) (t ∪ k)), fun u v h => ?_⟩
  have ht : Tests t u v := h.restrict (by intro x hx; simp [hx])
  have he : Tests k u v := h.restrict (by intro x hx; simp [hx])
  have l : Same (atPoint u p 0) (atPoint v p 0) := by
    rw [(endpoints p u).1, (endpoints p v).1]
    exact h _ (by simp)
  have r : Same (atPoint u p 1) (atPoint v p 1) := by
    rw [(endpoints p u).2, (endpoints p v).2]
    exact h _ (by simp)
  have h₁ := project_cuts (hk u v he) (at_continuous u) (show b ⊆ b ∪ a from Finset.subset_union_left)
  have h₂ := insert_test h₁ (at_differentiable u p) (at_differentiable v p)
    (Finset.mem_insert_self _ _) (at_derivative u p) (at_derivative v p)
    (fun x y => hr u v x y ht) l r
  exact project h₂ (at_continuous u) (Finset.insert_subset_insert p (Finset.subset_insert _ _))

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
