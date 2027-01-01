/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The dense common domain in a fixed direct sum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}


/-- Resolution of channel n. Each positive scale appears in
the same fixed representation, prior to selecting the input. -/
def resolution (n : ℕ) := (n:ℝ)+1

/-- Every component lies in the range of the one-channel theorem. -/
theorem resolution_ge (n : ℕ) : 1 ≤ resolution n := by unfold resolution; simp

/-- The fixed sequence of wrapped-phase spacings. -/
def width (n : ℕ) := spacing (resolution n)

/-- Strict positivity of each spacing. -/
theorem pos (n : ℕ) : 0 < width n := (valid (resolution_ge n)).1

/-- All widths are at most one. -/
theorem small (n : ℕ) : width n ≤ 1 := (valid (resolution_ge n)).2

/-- Common invariant algebraic domain for the infinitesimal
operators, with only finitely many populated test channels. -/
abbrev Domain := Π₀ n : ℕ, Test (width n)

/-- The canonical inclusion of the common domain into the
single physical Hilbert direct sum. -/
def embed : Domain →ₗ[ℂ] Space :=
  DFinsupp.lsum ℂ (fun n => (channel n).toLinearMap.comp (includeTest (width n)))

/-- Exact embedding of a single test channel. -/
theorem embed_one (n : ℕ) (w : Test (width n)) :
    embed (DFinsupp.single n w) = channel n (includeTest (width n) w) :=
  DFinsupp.lsum_single _ _ _ _

/-- The natural restriction of an embedded test to channel n. -/
theorem embed_eval (w : Domain) (n : ℕ) : embed w n = includeTest (width n) (w n) := by
  induction w using DFinsupp.induction with
  | h0 => rw [map_zero,DFinsupp.zero_apply,map_zero];rfl
  | ha i b w _ _ ih =>
    rw [map_add,embed_one]
    change channel i (includeTest _ b) n + embed w n =
      includeTest _ ((DFinsupp.single i b : Domain) n + w n)
    rw [ih,map_add]
    by_cases h : n = i
    · subst n
      rw [channel_self,DFinsupp.single_eq_same]
    rw [channel_other h,DFinsupp.single_eq_of_ne h,map_zero]

/-- No two test vectors give the same physical state. -/
theorem embed_injective : Function.Injective embed := by
  intro x y h
  apply DFinsupp.ext
  intro n
  have hh := congrArg (fun v : Space => v n) h
  change embed x n = embed y n at hh
  rw [embed_eval,embed_eval] at hh
  exact Subtype.ext (UniformSpace.Completion.coe_injective _ hh)

/-- A complex subspace approximating each single-channel
vector is dense in the full direct sum. -/
theorem dense_of_channels (F : Submodule ℂ Space)
    (h : ∀ n a, channel n a ∈ F.topologicalClosure) : Dense (F : Set Space) := by
  intro v
  exact F.isClosed_topologicalClosure.mem_of_tendsto (expansion v)
    (Eventually.of_forall (fun s => F.topologicalClosure.sum_mem (fun i _ => h i (v i))))

/-- The common algebraic domain is dense for this single,
fixed choice of all channels. -/
theorem dense : DenseRange embed := by
  apply dense_of_channels (LinearMap.range embed)
  intro n a
  refine (ambient_dense (pos n)).induction_on
    (p := fun x => channel n x ∈ (LinearMap.range embed).topologicalClosure) a
    ((LinearMap.range embed).isClosed_topologicalClosure.preimage (channel n).continuous) ?_
  intro w
  exact subset_closure ⟨DFinsupp.single n w,embed_one n w⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
