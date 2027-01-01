/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise guarantees on all physical states for one recursive schedule sequence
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

variable {vs : List (Pair M → ℝ)} {t ε : ℝ}

/-- The input class expands monotonically with its height limit. -/
theorem enlarge {U : ℝ → Gate (Hilbert M)} {m n : ℝ} (hm : m ≤ n) :
    heightClass U t m ⊆ heightClass U t n := by
  apply closure_mono
  rintro _ ⟨v,rfl,hv⟩
  refine ⟨v,rfl,fun s hs => ?_⟩
  obtain ⟨w,he,hz⟩ := hv s hs
  exact ⟨w,he,fun a => (hz a).trans hm⟩

/-- Any fixed finite list has a finite, strictly positive
coefficient budget, including the zero Hamiltonian. -/
theorem finite_budget (vs : List (Pair M → ℝ)) : ∃ C : ℝ, 0 < C ∧ Bounded vs C := by
  induction vs with
  | nil => exact ⟨1,zero_lt_one,by simp [Bounded]⟩
  | cons v vs ih =>
    obtain ⟨C,hc,hv⟩ := ih
    refine ⟨max C (∑ a, |v a|),hc.trans_le (le_max_left _ _),fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl|h
    · exact le_max_right _ _
    exact (hv _ h).trans (le_max_left _ _)

/-- Every L² input can be approximated by a member of a fixed
finite height class. The approximant and height depend on the
input and its requested accuracy. -/
theorem dense_inputs {C δ : ℝ} (hc : 0 < C) (hv : Bounded vs C)
    (hd : 0 < δ) (f : Hilbert M) :
    ∃ z : Hilbert M, dist f z ≤ δ ∧ ∃ m : ℝ,
      ∀ U, Solves (terms vs).sum U → z ∈ heightClass U t m := by
  obtain ⟨v,he⟩ := Metric.denseRange_iff.mp (dense M) f δ hd
  let y := fun a => monomial M a v
  exact ⟨inclusion M v,he.le,‖y‖*inflation vs.length C t,fun U hu =>
    from_initial hc hv (norm_nonneg _) v (norm_le_pi_norm y) hu⟩

/-- At any fixed positive precision and time there is a single
sequence of subpolynomial recursive schedules. It eventually
meets the requested error on each L² input, with the threshold
allowed to depend on the input. This is pointwise in the input. -/
theorem all_inputs (hM : 0 < M) (hl : 0 < vs.length) (ht : 0 < t) (he : 0 < ε) :
    ∃ (C : ℝ) (w : ℕ → List (Gate (Hilbert M))), 0 < C ∧ Bounded vs C ∧
      (∀ᶠ m : ℕ in atTop, Schedule vs (depth M C m t (ε/2)) C m t (ε/2) (w m)) ∧
      (∀ α : ℝ, 0 < α → Tendsto (fun m : ℕ => ((w m).length:ℝ)/(m:ℝ)^α) atTop (𝓝 0)) ∧
      ∀ f : Hilbert M, ∀ᶠ m : ℕ in atTop, ∀ U, Solves (terms vs).sum U →
        ‖U t f - product (w m) f‖ ≤ ε := by
  obtain ⟨C,hc,hv⟩ := finite_budget vs
  obtain ⟨w,hw,hlim⟩ := recursive_limit hM hl hc hv ht (half_pos he)
  refine ⟨C,w,hc,hv,hw,hlim,fun f => ?_⟩
  obtain ⟨z,hz,a,ha⟩ := dense_inputs (t := t) hc hv (show 0 < ε/4 by positivity) f
  filter_upwards [hw,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop a)] with m hm hm' U hu
  exact (hm.nearby hu (enlarge hm' (ha U hu)) hz).trans (by linarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
