/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.WrappedSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching pulse costs on the common-domain input family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Trajectory

/-- The same circuit also works on all coherent superpositions
of the resolved input vectors. -/
theorem resolved_span (k m : ℕ)
    (hz : z ∈ Submodule.span ℂ (state '' Iio m)) :
    product (resolved k m) z = evolution clock z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,hn,rfl⟩ := hx
    exact resolved_exact k hn
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,hx]

/-- At the chosen fixed time a recursive schedule of any fixed
order and an all-products lower bound have matching growth.
The upper list is exact on the selected packet. -/
theorem channel_cost (n k : ℕ) :
    (∀ G ∈ resolved k (n+1), Legal G) ∧
    ((resolved k (n+1)).length:ℝ) = 32*(5:ℝ)^k*resolution n^4 ∧
    product (resolved k (n+1)) (state n) = evolution clock (state n) ∧
    ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) →
      ∀ c : ℂ, ‖c‖ = 1 →
        ‖c • evolution clock (state n) - product xs (state n)‖ ≤ 1/16 →
          resolution n^4/8 ≤ (xs.length:ℝ) := by
  refine ⟨resolved_legal _ _,?_,resolved_exact _ (Nat.lt_succ_self _),
    fun xs h _ hc he => lower n xs h hc he⟩
  rw [resolved_length _ (by omega),resolution]
  push_cast
  rfl

/-- In terms of the measured height, the true number of
pulses on this family grows linearly. The upper bound uses
the literal four-factor symmetric block. Both readings of the
height give the same order of growth. -/
theorem linear_height (n : ℕ) (hm : 0 < m) :
    let xs := resolved 0 (n+1)
    (∀ G ∈ xs, Legal G) ∧
    product xs (state n) = evolution clock (state n) ∧
    speed * (xs.length:ℝ) ≤ 64*heightAt n m ∧
    ∀ ys : List (Gate Space), (∀ G ∈ ys, Legal G) →
      ∀ c : ℂ, ‖c‖ = 1 →
        ‖c • evolution clock (state n) - product ys (state n)‖ ≤ 1/16 →
          heightAt n m ≤ 8*cap*ys.length := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := channel_cost n 0
  have h₅ : speed/2*resolution n^4 ≤ heightAt n m ∧ heightAt n m ≤ cap*resolution n^4 := by
    rw [height_eq]
    exact height_scale (resolution_ge n) hm
  refine ⟨h₁,h₃,?_,fun ys h c hc he => ?_⟩
  · rw [h₂,pow_zero]
    linarith only [h₅.1]
  linarith only [h₅.2,mul_le_mul_of_nonneg_left (h₄ ys h c hc he) (zero_le_one.trans cap_one)]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
