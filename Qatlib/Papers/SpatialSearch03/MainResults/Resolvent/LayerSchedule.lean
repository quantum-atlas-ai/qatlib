/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AxisSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Composing parallel neighbor layers without any workspace

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- Execution in time order, with no extra tensor factors. -/
def applyLayers (L : List (EdgeLayer n d)) (ψ : QState (V n d)) :=
  L.foldl (fun v e => e.gate *ᵥ v) ψ

theorem applyLayers_append (L K : List (EdgeLayer n d)) (ψ : QState (V n d)) :
    applyLayers (L ++ K) ψ = applyLayers K (applyLayers L ψ) := by
  simp [applyLayers]

theorem applyLayers_normalized (L : List (EdgeLayer n d)) {ψ : QState (V n d)}
    (hψ : Normalized ψ) : Normalized (applyLayers L ψ) := by
  induction L generalizing ψ with
  | nil => exact hψ
  | cons e L ih => exact ih (normalized_applyGate e.unitary hψ)

theorem axis_layers (i : Fin d) (z : V n d) (f : QState (V n d))
    (hf : ∀ x, f (x + step n i) = f x) {k : ℕ} (hk : k < n) :
    ∃ L : List (EdgeLayer n d), L.length = k ∧
      applyLayers L (axisState i z f 0) = axisState i z f k := by
  induction k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    obtain ⟨L,hl,he⟩ := ih (by omega)
    refine ⟨L ++ [splitLayer i z hk],by simp [hl],?_⟩
    rw [applyLayers_append,he]
    exact split_transition i z f hk hf

/-- The coordinates in s are still fixed. On every other axis the state
has already been made uniform. -/
def pinned (s : Finset (Fin d)) (z : V n d) (a : ℂ) : QState (V n d) :=
  fun x => if ∀ i ∈ s, x i = z i then a else 0

omit [NeZero n] in
theorem pinned_invariant {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s)
    (z : V n d) (a : ℂ) (x : V n d) :
    pinned s z a (x + step n i) = pinned s z a x := by
  have h (j : Fin d) (hj : j ∈ s) : (x + step n i) j = x j := by
    have he : j ≠ i := by rintro rfl;exact hi hj
    simp [step,Pi.single_eq_of_ne he]
  have hh : (∀ j ∈ s, (x + step n i) j = z j) ↔ (∀ j ∈ s, x j = z j) :=
    ⟨fun he j hj => (h j hj).symm.trans (he j hj),fun he j hj => (h j hj).trans (he j hj)⟩
  simp only [pinned,hh]

theorem release_axis {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) (z : V n d) (a : ℂ) :
    ∃ L : List (EdgeLayer n d), L.length = n-1 ∧
      applyLayers L (pinned (insert i s) z a) = pinned s z (flatEntry n * a) := by
  have hn := NeZero.pos n
  obtain ⟨L,hl,he⟩ := axis_layers i z (pinned s z a) (pinned_invariant hi z a)
    (by omega : n-1 < n)
  have h0 : axisState i z (pinned s z a) 0 = pinned (insert i s) z a := by
    funext x
    rw [axis_initial]
    by_cases h : x i = z i <;> simp [pinned,h]
  refine ⟨L,hl,?_⟩
  rw [← h0,he]
  funext x
  rw [axis_final]
  simp [pinned,mul_ite]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
