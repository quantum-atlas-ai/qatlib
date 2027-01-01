/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Limit
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subpolynomial precision cost over all physical recursive orders

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- For every positive tolerance the minimum over the concrete
recursive family has a realizing order and repetition count. Every
positive power of inverse precision eventually outgrows this minimum.
No optimization of k-dependent constants is assumed. -/
theorem minimum_cost (hU : Generated X U) (hz : Along U v z (Icc 0 t)) (ht : 0 ≤ t)
    {ps : List (Pulse D)} (hx : X = (ps.map Pulse.gen).sum)
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hm : ∀ p ∈ ps, p.gen ∈ hull H) :
    (∀ ε : ℝ, 0 < ε → ∃ k r : ℕ, Accurate ps U v t ε k r ∧
      (sequence ps k r t).length = leastCost ps U v t ε) ∧
    ∀ α : ℝ, 0 < α →
      Tendsto (fun ε => (leastCost ps U v t ε:ℝ) * ε^α) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := lie_control hx hs hc hm
  refine ⟨fun _ he => attained hU hz ht hx h₁ he, fun _ ha => subpower ?_ ha⟩
  intro k
  obtain ⟨K,_,hK⟩ := precision hU hz ht hx h₁ k
  refine ⟨K,fun ε he hu => ?_⟩
  obtain ⟨r,hr,hd⟩ := hK ε he hu
  have hb : leastCost ps U v t ε ≤ (sequence ps k r t).length :=
    Nat.sInf_le (s := costs ps U v t ε) ⟨k,r,hr,rfl⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
    (Real.rpow_nonneg he.le _)).trans hd

/-- An upper bound on every individual positive exponent also
implies the same precision limit for the minimal count under a broader
allowed family that contains all the concrete recursive lists. -/
theorem broader {ps : List (Pulse D)} {t : ℝ} {cost : ℝ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ k r : ℕ, Accurate ps U v t ε k r →
      cost ε ≤ (sequence ps k r t).length)
    (ha : ∀ ε : ℝ, 0 < ε → leastCost ps U v t ε ∈ costs ps U v t ε)
    {α : ℝ} (hl : Tendsto (fun ε => (leastCost ps U v t ε:ℝ) * ε^α)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (cost ε:ℝ) * ε^α) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    obtain ⟨k,r,hr,he⟩ := ha _ hp
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((h _ hp k r hr).trans_eq he))
      (Real.rpow_nonneg hp.le _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
