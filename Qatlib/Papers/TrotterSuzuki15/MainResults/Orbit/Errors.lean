/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Peel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform Taylor error for the actual unitary word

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

/-- Uniform remainder on all states of the one prescribed trajectory.
The expansion never applies a raw generator to a partially executed
physical pulse sequence. -/
theorem word_error (hU : Generated X U) (hz : Along U v z (Icc a b))
    (hab : a ≤ b) {ps : List (Pulse D)} (hs : ∀ p ∈ ps, ControlledBy X p.gen)
    {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t : ℝ, 0 ≤ t →
      ‖applyList ps t (z s) - polynomial (jets (ps.map Pulse.gen)) n t (z s)‖ ≤ C * t^n := by
  induction ps with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro s _ t _
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [List.map_nil,empty_polynomial,zero_mul]
    change ‖(z s : Completion D) - z s‖ ≤ 0
    rw [sub_self,norm_zero]
  | cons p ps ih =>
    have hp := hs p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, ControlledBy X q.gen :=
      fun q hq => hs q (List.mem_cons_of_mem _ hq)
    have hj (j : ℕ) : ControlledBy X (jets (ps.map Pulse.gen) j) := by
      apply controlled_jets
      intro A hA
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hA
      exact hps q hq
    obtain ⟨C,hc,he⟩ := ih hps
    choose K hk hd using fun j => ((hp.power (n-j)).mul (hj j)).bound hU hz hab
    refine ⟨C + ∑ j ∈ Finset.range n, K j,
      add_nonneg hc (Finset.sum_nonneg fun j _ => hk j),?_⟩
    intro s h' t ht
    rw [add_mul,List.map_cons,apply_cons]
    let q := polynomial (jets (ps.map Pulse.gen)) n t (z s)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.act t q) _).trans
      (add_le_add ?_ (remove_first p _ n (z s) ht (K := K) (fun j _ => hd j s h')))
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact he s h' t ht

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
