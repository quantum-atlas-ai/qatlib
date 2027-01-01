/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectOrder
public import Qatlib.Papers.RepeatedLind23.MainResults.DirectRun

@[expose] public section

/-!
# Explicit local degrees for every valid repeated-interaction count

Any pass count at least the collision threshold is allowed. The compiler
takes the smaller of two certified Taylor orders. This retains the
short-time estimate even when the uniform bound is conservative.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}

variable {n : ℕ} {t ε : ℝ}

/-- Choose the shorter of two separately justified polynomial truncations. -/
def cutoff (m n : ℕ) (ε s : ℝ) :=
  min (orderFor m n ε s) (Signal.degree s (tolerance m n ε / 2))

/-- The chosen order certifies the required per-use accuracy. -/
theorem cutoff_sufficient (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : ℝ) :
    Sufficient s (tolerance m n ε / 2) (cutoff m n ε s) := by
  unfold cutoff
  rcases min_choice (orderFor m n ε s) (Signal.degree s (tolerance m n ε / 2)) with h | h
  · rw [h]
    exact (order_bounds hm hn he he' s).1
  · rw [h]
    obtain ⟨h₁,h₂,_,h₃,_⟩ := degree_bounds s (half_pos (tolerance_pos hm hn he))
    exact ⟨h₁,h₂,h₃.trans (by gcongr; norm_num)⟩

/-- Degrees of all physical pulses, including the time dependence of the coupling. -/
def degrees (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ) (n : ℕ) (t ε : ℝ) :=
  fun i => cutoff m n ε (coefficientMass (weight m a (v i) (ω i) (t/n)) * (t/n))

/-- Increasing the number of passes is safe even though the actual interaction
Hamiltonian changes with the step length. -/
theorem passes {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Thermal.Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) (ht : 0 < t) (he : 0 < ε)
    (hs : count hm G V ω t ε ≤ n) :
    0 < n ∧ correspondenceError G (Thermal.baths G.ham V ω t n)
      (fun i => Thermal.state (p i)) t n ≤ ε/2 := by
  obtain ⟨hn,hτ,hb,_⟩ := Thermal.rounds_spec (C := Thermal.cost hm G V ω) ht (half_pos he)
  have hn' := hn.trans_le hs
  have hle : (Thermal.rounds t (Thermal.cost hm G V ω) (ε/2) : ℝ) ≤ n :=
    Nat.cast_le.mpr hs
  have hτ' := (div_le_div_of_nonneg_left ht.le (by positivity) hle).trans hτ
  refine ⟨hn',(Thermal.limiting_bounds hm h hp ω hn' ht hτ').1.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle)
    (Thermal.cost_nonneg hm G V ω)).trans hb

/-- For arbitrary physical lists and any sufficient pass count, the direct
compiler produces actual unitary words, exact counts, fresh preparations and
the channel estimates for both layouts. -/
theorem schedule {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : count hm G (fun i => (v i).op) ω t ε ≤ n) :
    0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
      Runs G a v p ω n t ε (degrees a v ω n t ε) w u := by
  obtain ⟨hn,hc⟩ := passes hm h hp ω ht he hs
  exact ⟨hn,run hm a ha v p ω hp ht he hn hc _ (fun _ => cutoff_sufficient hm hn he he' _)⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
