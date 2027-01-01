/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SlowDriver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure for any common pre-processing, hopping rate and search clock

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


omit [DecidableEq V] in
/-- If a large measured amplitude requires a large starting coordinate,
normalization bounds the count of such marks. -/
theorem initial_cost (he : 0 < ε) (hψ : ‖ψ‖ = 1) {P : V → Prop}
    (hp : ∀ i, P i → ε ≤ ‖ψ i‖) : tally P * ε^2 ≤ 1 := by
  have ht (i : V) : (if P i then (1:ℝ) else 0)*ε^2 ≤ ‖ψ i‖^2 := by
    split
    · next h => rw [one_mul]; exact pow_le_pow_left₀ he.le (hp i h) _
    · rw [zero_mul]; positivity
  rw [tally,Finset.sum_mul]
  exact (Finset.sum_le_sum fun i _ => ht i).trans_eq (by
    rw [← EuclideanSpace.norm_sq_eq,hψ,one_pow])

/-- The low-rate case even allows an arbitrarily long wait. -/
theorem slow_marks (he : 0 < ε) (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ (G : Sample m) (γ T : ℝ) (ψ : EuclideanSpace ℂ (Site m)),
      Ready m G b → |γ*degree m| ≤ 1/4 → ‖ψ‖ = 1 →
      tally (fun i => ε ≤ amplitude G γ T ψ i) < a*nodes m := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp nodes_limit
  filter_upwards [eventually_gt_atTop 0,
    hu.eventually (eventually_gt_atTop (1/((ε/2)^2*a))),
    width_limit.eventually_le_const (show 0 < ε/40 by positivity)] with m hm hn hw
  intro G γ T ψ hg hγ hψ
  have hr : ρ (Fintype.card (Site m)) ≤ widthAt m := by
    rw [Fintype.card_fin]
    exact uniform_small hm
  have hx : ∀ i, ε ≤ amplitude G γ T ψ i → ε/2 ≤ ‖ψ i‖ :=
    fun i hi => by linarith [slow_amplitude hg.free (degree_pos hm) hr hψ hγ T i]
  have ht := initial_cost (half_pos he) hψ (P := fun i => ε ≤ amplitude G γ T ψ i) hx
  have hb : 1 < (nodes m:ℝ)*((ε/2)^2*a) := (div_lt_iff₀ (by positivity)).mp hn
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (ε/2))
  linarith

/-- With high probability over the graph, no choice of a common
unit vector, real rate and clock of order at most √n can succeed
with constant amplitude on a positive fraction of the marks. -/
theorem sparse_marks (hc : 0 < C) (he : 0 < ε) (ha : 0 < a) :
    Frequent (fun m G => ∀ (γ T : ℝ) (ψ : EuclideanSpace ℂ (Site m)), ‖ψ‖ = 1 →
      0 ≤ T → T ≤ C*Real.sqrt (nodes m) →
      tally (fun i => ε ≤ amplitude G γ T ψ i) < a*nodes m) := by
  obtain ⟨b,hb,hf⟩ := fast_marks hc he ha
  apply (ready hb).implies
  filter_upwards [hf,slow_marks (b := b) he ha] with m hm hl
  intro G hg γ T ψ hψ ht hu
  rcases le_total (1/4) |γ*degree m| with h|h
  · exact hm G γ T ψ hg h hψ ht hu
  exact hl G γ T ψ hg h hψ

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
