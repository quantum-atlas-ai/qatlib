/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spatial search with a single rate on almost all labelled graphs

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- On the dense range, formula (4) is valid with an additive o(1)
error uniformly in both the marked vertex and the full time window. -/
theorem dense_curve (h : DenseRange f) (T : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i : Fin n, ∀ t : ℝ, 0 ≤ t → t ≤ T*Real.sqrt n →
        |hit G i (1/((n:ℝ)*(f n:ℝ))) t - Real.sin (t/Real.sqrt n)^2| ≤ e n) := by
  refine ⟨fun n => windowError n (f n) T,h.window T,?_⟩
  apply h.high.tested.mono
  filter_upwards [eventually_gt_atTop 0,h.1,depth_eventually] with n hn hd hk
  intro G hG i t ht hu
  apply le_trans _ (curve_window hn (f n) hu)
  simpa only [Fintype.card_fin,scale] using
    hG.graph_curve (by simpa) (by simpa) i ht

/-- The author-selected γ=1/(np) and T=π√n/2 work for all marks at
once in this range, with no knowledge of the marked vertex. -/
theorem dense_success (h : DenseRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i : Fin n, 1-e n ≤
        hit G i (1/((n:ℝ)*(f n:ℝ))) (Real.pi/2*Real.sqrt n)) := by
  obtain ⟨e,he,hv⟩ := dense_curve h (Real.pi/2)
  refine ⟨e,he,hv.mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro G hG i
  have hu := hG i (Real.pi/2*Real.sqrt n) (by positivity) le_rfl
  rw [mul_div_cancel_right₀ _ (by positivity),Real.sin_pi_div_two,one_pow,abs_le] at hu
  linarith [hu.1]

/-- Actual fraction of all labelled graphs on n vertices on which the
same γ and T work for every potential target. -/
def searchFraction (n : ℕ) (ε : ℝ) :=
  (({G : SimpleGraph (Fin n) | ∀ i : Fin n, 1-ε ≤
      hit G i (2/n) (Real.pi/2*Real.sqrt n)}.ncard:ℝ) /
    (Fintype.card (SimpleGraph (Fin n)):ℝ))

/-- For every fixed tolerance the fraction in the title claim tends
to one. This is a counting statement, not an assumption about the law. -/
theorem almost_all (he : 0 < ε) : Tendsto (fun n => searchFraction n ε) atTop (𝓝 1) := by
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hp : (p:ℝ) = 1/2 := rfl
  obtain ⟨e,hd,hv⟩ := dense_success (constant_dense p (by rw [hp]; norm_num))
  let P := fun n (G : SimpleGraph (Fin n)) => ∀ i : Fin n,
    1-ε ≤ hit G i (2/n) (Real.pi/2*Real.sqrt n)
  have hu : Whp (fun _ => p) P := by
    apply hv.mono
    filter_upwards [hd.eventually_le_const he] with n hn
    intro G hG i
    have ht := hG i
    rw [hp,show 1/((n:ℝ)*(1/2)) = 2/n by ring] at ht
    exact (sub_le_sub_left hn _).trans ht
  unfold Whp at hu
  simp_rw [fun S : Set (SimpleGraph _) => fair_fraction p hp S] at hu
  exact hu

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
