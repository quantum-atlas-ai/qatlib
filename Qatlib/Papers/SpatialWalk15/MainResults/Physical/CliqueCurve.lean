/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CliqueMismatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The factor-of-two obstruction inside the stated random-graph range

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

/-- Oscillatory part of the printed formula at the true search clock. -/
def printedSine (n : ℕ) :=
  Real.sin (frequency n (mismatch n)*searchTime n/2)^2

/-- The discrepancy persists in the large-n limit, even though the
mismatch is inside the proposed window for the true top. -/
theorem printed_limit : Tendsto printedSine atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => 1+(n:ℝ)*mismatch n^2/4) atTop (𝓝 1) := by
    simpa using (mismatch_limit.div_const 4).const_add 1
  have hu : Tendsto (fun n => frequency n (mismatch n)*Real.sqrt n) atTop (𝓝 1) := by
    have hw := ht.sqrt
    rw [Real.sqrt_one] at hw
    exact hw.congr' ((eventually_gt_atTop 0).mono fun n hn => (frequency_units hn _).symm)
  have hx : Tendsto (fun n => frequency n (mismatch n)*searchTime n/2) atTop
      (𝓝 (Real.pi/4)) := by
    have he := hu.const_mul (Real.pi/4)
    rw [mul_one] at he
    exact he.congr (fun n => by unfold searchTime; ring)
  have hs := (Real.continuous_sin.continuousAt.tendsto.comp hx).pow 2
  rw [Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num),
    show (2:ℝ)/2^2 = 1/2 by norm_num] at hs
  exact hs

/-- The prefactor never increases the sine, regardless of whether
the ambiguous size is read as edge count or vertex count. -/
theorem printed_upper (n N : ℕ) :
    printedCurve n N (mismatch n) (searchTime n) ≤ printedSine n := by
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [contrast,div_le_one (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

/-- High-probability contradiction for the printed curve with the
sign of equation 54 repaired. The edge probability is strictly between
zero and one eventually, and the actual top level fixes δ. -/
theorem equation_57_graph :
    PaperRange almostClique ∧
    Whp almostClique (fun n G =>
      (0 < (almostClique n:ℝ) ∧ (almostClique n:ℝ) < 1) ∧
      Principal (G.adjMatrix ℂ) (initial (Fin n)) ((n:ℝ)-1) ∧
      |mismatch n| ≤ ρ n ∧ ∀ i : Fin n, ∀ N : ℕ,
        1/3 < hit G i (1/scale n (almostClique n)) (searchTime n) -
          printedCurve n N (mismatch n) (searchTime n)) := by
  obtain ⟨e,he,hp⟩ := dense_success almostClique_dense
  refine ⟨almostClique_dense.paper,(almostClique_complete.both hp).mono ?_⟩
  filter_upwards [eventually_gt_atTop 1,he.eventually_le_const (by norm_num : (0:ℝ)<1/20),
    printed_limit.eventually_le_const (by norm_num : (1/2:ℝ)<11/20)] with n hn ht hu
  rintro G ⟨hg,hG⟩
  refine ⟨interior hn,?_,mismatch_window hn,?_⟩
  · have hraw : G.adjMatrix ℂ = (⊤ : SimpleGraph (Fin n)).adjMatrix ℂ := by
      subst G
      ext i j
      simp [adjMatrix_apply]
    rw [hraw]
    simpa only [Fintype.card_fin] using clique_max (Fin n) (by rw [Fintype.card_fin]; omega)
  intro i N
  have hs : 1-e n ≤ hit G i (1/scale n (almostClique n))
      (searchTime n) := hG i
  linarith [printed_upper n N]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
