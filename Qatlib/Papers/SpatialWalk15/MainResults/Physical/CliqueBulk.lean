/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CliqueCurve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The proposed bulk-edge expansion near complete graphs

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

/-- The logarithmic correction in equation 49 is of lower order than
the proposed leading scale along this sequence. -/
theorem quarter_limit :
    Tendsto (fun n : ℕ => Real.log n / scale n (almostClique n)^(1/4:ℝ)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
  have hp := almostClique_limit.rpow_const (p := 1/4) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  have hf := (ht.comp tendsto_natCast_atTop_atTop).div hp one_ne_zero
  rw [zero_div] at hf
  refine hf.congr fun n => ?_
  change Real.log n / (n:ℝ)^(1/4:ℝ) / (almostClique n:ℝ)^(1/4:ℝ) = _
  rw [scale,Real.mul_rpow (by positivity) (almostClique n).2.1]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

/-- No constant absorbs the difference at the actual nonprincipal
eigenvalue −1. -/
theorem expansion_distance (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * scale n (almostClique n)^(1/4:ℝ) * Real.log n <
      |(-1:ℝ)-2*Real.sqrt (scale n (almostClique n))| := by
  have hu := quarter_limit.const_mul C
  rw [mul_zero] at hu
  filter_upwards [hu.eventually_le_const zero_lt_one,almostClique_dense.1] with n ht hd
  have hp := Real.rpow_pos_of_pos hd (1/4:ℝ)
  rw [← mul_div_assoc,div_le_one hp] at ht
  have hs : Real.sqrt (scale n (almostClique n)) =
      scale n (almostClique n)^(1/4:ℝ) * scale n (almostClique n)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd]
    norm_num
  have he := mul_le_mul_of_nonneg_right ht hp.le
  rw [abs_of_neg (by have := Real.sqrt_pos.mpr hd; linarith),hs]
  linarith [sq_nonneg (scale n (almostClique n)^(1/4:ℝ))]

/-- The second eigenvalue is realized and is the only possible
eigenvalue off the top. Its magnitude remains bounded, but the
two-sided expansion of equation 49 fails with high probability. -/
theorem equation_49 (C : ℝ) :
    Whp almostClique (fun n G =>
      Principal (G.adjMatrix ℂ) (initial (Fin n)) ((n:ℝ)-1) ∧
      (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0 ∧ ⟪initial (Fin n),x⟫_ℂ = 0) ∧
      (∀ x : EuclideanSpace ℂ (Fin n), ⟪initial (Fin n),x⟫_ℂ = 0 →
        op (G.adjMatrix ℂ) x = ((-1:ℝ):ℂ) • x) ∧
      C*scale n (almostClique n)^(1/4:ℝ)*Real.log n <
        |(-1:ℝ)-2*Real.sqrt (scale n (almostClique n))|) := by
  apply almostClique_complete.mono
  filter_upwards [eventually_gt_atTop 1,expansion_distance C] with n hn hd
  intro G hg
  have hraw : G.adjMatrix ℂ = (⊤ : SimpleGraph (Fin n)).adjMatrix ℂ := by
    subst G
    ext i j
    simp [adjMatrix_apply]
  rw [hraw]
  refine ⟨?_,?_,fun _ he => clique_off he,hd⟩
  · simpa only [Fintype.card_fin] using clique_max (Fin n) (by rw [Fintype.card_fin]; omega)
  have hi : (⟨0,by omega⟩ : Fin n) ≠ ⟨1,hn⟩ := by simp
  obtain ⟨x,hx,he,_⟩ := clique_second hi
  exact ⟨x,hx,he⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
