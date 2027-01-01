/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Exact
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.CoupledBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds for the very same physical list at all precision scales
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


open UniformSpace (Completion)

/-- The printed optimized shape on page 4. Here it is a target
upper bound for one possible approximation, independently of
the separate optimization calculation for a Suzuki schedule. -/
def displayed (M : ℕ) (m t ε : ℝ) :=
  (M:ℝ)^4*t * Real.exp (Real.sqrt (Real.log (m*M*t/ε)))

/-- Uniform comparison of the two source shapes with the term
M⁴t in the physically relevant positive-scale regime. -/
theorem source_shapes (hm : 0 < M) {m t ε : ℝ}
    (hn : 0 ≤ m) (ht : 0 < t) (he : 0 < ε) (hr : 1 ≤ m*((M:ℝ)^4*t)/ε) :
    (M:ℝ)^4*t ≤ displayed M m t ε ∧
    ∀ k : ℕ, 0 < k → (M:ℝ)^4*t ≤ Fock.shape k m ((M:ℝ)^4*t) ε := by
  constructor
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _))
  intro k hk
  rw [shape_eq k hn (by positivity) he]
  exact le_mul_of_one_le_right (by positivity)
    ((Real.one_le_exp_iff.mpr (by positivity)).trans (integer_lower hk hr))

/-- The actual physical list fits both displayed lengths, with a
uniform additive term for rounding when the duration is small. -/
theorem Canonical.source_bounds (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    {m t ε : ℝ} (hn : 0 ≤ m) (ht : 0 < t) (he : 0 < ε)
    (hr : 1 ≤ m*((M:ℝ)^4*t)/ε) :
    ∃ w : List (Gate (Completion D)), Implements x p κ t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2 + 54*displayed M m t ε ∧
      ∀ k : ℕ, 0 < k →
        (w.length:ℝ) ≤ 54*(M:ℝ)^2 + 54*Fock.shape k m ((M:ℝ)^4*t) ε := by
  obtain ⟨w,hw,_,hl⟩ := c.exact hm h hk hk' t
  rw [abs_of_pos ht] at hl
  obtain ⟨ha,hb⟩ := source_shapes hm hn ht he hr
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hpow := pow_le_pow_right₀ hM (show 2 ≤ (4:ℕ) by decide)
  have hh : (M:ℝ)^2*t ≤ (M:ℝ)^4*t := mul_le_mul_of_nonneg_right hpow ht.le
  refine ⟨w,hw,by linarith only [hl,hh,ha],fun k hK => ?_⟩
  linarith only [hl,hh,hb k hK]

/-- If M²t≥1 the additive term is absorbed with a universal
factor. The same word witnesses the two printed growth rates
for the explicit model and every positive integer order. -/
theorem Canonical.absorbed (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    {m t ε : ℝ} (hn : 0 ≤ m) (ht : 0 < t) (he : 0 < ε)
    (hr : 1 ≤ m*((M:ℝ)^4*t)/ε) (ht' : 1 ≤ (M:ℝ)^2*t) :
    ∃ w : List (Gate (Completion D)), Implements x p κ t w ∧
      (w.length:ℝ) ≤ 108*displayed M m t ε ∧
      ∀ k : ℕ, 0 < k → (w.length:ℝ) ≤ 108*Fock.shape k m ((M:ℝ)^4*t) ε := by
  obtain ⟨w,hw,ha,hb⟩ := c.source_bounds hm h hk hk' hn ht he hr
  obtain ⟨hc,hd⟩ := source_shapes hm hn ht he hr
  have hh : (M:ℝ)^2 ≤ (M:ℝ)^4*t :=
    (le_mul_of_one_le_right (sq_nonneg (M:ℝ)) ht').trans_eq (by ring)
  refine ⟨w,hw,by linarith only [ha,hc,hh],fun k hK => ?_⟩
  linarith only [hb k hK,hd k hK,hh]

/-- For every fixed mode count and signed time one exact product
already works on the entire space, independently of the local
occupation scale. Its length is therefore subpolynomial in that
scale, simultaneously for every positive comparison power. -/
theorem Canonical.subpolynomial (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1) (t : ℝ) :
    ∃ w : List (Gate (Completion D)), Implements x p κ t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) ∧
      ∀ α : ℝ, 0 < α → Tendsto (fun m : ℕ => (w.length:ℝ)/(m:ℝ)^α) atTop (𝓝 0) := by
  obtain ⟨w,hw,_,hl⟩ := c.exact hm h hk hk' t
  refine ⟨w,hw,hl,fun α hα => ?_⟩
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
