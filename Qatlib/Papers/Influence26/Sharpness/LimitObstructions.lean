/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.DegreeToRows.SharpRowsAndInfluence
public import Qatlib.Papers.Influence26.Sharpness.ChebyshevRows
public import Qatlib.Papers.Influence26.Sharpness.Majority
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Dimension and row-constant obstructions

[Turturean2026], §§9.3–9.5. Odd majorities have unit variance and influences tending to zero,
which excludes every dimension-independent positive influence bound at variance one. The
stronger row coefficient from Agarwal–Ben-David is explicitly conditional on their row theorem.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open scoped Topology
open Filter

/-- The influence of any choice of majority coordinate vanishes as the odd dimension grows. -/
theorem oddMajority_influence_tendsto_zero (j : ∀ k : ℕ, Fin (2*k+1)) :
    Tendsto (fun k => InfluenceBound.inflR (oddMajority k) (j k)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ => 2*(k:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    have hn : (0:ℝ) ≤ n := by positivity
    linarith
  have hlim : Tendsto (fun k : ℕ => 1 / Real.sqrt (2*(k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlin) :
        Tendsto _ atTop (𝓝 (0:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact InfluenceBound.Level.inflR_nonneg (oddMajority k) (j k)
  · intro k
    exact oddMajority_influence_le k (j k)

/-- A bounded function of variance one need not have a coordinate of any fixed
positive influence when dimension and degree may vary. -/
theorem no_positive_influence_bound_at_unit_variance (c : ℝ) (hc : 0<c) :
    ¬ (∀ (n : ℕ), 0<n → ∀ f : InfluenceBound.Cube (Fin n) → ℝ,
        (∀ x, |f x| ≤ 1) → InfluenceBound.variance f = 1 →
        ∃ i, c ≤ InfluenceBound.inflR f i) := by
  classical
  intro hg
  have h (k : ℕ) : ∃ i, c ≤ InfluenceBound.inflR (oddMajority k) i := by
    refine hg _ (by omega) _ ?_ (oddMajority_variance k)
    intro x
    unfold oddMajority
    split <;> norm_num
  choose j hj using h
  exact (not_le_of_gt hc)
    (le_of_tendsto_of_tendsto tendsto_const_nhds (oddMajority_influence_tendsto_zero j)
      (Eventually.of_forall hj))

/-- Infimum of the coefficients in the source's universal row-cost inequality. -/
noncomputable def optimalRowConstant : ℝ := sInf {c : ℝ | AdmissibleRowConstant c}

private theorem admissibles_bdd_below : BddBelow {c : ℝ | AdmissibleRowConstant c} :=
  ⟨2,fun _ h => two_le_admissible h⟩

/-- The proved row theorem bounds the infimum above by π², while the coordinate witness
bounds it below by two. -/
theorem optimalRowConstant_bounds :
    2 ≤ optimalRowConstant ∧ optimalRowConstant ≤ Real.pi^2 := by
  constructor
  · exact le_csInf ⟨_,pi_sq_admissible⟩ (fun _ h => two_le_admissible h)
  · exact csInf_le admissibles_bdd_below pi_sq_admissible

/-- Under the cited stronger row theorem, π²/2 is an admissible coefficient on the signed cube. -/
theorem half_pi_sq_admissible_of_row_bound (h : InfluenceBound.RowBound) :
    AdmissibleRowConstant (Real.pi^2/2) := by
  intro n d f hb hdeg x
  obtain ⟨a,ha,hcost,hcover⟩ :=
    (InfluenceBound.Bridge.rows_iff_printed f _).mp
      (InfluenceBound.rows_of_rowBound h d f hb hdeg) x
  refine ⟨a,ha,hcost.trans_eq ?_,hcover⟩
  ring

/-- The sharper upper bound on the infimum depends explicitly on the cited row theorem. -/
theorem optimalRowConstant_le_half_pi_sq (h : InfluenceBound.RowBound) :
    optimalRowConstant ≤ Real.pi^2/2 :=
  csInf_le admissibles_bdd_below (half_pi_sq_admissible_of_row_bound h)

/-- The optimal row constant lies between two and half of π squared. The upper endpoint
uses the proved sharp fractional row bound, while the Chebyshev family forces the lower one. -/
theorem optimal_row_constant_interval :
    2 ≤ optimalRowConstant ∧ optimalRowConstant ≤ Real.pi^2/2 :=
  ⟨optimalRowConstant_bounds.1,
    optimalRowConstant_le_half_pi_sq InfluenceBound.SharpSensitivity.zero_one_rows⟩

end Qatlib.Papers.Influence26.Sharpness
