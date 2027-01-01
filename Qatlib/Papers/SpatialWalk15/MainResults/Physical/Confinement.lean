/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The necessary degree interval for any common jumping rate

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- A single probability envelope for separated and exterior rates. -/
def envelope (m : ℕ) := (88*small m^7+leakage m)^2

/-- The exterior and nonresonant contributions both tend to zero. -/
theorem envelope_limit : Tendsto envelope atTop (𝓝 0) := by
  unfold envelope
  simpa using (((small_limit.pow 7).const_mul 88).add leakage_limit).pow 2

/-- A mark is counted if some real time beats the common bound. -/
def reachable (G : Sample m) (γ : ℝ) (i : Site m) :=
  ∃ t : ℝ, envelope m < hit G i γ t

/-- Passing the probability test requires a matching of actual local
and principal energies. The time may depend on the mark. -/
theorem Controls.resonant (h : Controls G v a t) (hi : TriangleFreeAt G i)
    {γ : ℝ} (hr : reachable G γ i) :
    1/2 ≤ |degree m*γ| ∧
      |siteLevel G i (degree m*γ) - degree m*γ*a| ≤ separation m := by
  obtain ⟨r,hr⟩ := hr
  rw [actual h.1,envelope] at hr
  let x := degree m*γ
  have hs := small_pos h.1
  have hl : 0 ≤ leakage m := by
    unfold leakage stateError energyError separation
    positivity
  have hm := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp hr
  have hu : 1/2 ≤ |x| ∧ |x| ≤ 2 := by
    by_contra! he
    have hv : |x| < 1/2 ∨ 2 < |x| := by
      rcases lt_or_ge |x| (1/2) with hx|hx
      · exact Or.inl hx
      exact Or.inr (he hx)
    exact hm.not_ge ((h.outside hv i (-r)).trans (le_add_of_nonneg_right hl))
  refine ⟨hu.1,?_⟩
  by_contra! hgap
  have he := (h.target_mode hi (show |x| ≤ 3 by linarith [hu.2])).detuned
    (h.global_mode i x) (probe_hermitian G i x) h.error_le (separation_pos h.1) hgap.le (-r)
  exact hm.not_ge (he.trans (show leakage m ≤ 88*small m^7+leakage m from
    le_add_of_nonneg_left (by positivity)))

/-- Two distinct marks meeting the same rate test must have close
degrees. This implication is simultaneous over all jumping rates. -/
theorem Controls.confined (h : Controls G v a t) (γ : ℝ)
    (hi : TriangleFreeAt G i) (hj : TriangleFreeAt G j)
    (h₁ : reachable G γ i) (h₂ : reachable G γ j) :
    |valence G i - valence G j| ≤ window m := by
  let x := degree m*γ
  obtain ⟨hx,hu⟩ := h.resonant hi h₁
  have hv := (h.resonant hj h₂).2
  have he := abs_sub_le (siteLevel G i x) (x*a) (siteLevel G j x)
  rw [abs_sub_comm (x*a)] at he
  have hp := he.trans (add_le_add hu hv)
  have hr : siteLevel G i x - siteLevel G j x =
      x^2*((valence G i-valence G j)/degree m^2) := by unfold siteLevel; ring
  rw [hr,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_nonneg (sq_nonneg (degree m))] at hp
  have ha : (1/2:ℝ)^2 ≤ x^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (by norm_num) hx 2
  have hb := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ |valence G i-valence G j| / degree m^2 by positivity)
  have hd := degree_pos h.1
  rw [← div_le_div_iff_of_pos_right (by positivity : 0 < degree m^2),window_energy]
  unfold separation at hp
  linarith

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
