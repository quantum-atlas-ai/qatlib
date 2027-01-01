/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common-input test at the two explicit choices of jumping rate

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


/-- Both prescriptions in the text fail even when the starting state
is selected after observing the graph. All marks share the input and may
have different stopping times. -/
theorem blind_rates (he : 0 < ε) :
    Likely (fun m G => ∃ v l, Principal (G.adjMatrix ℂ) v l ∧ 0 < l ∧
      ∀ y : EuclideanSpace ℂ (Site m), ‖y‖ = 1 → ∀ r : Site m → ℝ,
        (∑ i, fromInput G i (1/scale (order m) (density m)) (r i) y)/(order m:ℝ) < ε ∧
        (∑ i, fromInput G i (1/l) (r i) y)/(order m:ℝ) < ε) := by
  apply (controls.both (arbitrary_start he)).mono
  filter_upwards [eventually_ge_atTop 2] with m hm
  rintro G ⟨⟨v,a,t,hv⟩,hg⟩
  have hp : 0 < a := by linarith [hv.aligned.levels.2.1]
  have hd := degree_pos hv.1
  have hu : (2:ℝ) ≤ (m:ℝ)^6 :=
    (by exact_mod_cast hm : (2:ℝ) ≤ m).trans
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by decide))
  refine ⟨v,a*degree m,hv.unscaled,mul_pos hp hd,?_⟩
  intro y hy r
  constructor
  · refine hg y hy _ ?_ r
    rw [scale_eq hv.1,mul_one_div,div_self hd.ne',abs_one]
    linarith
  refine hg y hy _ ?_ r
  rw [mul_one_div,abs_of_pos (by positivity)]
  refine le_trans ((div_le_iff₀ (by positivity : 0 < a*degree m)).mpr ?_) hu
  nlinarith [hv.aligned.levels.2.1]

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
