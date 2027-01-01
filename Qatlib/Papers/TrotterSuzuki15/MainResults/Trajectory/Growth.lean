/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Cost
public import Qatlib.Papers.TrotterSuzuki15.MainResults.SourceTermCount.CoupledQHOTermCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical list attains Eq. (15) and its fixed-parameter subpolynomial limit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


open SourceTermCount

/-- In Eq. (15) the length is that of a single physical list
that works simultaneously on all normalized superpositions of levels
0 through M. The additive macro is solely ceiling overhead. -/
theorem eq_fifteen {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (h : ε ≤ ((M:ℝ)+3)*t) :
    let w := physical p M t ε
    ((w.length):ℝ) ≤ 640*shape p M t ε + sourceMacroCount 2 p ∧
    ∀ v : State, Low (M+1) v → ‖v‖ ≤ 1 → ‖target t v - run w v‖ ≤ ε := by
  refine ⟨(physical_length p M ht hε h).trans_le ?_,fun _ hv hn =>
    physical_accuracy hp M ht hε h hv hn⟩
  exact count_shape hp (by exact_mod_cast hM) ht.le hε

/-- The schedule at the rounded continuous minimizer, using the order already defined in the source ledger. -/
def chosen (M : ℕ) (t ε : ℝ) := physical (qhoOptimalOrder M t ε) M t ε

/-- Any fixed positive t and ε eventually lie in the source regime. -/
theorem eventual_regime {t ε : ℝ} (ht : 0 < t) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ ε ≤ ((M:ℝ)+3)*t := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (ε/t))]
    with M hM hm
  exact ⟨hM,(div_le_iff₀ ht).mp (by linarith)⟩

/-- For all sufficiently large energy cutoffs the chosen schedule
achieves the prescribed error on the whole relevant input subspace. -/
theorem eventual_accuracy {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ v : State, Low (M+1) v → ‖v‖ ≤ 1 →
      ‖target t v - run (chosen M t ε) v‖ ≤ ε := by
  filter_upwards [eventual_regime (ε := ε) ht] with M hm
  exact fun v hv hn => physical_accuracy (p := qhoOptimalOrder M t ε)
    (by unfold qhoOptimalOrder; omega) M ht hε hm.2 hv hn

/-- The physical one-mode list is subpolynomial in the highest
occupied level for every fixed positive time, precision and power.
The scalar comparison uses the one-mode specialization of the
existing arbitrary-parameter subpolynomial theorem. -/
theorem length_subpolynomial {α t ε : ℝ} (hα : 0 < α) (ht : 0 < t) (hε : 0 < ε) :
    Tendsto (fun M : ℕ => ((chosen M t ε).length:ℝ) / (M:ℝ)^α) atTop (𝓝 0) := by
  have hs : Tendsto (fun M : ℝ =>
      sourceNumTerms (qhoOptimalOrder M t ε) 1 1 M t ε / M^α) atTop (𝓝 0) := by
    simpa only [qhoOptimalOrder,coupledQHOOptimalOrder,mul_one,one_pow] using
      coupledQHO_subpolynomial hα (le_refl (1:ℝ)) ht.le hε
  have hu := (hs.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 64
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
  filter_upwards [eventual_regime (ε := ε) ht] with M hm
  have hp : 0 < qhoOptimalOrder M t ε := by unfold qhoOptimalOrder; omega
  simp only [chosen,physical_length (qhoOptimalOrder M t ε) M ht hε hm.2,Function.comp_apply,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (count_compare hp (by exact_mod_cast hm.1) ht.le hε) (by positivity)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
