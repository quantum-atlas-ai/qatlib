/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.SpinBounds
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Growth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual subpolynomial two-axis product for every spin J = N/2
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Spin


open SourceTermCount

/-- The exact spin trajectory has height at most N+3 on every
unit-ball input. The extra two are harmless slack that allow the
same scalar schedule as for the one-mode application. -/
theorem measured_height (N : ℕ) (v : Space (Fin (N+1))) (hv : ‖v‖ ≤ 1) (t : ℝ) :
    Height (active N) (family N) v t ((N:ℝ)+3) := by
  intro s _ i
  have he : ‖orbit (active N).sum v s‖ ≤ 1 := (contract v
    (general_trotter_exp_unitary _ _ (SourceMainTheorem.source_sum_antiHermitian _
      (active_skew N)))).trans hv
  exact (norm_state _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
    ((component_norm N i).trans (by linarith)))

/-- A valid common row bound for all spin sizes. -/
theorem rows : RowBound Rotation.structureRows 2 := by
  intro i j
  have h := rowMax_bound Rotation.structureRows i j
  rw [Rotation.row_max] at h
  exact h.trans (by norm_num)

/-- The original segment calculation acts on the two concrete
spin generators, with a uniform count over all unit inputs. -/
theorem accurate (N : ℕ) (k : ℕ) (v : Space (Fin (N+1))) (hv : ‖v‖ ≤ 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hyt : ε ≤ ((N:ℝ)+3)*t) :
    Realizes (active N) v k 2 ((N:ℝ)+3) t ε :=
  (relations N).realizes rows (by norm_num) (measured_height N v hv t)
    (by positivity) ht.le (active_skew N) (by simp [active]) k hε hyt

/-- The rounded positive order on the growing spin family. -/
def depth (N : ℕ) (t ε : ℝ) := qhoOptimalOrder N t ε - 1

/-- The actual spin product has a pair of active terms throughout,
even though three directions occur in the commutation relations. -/
def word (N : ℕ) (t ε : ℝ) :=
  recursiveSuzukiWord (active N) (depth N t ε) t
    (sourceSegments (depth N t ε + 1) 2 2 ((N:ℝ)+3) t ε)

/-- For sufficiently large N the actual product is unitary and
has error at most ε on all unit vectors, equivalently in operator norm. -/
theorem eventual_accuracy {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (word N t ε).prod ∈ Matrix.unitaryGroup (Fin (N+1)) ℂ ∧
      ‖NormedSpace.exp (t • (active N).sum) - (word N t ε).prod‖ ≤ ε := by
  filter_upwards [Fock.eventual_regime (ε := ε) ht] with N hN
  have he (v : Space (Fin (N+1))) (hv : ‖v‖ ≤ 1) :=
    (accurate N (depth N t ε) v hv ht hε hN.2).2.2.1
  refine ⟨(he 0 (by simp)).1,?_⟩
  rw [Matrix.cstar_norm_def]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
    (fun x hx => (he x hx.le).2.2.2)

/-- Subpolynomial length in J=N/2 for every fixed positive time,
precision and power. This is the original observation on page 1.
The proof is independent of the Euler decomposition cited there. -/
theorem subpolynomial {α t ε : ℝ} (hα : 0 < α) (ht : 0 < t) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((word N t ε).length : ℝ) / ((N:ℝ)/2)^α) atTop (𝓝 0) := by
  have hh := (Fock.length_subpolynomial hα ht hε).mul_const ((2:ℝ)^α)
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [Fock.eventual_regime (ε := ε) ht] with N hN
  have h := (accurate N (depth N t ε) 0 (by simp) ht hε hN.2).2.2.2
  have hl : (active N).length = 2 := rfl
  have hp : 0 < qhoOptimalOrder N t ε := by unfold qhoOptimalOrder; omega
  have ha : depth N t ε + 1 = qhoOptimalOrder N t ε := Nat.sub_add_cancel hp
  have hw : ((word N t ε).length:ℝ) = ((Fock.chosen N t ε).length:ℝ) := by
    rw [Fock.chosen,Fock.physical_length _ N ht hε hN.2,← ha]
    simpa only [hl,Nat.cast_ofNat,word] using h
  rw [hw,Real.div_rpow (by positivity) (by positivity)]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div]

end Spin

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
