/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Budget

@[expose] public section

/-!
# Finite-shot joint guarantee for selected angles and an observed string

At confidence 1−1/s a single sweep gives a true angle value within
1/k of the depth-p maximum. A string observed at the very same angle
attains at least the maximum minus 2/(3k).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {V I : Type} [Fintype I] {p N r : ℕ}
variable (C : Clauses V I)

variable [DecidableEq V] [Fintype V]

/-- Arbitrary positive discretization and sampling tolerances. All shots,
including those used to choose the angles, are part of the same sweep. -/
theorem grid_guarantee (p : ℕ) {ε δ s : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 < s) (hN : 0 < N) (hr : 0 < r)
    (hmesh : scale (Fintype.card I) (Fintype.card V) p / ε ≤ N)
    (hsize : s * ((N+1 : ℕ) : ℝ)^(2*p) * (Fintype.card I : ℝ)^2 ≤ r*δ^2) :
    1 - 1/s ≤ chance (sweep C p N r)
      (Meets C hr (maximum C p - (ε+2*δ)) (maximum C p - (ε+δ))) := by
  refine le_trans ?_ (simultaneous C hr hδ _ (select_on_accurate C hε hN hr hmesh))
  apply sub_le_sub_left
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hs]
  linarith only [hsize]

/-- Integer budgets for any positive inverse tolerance k and inverse failure
probability s. The same outcome event contains both quality guarantees. -/
theorem certified (p : ℕ) {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    let m := Fintype.card I
    let n := Fintype.card V
    let N := subdivisions m n p k
    let r := repetitions m p N k s
    Fintype.card (Row p N × Fin r) = executions m n p k s ∧
      executions m n p k s ≤ (2+24*m*p*(n+2*m)*k)^(4*p) * (1+9*k^2*m^2*s) ∧
      1 - 1/(s:ℝ) ≤ chance (sweep C p N r)
        (Meets C (repetitions_pos m p N k s) (maximum C p - 1/k) (maximum C p - 2/(3*k))) := by
  intro m n N r
  refine ⟨counted _ _ _ _ _,polynomial _ _ _ _ _,?_⟩
  have hδ : 0 < 1/(3*k : ℝ) := by positivity
  have h := grid_guarantee C p hδ hδ (by exact_mod_cast hs : (0:ℝ)<s)
    (subdivisions_pos m n p k) (repetitions_pos m p N k s)
    (mesh m n p k) (budget m p N s hk)
  have he : 1/(3*k:ℝ)+2*(1/(3*k:ℝ)) = 1/k := by ring
  have hd : 1/(3*k:ℝ)+1/(3*k:ℝ) = 2/(3*k:ℝ) := by ring
  rw [he,hd] at h
  exact h

/-- A successful output has true physical expectation within the requested
absolute tolerance, since it is a feasible angle setting. -/
theorem mean_error (hr : 0 < r) {τ t : ℝ} {ω : Data V p N r}
    (h : Meets C hr (maximum C p - τ) t ω) :
    |C.mean (picked C ω).1 (picked C ω).2 - maximum C p| ≤ τ := by
  change |objective C (picked C ω) - maximum C p| ≤ τ
  rw [abs_of_nonpos (sub_nonpos.mpr (le_maximum C h.1))]
  linarith only [h.2.1]

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
