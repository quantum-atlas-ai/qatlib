/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Probes
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Consistency of the shared-baseline gradient routine

Section 5 gives a count and names a numerical optimizer. It leaves the
finite-difference rule unspecified. This realizes the stated count and
proves convergence as the step tends to zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Filter Topology

namespace Search

variable {p : ℕ}

/-- The partial derivatives in the phase and mixer coordinates. -/
def gradient (k : ℕ) (x : Point p) : Point p :=
  fun i => fderiv ℝ (value k) x (Pi.single i 1)

/-- The entire vector obtained from the shared table converges to
the vector of partial derivatives. -/
theorem consistent (k : ℕ) (x : Point p) :
    Tendsto (fun t => forward t (table k x t)) (𝓝[≠] 0) (𝓝 (gradient k x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hd := ((smooth k p).differentiable (by decide) x).hasFDerivAt
  simpa only [forward,table,Function.comp_apply,probe,gradient,div_eq_inv_mul,smul_eq_mul]
    using (hd.hasLineDerivAt (Pi.single i 1)).tendsto_slope_zero

/-- A local optimum forces every limiting coordinate to vanish. -/
theorem local_test (k : ℕ) {x : Point p} (hx : IsLocalMax (value k) x) :
    Tendsto (fun t => forward t (table k x t)) (𝓝[≠] 0) (𝓝 0) := by
  have h : gradient k x = 0 := by
    funext i
    rw [gradient,hx.fderiv_eq_zero]
    rfl
  rw [← h]
  exact consistent k x

/-- The 2p+1 distinct evaluations for the graph objective in Eq. (3.11)
supply a simultaneous approximation of all its partial derivatives. -/
theorem graph_schedule (x : Point p) :
    (∀ t : ℝ, t ≠ 0 → (Set.range (probe x t)).ncard = 2*p+1) ∧
    Tendsto (fun t => forward t (fun j =>
      (nuPInf (mixer (probe x t j)) (phase (probe x t j))).re))
      (𝓝[≠] 0) (𝓝 fun i => fderiv ℝ (fun y : Point p =>
        (nuPInf (mixer y) (phase y)).re) x (Pi.single i 1)) := by
  refine ⟨fun _ ht => query_count x ht,?_⟩
  have hv : value (p := p) 1 = fun y => (nuPInf (mixer y) (phase y)).re := funext binary
  have hh := consistent 1 x
  unfold table gradient at hh
  rw [hv] at hh
  exact hh

end Search

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
