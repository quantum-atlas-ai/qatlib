/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Root
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.LightCone
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Readout
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clause expectation in the actual signed hypergraph circuit

The cost used in the alternating evolution is the scaled signed
sum in Eq. (8.3). The measured clause uses the unscaled product
from Eq. (8.1). The conclusion applies to each edge of the
original finite hypergraph, with no assumptions on the couplings.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message Circuit

variable {V E : Type} [Fintype E] (H : E → Finset V) (J : E → Bool)
variable {p : ℕ} (β γ : Fin p → ℝ) (D : ℕ)

/-- The signed product from the clause in Eq. (8.1). -/
def signedSpin (e : E) (x : V → Bool) := spin (J e) * parity (H e) x

/-- Real diagonal entries of the shifted and scaled Hamiltonian in Eq. (8.3). -/
def cost (x : V → Bool) : ℝ := (∑ e, signedSpin H J e x) / Real.sqrt D

/-- The diagonal phase of an entire history factors over the edge set. -/
theorem full_phase (z : V → Bits p) :
    pathPhase γ (cost H J D) z = ∏ e, edgePhase H J γ D e z := by
  have ha : pathAngle γ (cost H J D) z =
      ∑ e, spin (J e) * (angle H γ e z / Real.sqrt D) := by
    unfold pathAngle cost signedSpin angle
    simp only [Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by
      unfold slice
      ring
  rw [pathPhase,ha,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  exact Finset.prod_congr rfl fun e _ => by rw [edgePhase,signedKernel,mul_comm]

variable [DecidableEq V] [Fintype V] [DecidableEq E]

/-- Born expectation of the signed readout on one edge in the
full alternating circuit, reduced to the p-layer path sum. -/
theorem signed_sum (r : E) :
    (↑(∑ x, probability β γ (cost H J D) x * signedSpin H J r x) : ℂ) =
    integral β (retained H J γ D r (edges H r p)) := by
  rw [← truncate_hypergraph,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [← expectation_born,path_sum]
  simp only [integral,retained,full_phase,signedSpin,Complex.ofReal_mul,observed]
  rfl

variable {H D} {k : ℕ} [NeZero k]

/-- The coupling at every edge can be varied independently. -/
theorem signed_expectation (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p) (r : E) :
    (↑(∑ x, probability β γ (cost H J D) x * signedSpin H J r x) : ℂ) =
    central k β γ D true := by
  rw [signed_sum,retained_sum J r β γ hu hd hg,central_sine,central_sine]

/-- The actual signed readout gives the finite iterate of Eq. (8.8)
including its coefficient in Eq. (8.6). -/
theorem clause_value (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p) (r : E) :
    (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) *
      (↑(∑ x, probability β γ (cost H J D) x * signedSpin H J r x) : ℂ) =
      finiteValue k β γ D := by
  rw [signed_expectation J β γ hu hd hg,central_value]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
