/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact physical product for the coupled model on page 4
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

/-- Complete-space implementation of the coupled Hamiltonian
using only real-time exponentials of its primitive terms. The
generator equation, existence and uniqueness all refer to D. -/
def Implements (x p : Fin M → Operator D) (κ t : ℝ)
    (w : List (Gate (Completion D))) :=
  (∀ G ∈ w, Physical (primitive x p) G) ∧
  (∃! U, Generated (target x p κ) U) ∧
  ∀ U, Generated (target x p κ) U → product w = U t

/-- The exact count from subdivision is bounded by a quadratic
function of the mode count and a linear function of time. -/
theorem pulse_bound (hm : 0 < M) (t : ℝ) :
    ((slices t * (21*M+6*M^2) : ℕ) : ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  have ha : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hb : 21*(M:ℝ)+6*(M:ℝ)^2 ≤ 27*(M:ℝ)^2 := by nlinarith
  push_cast
  exact (mul_le_mul (slices_le t) hb (by positivity) (by positivity)).trans_eq (by ring)

/-- Exact all-input propagation for the coupled example. The
construction works at every signed time with no dependence on
the precision, the energy cutoff or any displacement of the state. -/
theorem Canonical.exact (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1) (t : ℝ) :
    ∃ w : List (Gate (Completion D)), Implements x p κ t w ∧
      w.length ≤ slices t*(21*M+6*M^2) ∧ (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨W,hW,hw⟩ := c.local_product hm h hk hk'
  obtain ⟨hu,w,hn,ha,he⟩ := hW.execute hw t
  exact ⟨w,⟨ha,hu,he⟩,hn,(Nat.cast_le.mpr hn).trans (pulse_bound hm t)⟩

/-- The literal unequal-index sum on page 4 counts ordered
pairs. This theorem uses its original coefficients and its
physical unitary on the whole Hilbert space. -/
theorem Canonical.ordered (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) (t : ℝ) :
    ∃ w : List (Gate (Completion D)), Implements x p 1 t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨w,hw,_,he⟩ := c.exact hm h zero_le_one le_rfl t
  exact ⟨w,hw,he⟩

/-- When each unordered pair is counted once the coefficient is
one half. The same count covers this alternative convention. -/
theorem Canonical.single_pair (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) (t : ℝ) :
    ∃ w : List (Gate (Completion D)), Implements x p (1/2) t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨w,hw,_,he⟩ := c.exact hm h (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) t
  exact ⟨w,hw,he⟩

/-- The actual Hilbert-norm error in (2) vanishes for every
vector in the completion at once. -/
theorem Implements.error {κ t : ℝ} {w : List (Gate (Completion D))} (h : Implements x p κ t w)
    {U : ℝ → Gate (Completion D)} (hu : Generated (target x p κ) U) (v : Completion D) :
    ‖U t v - product w v‖ = 0 := by rw [h.2.2 U hu,sub_self,norm_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
