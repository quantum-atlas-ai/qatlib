/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Adjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact generator of three physical quadratic shears
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- The two normalized quadratic shears obey the real three-term
oscillator relations, in any number of canonical modes. -/
def Oscillator (X P : Operator D) :=
  ad X (ad X P) = (2:ℝ) • X ∧ ad P (ad X P) = (-2:ℝ) • P

variable {X P : Operator D} {g h : Flow D}

/-- Exchanging coordinates and momenta preserves the two identities. -/
theorem Oscillator.swap (H : Oscillator X P) : Oscillator P X := by
  constructor
  · rw [reverse_ad P X,map_neg,H.2,neg_smul,neg_neg]
  rw [reverse_ad P X,map_neg,H.1,neg_smul]

/-- The actual quadratic shear of the complementary generator. -/
theorem Oscillator.shear (H : Oscillator g.gen h.gen) (t : ℝ) :
    conjugate g t h.gen = h.gen + t • ad g.gen h.gen + t^2 • g.gen := by
  have hz : ad g.gen (ad g.gen (ad g.gen h.gen)) = 0 := by
    rw [H.1,map_smul,self_ad,smul_zero]
  rw [parabolic h.skew hz,H.1,← mul_smul,div_mul_cancel₀ _ two_ne_zero]

/-- The transported cross generator changes linearly in time. -/
theorem Oscillator.mixed (H : Oscillator g.gen h.gen) (t : ℝ) :
    conjugate g t (ad g.gen h.gen) = ad g.gen h.gen + (2*t) • g.gen := by
  have hz : ad g.gen (ad g.gen (ad g.gen h.gen)) = 0 := by
    rw [H.1,map_smul,self_ad,smul_zero]
  rw [affine (skew_bracket g.skew h.skew) hz,H.1,← mul_smul,mul_comm t]

/-- Cancellation of the three logarithmic derivatives. This is a
finite identity on the common domain, at the actual durations. -/
theorem triple_identity (X P K : Operator D) {u v d a : ℝ}
    (hd : d*v = u) (ha : 2*d = a + u^2) :
    d • X + ((1-u*v) • (P + u • K + u^2 • X) +
      d • (X + v • (-(K + (2*u) • X)) + v^2 • (P + u • K + u^2 • X))) = P + a • X := by
  have hb : 1-u*v + d*v^2 = 1 := by rw [sq,← mul_assoc,hd];ring
  have he : a = 2*d-u^2 := by linarith
  calc
    _ = (2*d) • X - (d*v) • (K + (2*u) • X) +
      (1-u*v+d*v^2) • (P + u • K + u^2 • X) := by module
    _ = _ := by rw [hb,one_smul,hd,he];module

/-- Exact generator of the three shear product. -/
theorem Oscillator.generator (H : Oscillator g.gen h.gen) {u v d c a : ℝ}
    (hd : d*v = u) (ha : 2*d = a + u^2) (hc : c = 1-u*v) :
    d • g.gen + conjugate g u (c • h.gen + conjugate h v (d • g.gen)) =
      h.gen + a • g.gen := by
  rw [map_smul,H.swap.shear,reverse_ad h.gen g.gen,hc]
  have hself : conjugate g u g.gen = g.gen := fixed g.skew (self_ad _) _
  simp only [map_add,map_smul,map_neg,H.shear,H.mixed,hself]
  exact triple_identity _ _ _ hd ha

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
