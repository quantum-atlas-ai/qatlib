/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms.Pair
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fold the central parity into the sine argument in (25)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms

variable {n : ℕ}

open scoped BigOperators
open Moments Incidence Readout

variable {A : E3Instance n} {p : Triple n}

/-- Each of the four choices of signs in the last line of (25). -/
def wave (A : E3Instance n) (p : Triple n) (γ : ℝ) (x : Basis n) (u v : ℝ) :=
  Real.sin (γ * ((A.d p : ℝ) + u * field A p x p.first +
    v * field A p x p.second + (u*v) * field A p x p.third))

private theorem identity (a b c d x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    (x*y*z) * (d * (x*y*z) + (x*a+y*b+z*c)) =
      d + (y*z)*a + (x*z)*b + ((y*z)*(x*z))*c := by
  calc
    _ = d*(x^2*y^2*z^2) + (y*z)*a*x^2 + (x*z)*b*y^2 + ((y*z)*(x*z))*c := by ring
    _ = _ := by rw [hx,hy,hz];ring

/-- At fixed exterior assignment, every marked-configuration contribution
uses the two fair signs from the previous lemma. -/
theorem fold (hp : p ∈ presentTriples A) (γ : ℝ) (c x : Basis n) :
    term A p (fill p c x) * Real.sin (γ * changeAt A p (fill p c x)) =
      (A.d p : ℝ) * wave A p γ x
        (parity p.second p.third c) (parity p.first p.third c) := by
  have he : term A p (fill p c x) = (A.d p : ℝ) * spin p c := by
    rw [term_fill,coefficient,Finset.inter_self,outside,Finset.sdiff_self]
    simp only [chi,Finset.prod_empty,mul_one,spin_product]
  have hsin (y : ℝ) : spin p c * Real.sin (γ * y) = Real.sin (γ * (spin p c * y)) := by
    rcases spin_cases p c with h|h <;> simp [h]
  rw [he,mul_assoc,hsin,separate hp,wave]
  simp only [spin,E3Instance.clauseSign,Int.cast_mul,parity]
  rw [identity _ _ _ _ _ _ _ (sign_sq p.first c) (sign_sq p.second c) (sign_sq p.third c)]

end Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms
