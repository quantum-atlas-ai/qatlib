/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Fields

@[expose] public section

/-!
# Triangular field update

The four real numbers for an induced local factor are obtained from
one matrix element and two cost angles. The two mismatch orientations
reverse both the phase and the real exponent.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Input

private theorem phase_eq (y : ℝ) :
    Complex.exp ((y : ℂ)*Complex.I) = ⟨Real.cos y,Real.sin y⟩ := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

private theorem field_eq (a b : ℝ) (x : Site) :
    (Field.coupling a b).atPair x = Complex.exp
      ((((a:ℂ) * (spin x.1 - spin x.2))+
       (b:ℂ) * (spin x.1 + spin x.2) * Complex.I)/2) := by
  rcases x with ⟨(_|_),(_|_)⟩
  · rw [show (((a:ℂ)*(spin false-spin false) +
        (b:ℂ)*(spin false+spin false)*Complex.I)/2) = b*Complex.I by
        simp only [spin, Bool.false_eq_true,ite_false]; ring,phase_eq]
    rfl
  · change (Real.exp a : ℂ) = _
    rw [Complex.ofReal_exp]
    congr 1
    simp [spin]
    ring
  · change (Real.exp (-a) : ℂ) = _
    rw [Complex.ofReal_exp]
    congr 1
    simp [spin]
    ring
  · rw [show (((a:ℂ)*(spin true-spin true) +
        (b:ℂ)*(spin true+spin true)*Complex.I)/2) = ((-b:ℝ):ℂ)*Complex.I by
        simp only [spin,ite_true,Complex.ofReal_neg]; ring,phase_eq]
    simp [Field.coupling,Field.atPair,Real.cos_neg,Real.sin_neg,
      -Complex.ofReal_cos,-Complex.ofReal_sin]

variable (P : Input)

theorem influence_eq (i j : ℕ) (b : Bool) (x : Site) :
    (P.influence i j b).atPair x = P.chain.link i j x b := by
  rw [influence,field_eq]
  change _ = Complex.exp _
  congr 1
  have he (z w : ℂ) : z*w = ((z.re:ℂ)+z.im*Complex.I)*w := by rw [Complex.re_add_im]
  have hc (z : ℂ) : star z = (z.re:ℂ) - z.im*Complex.I := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp
  rw [he (P.matrix i j) (spin x.1),hc]
  cases b <;> simp only [spin, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false] <;> push_cast <;> ring

/-- Apply the interaction field of one more unequal pair. -/
def adjust (u : ℕ → Field ℝ) (j : ℕ) (b : Bool) (i : ℕ) :=
  (u i).combine (P.influence i j b)

theorem tilt_adjust (u : ℕ → Field ℝ) (j : ℕ) (b : Bool) :
    (P.tilt u).shift j (some b) = P.tilt (P.adjust u j b) := by
  have h : (fun i x => (P.tilt u).single i x * (P.tilt u).edge i j x (some b)) =
      (fun i => (P.adjust u j b i).atPair) := by
    funext i x
    rw [adjust,Field.combine_eq,influence_eq]
    rfl
  unfold Chain.shift
  rw [h]
  rfl

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
