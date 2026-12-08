/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompression

@[expose] public section

/-!
# Both transition directions in the last propagation term need the last gate

In [AharonovEtAl2007Adiabatic], arXiv v2, §3.2.1, p. 17, the
printed forward term of the final block has subscript ℓ while its
reverse term has subscript L. Choosing different gate matrices in
these two terms breaks Hermiticity.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Hermiticity enforces the same gate matrix in both directed one-clock-bit transitions. -/
theorem three_mixed_transitions_eq {n L : ℕ} (l : Fin L)
    (U V : Matrix (CompBasis n) (CompBasis n) ℂ)
    (h : (sourceForwardThree U l + (sourceForwardThree V l)ᴴ).IsHermitian) : U = V := by
  classical
  let off : ClockBasis L := fun _ => 0
  let on : ClockBasis L := fun k => if k = l then 1 else 0
  have hOn : on l = 1 := by simp [on]
  have hOff : off l = 0 := rfl
  have hBits : ClockSpectatorsAgree l on off := by
    intro k hk
    simp [on, off, hk]
  have hBits' : ClockSpectatorsAgree l off on := fun k hk => (hBits k hk).symm
  have hForward (M : Matrix (CompBasis n) (CompBasis n) ℂ) (x y : CompBasis n) :
      sourceForwardThree M l (x, on) (y, off) = M x y := by
    simp [sourceForwardThree, localClockPairOp, clockPairOp, hBits, hOn, hOff]
  have hBack (M : Matrix (CompBasis n) (CompBasis n) ℂ) (x y : CompBasis n) :
      sourceForwardThree M l (x, off) (y, on) = 0 := by
    simp [sourceForwardThree, localClockPairOp, clockPairOp, hBits', hOff]
  ext x y
  have hh := congrFun (congrFun h.eq (x, on)) (y, off)
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, hForward, hBack,
    star_zero, star_star, zero_add, add_zero] at hh
  exact hh.symm

/-- The final printed formula with a different forward gate is non-Hermitian,
even with both diagonal clock projectors included. -/
theorem three_mixed_last_not_hermitian {n L : ℕ} (hL : 2 ≤ L)
    (U V : Matrix (CompBasis n) (CompBasis n) ℂ) (hne : U ≠ V) :
    let l : Fin L := ⟨L - 1, by omega⟩
    let diag := basisProj (liftClock n L (prevPattern n L hL l)) +
      basisProj (liftClock n L (nextPattern n L hL l))
    ¬ (diag - sourceForwardThree U l - (sourceForwardThree V l)ᴴ).IsHermitian := by
  intro l diag h
  have hd : diag.IsHermitian := (basisProj_isHermitian _).add (basisProj_isHermitian _)
  rw [sub_sub] at h
  have hh := hd.sub h
  rw [sub_sub_cancel] at hh
  exact hne (three_mixed_transitions_eq l U V hh)

end Qatlib.Papers.AdiabEquiv04.MainResults
