/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.BooleanFourier.Hypercontract.FourthMoment
import Qatlib.Foundations.BooleanFourier.TailInfluence.SpectralTail
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.BooleanFourier
open CubeExpansion KwiseMoments TailInfluence Hypercontract

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → SignCube (Fin 12))
    (h : KWiseIndependent X 8) (f : SignCube (Fin 12) → ℝ) (hf : DegreeAtMost f 2) :
    uniformMean (fun ω => f (X ω) ^ 4) = uniformMean (fun x => f x ^ 4) :=
  h.uniformMean_pow_eq hf (by decide)

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → SignCube (Fin 3))
    (h : ∀ s : Finset (Fin 3), s.card ≤ 2 → s ≠ ∅ →
      uniformMean (fun ω => character s (X ω)) = 0) :
    KWiseIndependent X 2 :=
  (kWiseIndependent_iff_character X 2).mpr h

example : KWiseIndependent (parityExtension (ι := Fin 7)) 7 := by
  simpa using (parityExtension_kWiseIndependent (ι := Fin 7))

example : ¬ KWiseIndependent (parityExtension (ι := Fin 7)) 8 := by
  simpa using (parityExtension_not_full (ι := Fin 7))

example (x : SignCube (Fin 7)) (i : Fin 7) : parityExtension x (some i) = x i := rfl

example (f : SignCube (Fin 3) → ℝ) : tailMass f 0 = uniformVariance f := tailMass_zero f

example (f : SignCube (Fin 3) → ℝ) :
    tailMass f 0 + tailMass f 1 + tailMass f 2 = totalInfluence f := by
  simpa [Finset.sum_range_succ] using sum_tailMass f

example (f : SignCube (Fin 3) → ℝ) :
    tailMass f 1 ≤ totalInfluence f / 2 := by
  have h := tailMass_le_totalInfluence_div f 1
  norm_num at h
  exact h

example (f : SignCube (Fin 3) → ℝ) (hf : DegreeAtMost f 2) :
    uniformMean (fun x => f x ^ 4) ≤ 81 * uniformMean (fun x => f x ^ 2) ^ 2 := by
  have h := fourthMoment_le f hf
  norm_num at h
  exact h

example (f : SignCube (Fin 3) → ℝ) (hf : DegreeAtMost f 2) :
    Real.sqrt (uniformMean (fun x => f x ^ 2)) / 9 ≤ uniformMean (fun x => |f x|) := by
  have h := mean_abs_ge_rms_div f hf
  norm_num at h
  exact h
