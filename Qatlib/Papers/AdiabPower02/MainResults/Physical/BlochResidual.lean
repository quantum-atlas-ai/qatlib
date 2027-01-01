/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking the three polynomial differential identities

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

namespace Witness

/-- Exact residual identity for the X coordinate in the centered variable. -/
theorem dp (x : ℝ) :
    HasDerivAt p ((3*(x+1)*q x +
      tail (-25438564944) 26558796456 x)/4) x := by
  have h := hasDerivAt_id' x
  have hv := hasDerivAt_const x (13972484915200:ℝ)
    |>.sub (h.const_mul 2364958310400)
    |>.sub ((h.pow 2).const_mul 2402117222400)
    |>.sub ((h.pow 3).const_mul 206988902400)
    |>.add ((h.pow 4).const_mul 693710438400)
    |>.sub ((h.pow 5).const_mul 26986659840)
    |>.sub ((h.pow 6).const_mul 156481920000)
    |>.add ((h.pow 7).const_mul 50385438720)
    |>.add ((h.pow 8).const_mul 10578217680)
    |>.sub ((h.pow 9).const_mul 11486408400)
    |>.add ((h.pow 10).const_mul 2511988875)
  refine hv.congr_deriv ?_
  simp only [q,tail]
  ring

/-- Exact residual identity for the Y coordinate in the centered variable. -/
theorem dq (x : ℝ) :
    HasDerivAt q ((3*((3-x)*r x - (x+1)*p x) +
      tail (-53353489590) (-527275170) x)/4) x := by
  have h := hasDerivAt_id' x
  have hv := hasDerivAt_const x (-3153277747200:ℝ)
    |>.sub (h.const_mul 3252368179200)
    |>.add ((h.pow 2).const_mul 2424412569600)
    |>.add ((h.pow 3).const_mul 1275376435200)
    |>.sub ((h.pow 4).const_mul 1455287500800)
    |>.add ((h.pow 5).const_mul 203432140800)
    |>.add ((h.pow 6).const_mul 266831953920)
    |>.sub ((h.pow 7).const_mul 153997632000)
    |>.add ((h.pow 8).const_mul 16160731200)
    |>.add ((h.pow 9).const_mul 17332453800)
    |>.sub ((h.pow 10).const_mul 8852932152)
  refine hv.congr_deriv ?_
  simp only [p,r,tail]
  ring

/-- Exact residual identity for the Z coordinate in the centered variable. -/
theorem dr (x : ℝ) :
    HasDerivAt r ((-3*(3-x)*q x +
      tail (-131673750768) 26558796456 x)/4) x := by
  have h := hasDerivAt_id' x
  have hv := hasDerivAt_const x (3211998003200:ℝ)
    |>.add (h.const_mul 7094874931200)
    |>.add ((h.pow 2).const_mul 2476435046400)
    |>.sub ((h.pow 3).const_mul 2631401472000)
    |>.sub ((h.pow 4).const_mul 262821888000)
    |>.add ((h.pow 5).const_mul 846185840640)
    |>.sub ((h.pow 6).const_mul 258197990400)
    |>.sub ((h.pow 7).const_mul 63971112960)
    |>.add ((h.pow 8).const_mul 68327329680)
    |>.sub ((h.pow 9).const_mul 16873318800)
    |>.sub ((h.pow 10).const_mul 2687747265)
  refine hv.congr_deriv ?_
  simp only [q,tail]
  ring

end Witness

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
