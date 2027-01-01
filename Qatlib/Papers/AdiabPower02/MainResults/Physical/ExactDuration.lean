/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochResidual
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact constant-duration endpoint for every Hamming register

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

/-- A uniform certificate for the residual in all three differential equations. -/
theorem certified (hs : s ∈ Ioo (0:ℝ) (1/2)) : Fits approx 12 (1/64) s := by
  have hd := ((hasDerivAt_id' s).const_mul (4:ℝ)).sub_const (1:ℝ)
  have hx := ((dp _).comp s hd).div_const D
  have hy := ((dq _).comp s hd).div_const D
  have hz := ((dr _).comp s hd).div_const D
  refine ⟨tail (-25438564944) 26558796456 (4*s-1)/D,
    tail (-53353489590) (-527275170) (4*s-1)/D,
    tail (-131673750768) 26558796456 (4*s-1)/D,
    small (by norm_num [D]) hs,small (by norm_num [D]) hs,small (by norm_num [D]) hs,
    hx.congr_deriv ?_,hy.congr_deriv ?_,hz.congr_deriv ?_⟩ <;> simp only [approx] <;> ring

/-- The rational margins suffice to determine the sign for the exact solution. -/
theorem negative : shoot 12 < 0 := by
  have he := Bloch.compare (equation 12) smooth le_rfl (show (1/2:ℝ) ≤ 1 by norm_num)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 1/64) (fun _ hs => certified hs)
  have h1 := first (physical 12) (start 12)
  have h2 := (abs_le.mp (score_change (physical 12) approx (1/2))).2
  have h3 : score approx (1/2) < -3/50 := last
  unfold shoot
  linarith only [he,h1,h2,h3]

end Witness

/-- A single positive duration below twelve reaches the all-zero state with
probability one for every register size. This result is only about the endpoint. -/
theorem constant_duration :
    ∃ T ∈ Ioo (0:ℝ) 12, ∀ n : ℕ,
      BornProb (IndependentRegister.run n T T) (ZeroStr n) = 1 := by
  obtain ⟨T,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 12 by norm_num)
    Bloch.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (shoot 12) (shoot 0) from ⟨Witness.negative.le,by rw [positive]; norm_num⟩)
  have hT : 0 < T := ht.1.lt_of_ne (by rintro rfl; linarith [positive])
  have hu : T < 12 := ht.2.lt_of_ne (by rintro rfl; linarith [Witness.negative])
  exact ⟨T,⟨hT,hu⟩,exact_run hT he⟩

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
