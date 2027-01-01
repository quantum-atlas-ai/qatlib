/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Cosine
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.FourierModel.FourierDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized tensor modes and the uniform initial state

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.QueryComplexity.FourierModel.FourierDefs
open Qatlib.Concepts.QuditTeleport.TeleportCore

/-- Spatial eigenmodes use the library's normalized tensor of cyclic characters. -/
abbrev mode (m : V n d) := fourierTensor m

private theorem wave_prod (m x : V n d) :
    ∏ i, ZMod.stdAddChar (m i * x i) = wave m x := by
  unfold wave
  generalize (univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.map_add_eq_mul,ih]

theorem mode_apply (m x : V n d) :
    mode m x = (Real.sqrt ((n : ℝ)^d) : ℂ)⁻¹ * wave m x := by
  have h : Real.sqrt ((n : ℝ)^d) = Real.sqrt n ^ d := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt n ^ d by positivity),← pow_mul,mul_comm,
      pow_mul,Real.sq_sqrt (by positivity)]
  simp only [mode,fourierTensor,charState_apply,prod_mul_distrib,wave_prod,prod_const,
    card_univ,Fintype.card_fin,inv_pow,h,Complex.ofReal_pow]

theorem mode_zero (n d : ℕ) [NeZero n] : mode (0 : V n d) = Uniform (V n d) := by
  funext x
  rw [mode_apply,zero_wave,mul_one,Uniform,volume,Nat.cast_pow]

theorem mode_orthogonal (m l : V n d) :
    Inner (mode m) (mode l) = if m = l then 1 else 0 :=
  fourierTensor_orthonormal m l

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
