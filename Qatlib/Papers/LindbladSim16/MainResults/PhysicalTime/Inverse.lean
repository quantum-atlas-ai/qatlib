/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Coefficients

@[expose] public section

/-!
# A polynomially small lower time still permits the physical-time factor
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {D n m q : ℕ} {s t ε c : ℝ}

open Polynomial

private theorem envelope (ht : 0 < t) (he : 0 < ε) (hu : ε ≤ 2)
    (hx : 1 < Real.log (t/ε)) (hc : 0 ≤ c) (hs : 1 ≤ (c+1)*t) :
    scale t*length t ε^2 ≤ ((c+1)*(c+4)^2)*t*Real.log (t/ε)^2 := by
  have h : scale t ≤ (c+1)*t :=
    max_le hs (le_mul_of_one_le_left ht.le (by linarith only [hc]))
  have ha := Real.log_le_log (div_pos (time_pos t) (precision_pos he))
    (div_le_div_of_nonneg_right h (precision_pos he).le)
  rw [mul_div_assoc,Real.log_mul (by positivity) (div_pos ht (precision_pos he)).ne'] at ha
  have hb : Real.log (t/accuracy ε) = Real.log (t/ε) + 3*Real.log 2 := by
    rw [accuracy,min_eq_left hu,show t/(ε/8) = t/ε*2^3 by ring,
      Real.log_mul (div_pos ht he).ne' (by positivity),Real.log_pow,Nat.cast_ofNat]
  have hl : length t ε ≤ (c+4)*Real.log (t/ε) := by
    unfold length
    linarith only [ha,hb,hx,Real.log_two_lt_d9,
      Real.log_le_sub_one_of_pos (show 0 < c+1 by positivity),
      mul_le_mul_of_nonneg_left hx.le hc]
  exact (mul_le_mul h (pow_le_pow_left₀ (zero_lt_one.trans (length_gt t he)).le hl 2)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- Multiplying the physical-time polynomial by (B+1)(B+4)²
absorbs the lower bound t ≥ 1/(B(n)+1). -/
def adjusted (M Q S B : Polynomial ℕ) := price M Q S*((B+1)*(B+4)^2)

theorem inverse_polynomial (L : Lists D m q) (d : Fin D ≃ Reg n)
    (M Q S B : Polynomial ℕ) (hm : m ≤ M.eval n) (hq : q ≤ Q.eval n)
    (hs : L.scale ≤ S.eval n) (hp : Native.ProductLists d L)
    (ht : 0 < t) (he : 0 < ε) (hx : 1 < Real.log (t/ε))
    (hb : 1 ≤ (((B.eval n:ℕ):ℝ)+1)*t) :
    Achieves L d t ht.le ε ((((adjusted M Q S B).eval n:ℕ):ℝ)*t*Real.log (t/ε)^2) := by
  rcases le_total ε 2 with hu | hu
  · apply (all_times L d M Q S hm hq hs hp ht.le he).mono
    refine (mul_le_mul_of_nonneg_left (envelope ht he hu hx (Nat.cast_nonneg _) hb)
      (Nat.cast_nonneg ((price M Q S).eval n))).trans_eq ?_
    simp only [adjusted,eval_mul,eval_pow,eval_add,eval_one,eval_ofNat]
    push_cast
    ring
  · exact achieves (identity d) (by rw [Nat.cast_zero]; positivity) (vacuous L ht.le hu)

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
