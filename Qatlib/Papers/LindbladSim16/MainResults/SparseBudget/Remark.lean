/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Simulation

@[expose] public section

/-!
# The poly(m) gate estimate at the unregularized time-precision ratio
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Plan Legal gates calls output)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError

private theorem idle (v : Fin D ≃ Reg n) {Ω : Type} (Q : Relative.Device Ω) :
    Relative.Realized Q v 0 (fun _ => 1) 0 := by
  have hh := Relative.realize_power v Native.digit
    (Relative.Compiled.idle Q (fun _ => Native.pair Native.digit v.toEmbedding)) false 0
  simp only [Native.space,pow_zero,zero_mul,zero_add] at hh
  exact hh

private theorem vacuous (L : Euler.Spec D m) (ht : 0 ≤ t) (he : 2 ≤ ε) :
    finiteDiamondNorm (1-L.flow t ht) ≤ ENNReal.ofReal ε := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (zero_le_two.trans he)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  have hi : tensorLeft (1 : Module.End ℂ (Operator D)) X = X := tensorLeft_id X
  rw [hi]
  refine ((Qatlib.Papers.RepeatedLind23.MainResults.Collision.triangle _ _).trans
    (add_le_add le_rfl (L.flow_contraction ht X))).trans ?_
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right he (Matrix.traceNorm_nonneg _)

theorem price_mono (hrs : r ≤ s) : price r ≤ price s := by
  have hi := inflation_mono hrs hrs hrs
  have hh : height r ≤ height s := Nat.add_le_add hrs hi
  have hm : mesh r ≤ mesh s := Nat.mul_le_mul_left _ hh
  have hd : digits r ≤ digits s := by unfold digits; gcongr
  have ht : lengthCap r ≤ lengthCap s := Nat.mul_le_mul_left _ hh
  have hq : listCap r ≤ listCap s := by unfold listCap; gcongr
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hi)
    (monotone hrs hd hm ht hrs hq (by omega))

theorem regular (hs : 1 ≤ τ) (he : 0 < ε) (hu : ε ≤ 2) :
    radius n d m τ ε ≤ n+d+m+(⌈Real.log (τ/ε)⌉₊+4) := by
  have hp := zero_lt_one.trans_le hs
  have hl : length τ (ε/2) = Real.log (τ/ε)+4*Real.log 2 := by
    rw [length,scale,max_eq_right hs,accuracy,min_eq_left (by linarith only [hu]),
      show τ/(ε/2/8) = τ/ε*2^4 by ring,Real.log_mul (div_pos hp he).ne' (by positivity),
      Real.log_pow,Nat.cast_ofNat]
  unfold radius
  apply Nat.add_le_add_left
  rw [Nat.ceil_le,Nat.cast_add,Nat.cast_ofNat,hl]
  linarith only [Nat.le_ceil (Real.log (τ/ε)),Real.log_two_lt_d9]

/-- Section 5's gate estimate with polynomial dependence on m.
Here S is a supplied operator-norm bound in the units of Eq. (12).
Both ordinary gates and fixed-width XOR queries are counted. -/
theorem remark (v : Fin D ≃ Reg n) (m d : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*S) :
    let τ := t*S
    let l := precision n m τ ε
    let Q := device v m d S l
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤
        τ * ((polynomial.eval (n+d+m+(⌈Real.log (τ/ε)⌉₊+4)) : ℕ):ℝ) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) - ω.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ l Q
  rcases le_total ε 2 with hu|hu
  · obtain ⟨w,gs,hl,hg,hw⟩ := simulate v m d hS ht he
    refine ⟨w,gs,hl,hg.trans ?_,hw⟩
    rw [scale,max_eq_right hs,eval,eval]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (price_mono (regular hs he hu)))
      (zero_le_one.trans hs)
  · obtain ⟨gs,hl,hg,hw⟩ := idle v Q
    refine ⟨0,gs,hl,?_,fun ω => ?_⟩
    · rw [Nat.eq_zero_of_le_zero hg,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hs) (Nat.cast_nonneg _)
    · rw [hw]
      exact vacuous ω.spec ht hu

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
