/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Remark
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Pauli

@[expose] public section

/-!
# An explicit polynomial for arbitrary polynomial input bounds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)

variable {D n m q b h k : ℕ}

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Native (Realized factor)

variable {s t τ ε : ℝ}

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)

open Polynomial

theorem price_mono {M Q : ℕ} (hm : m ≤ M) (hq : q ≤ Q) (n : ℕ) :
    price n m q ≤ price n M Q := by
  have ha : letters m q ≤ letters M Q := by
    unfold letters
    gcongr
  unfold price polynomial storage rowPrice rejection relabel load logic network table
  gcongr

/-- An actual polynomial in the system width. M and Q may be any
natural-coefficient polynomial upper bounds on the two input lengths. -/
def family (M Q : Polynomial ℕ) : Polynomial ℕ :=
  let a := (M+1)+(1+Q+M*Q^2)+4
  let u := 12+(X+X+X)*2
  let T := 768*(a+2)^3*(128*(a+1)^2)^2
  let R := 768*(u+4)^3*32^2
  let S := 4*(10+6*a)*u^2+13+3*a
  let H := 60+16*a+2*S
  let B := 13+4*a+H
  let C := Polynomial.C Wires.cellPrice*H+a
  let P := 2*R+3*T
  let A := 3*(2*C+P)+2
  let W := 3*A+(1+X)*T
  16*(4000000*(B+3*W+100352)+768*(3*X+1)^3)

theorem family_eval (M Q : Polynomial ℕ) (n : ℕ) :
    (family M Q).eval n = 16 * price n (M.eval n) (Q.eval n) := by
  simp only [family,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one,eval_ofNat]
  rfl

/-- Remark 3 with a single polynomial independent of time, precision,
the generator and the particular circuit. The supplied gates are the
phased Pauli products from Eqs. (5) and (6). -/
theorem pauli (M Q : Polynomial ℕ)
    (hm : m ≤ M.eval n) (hq : q ≤ Q.eval n)
    (hh : ∀ i, ∃ θ s, L.energy.gate i = Native.phased d θ s)
    (hj : ∀ j i, ∃ θ s, (L.jumps j).gate i = Native.phased d θ s)
    (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*L.scale) (hx : 1 < Real.log (t*L.scale/ε)) :
    ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        (((family M Q).eval n : ℕ) : ℝ)*factor (t*L.scale) ε ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  have hh' := remark L d (Native.pauli_tables d L hh hj) ht he hs hx
  obtain ⟨w,gs,hl,hc,hg,hw⟩ := hh'
  refine ⟨w,gs,hl,hc,hg.trans ?_,hw⟩
  rw [family_eval,Nat.cast_mul,Nat.cast_ofNat]
  have hf : 0 ≤ factor (t*L.scale) ε :=
    (mul_nonneg (zero_le_one.trans hs) (zero_lt_one.trans hx).le).trans
      (Native.factor_lower (zero_le_one.trans hs) hx)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (price_mono hm hq n)) (by norm_num)) hf

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
