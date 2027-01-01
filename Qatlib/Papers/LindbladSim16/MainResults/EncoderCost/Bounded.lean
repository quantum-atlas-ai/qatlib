/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.EncoderCost.Schedule

@[expose] public section

/-!
# The per-segment order at bounded row count and an explicit encoder price
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.EncoderCost

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)

variable {u : ℕ} (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)

variable {ε : ℝ}

private theorem arithmetic {q h n a l g u w : ℕ} (B G y : ℕ)
    (hq : 0 < q) (hh : 0 < h)
    (hw : w ≤ 3+h*(2*a+11*l+23))
    (hg : g ≤ B*q*(n+l+1)) (hu : u ≤ G*h*(a+l+1)) :
    w+1+3*h*g+4*y+2048+6*u ≤ (4*y+2075+6*G+3*B)*(h*q*(n+a+l+1)) := by
  let s := h*q*(n+a+l+1)
  have hp : 1 ≤ s := Nat.succ_le_of_lt (by unfold s; positivity)
  have hs : h*(n+a+l+1) ≤ s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)
  have hb : w ≤ 3+23*s := by
    have ha : 2*a+11*l+23 ≤ 23*(n+a+l+1) := by omega
    linarith only [hw,Nat.mul_le_mul_left h ha,hs]
  have hc : h*g ≤ B*s := by
    have ha : n+l+1 ≤ n+a+l+1 := by omega
    unfold s
    exact (Nat.mul_le_mul_left h (hg.trans (Nat.mul_le_mul_left _ ha))).trans_eq (by ring)
  have hd : u ≤ G*s := by
    have ha : a+l+1 ≤ n+a+l+1 := by omega
    rw [Nat.mul_assoc] at hu
    exact hu.trans (Nat.mul_le_mul_left G ((Nat.mul_le_mul_left h ha).trans hs))
  change _ ≤ _*s
  linarith only [hb,hc,hd,Nat.mul_le_mul_left y hp,hp]

/-- The two auxiliary cost hypotheses are a fixed bound M on m
and a certified size factor G for the encoder. -/
def constant (M G : ℕ) := 4*denseCost 1+2075+6*G+3*(2*TwoWord.slope*(M+1))

theorem bounded {M G : ℕ} (hm : m ≤ M) (hq : 0 < q) (hh : 0 < h)
    (hu : u ≤ G*h*(Nat.clog 2 (r+1)+TwoWord.length m q+1)) (n k : ℕ) :
    charge n m q r h k u ≤
      k*(constant M G*(h*q*(n+Nat.clog 2 (r+1)+TwoWord.length m q+1))) := by
  rw [cost_eq]
  exact Nat.mul_le_mul_left k (arithmetic _ G (denseCost 1) hq hh
    (TwoWord.width m q r h) (TwoWord.fixed hm hq n) hu)

include hp in
/-- A restricted gate estimate for the complete encoded circuit.
The premise counts the full forward encoding with its address flags,
and the conclusion charges all inverses and the final discard. -/
theorem restricted {M G : ℕ} (hm : m ≤ M) (hq : 0 < q)
    (ht : 0 ≤ t) (hε : 0 < ε) (he : Ready L t ε u)
    (hu : let a := Truncation.allowance (segments L.scale t) ε
          u ≤ G*Truncation.slots a*(Nat.clog 2 (Truncation.iterations a+1)+TwoWord.length m q+1)) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let w := workspace m q r h k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤
        k*(constant M G*(h*q*(n+Nat.clog 2 (r+1)+TwoWord.length m q+1))) ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a r h w
  have hh : 0 < h := Truncation.cutoff_pos _
  obtain ⟨gs,hl,hq',hg,heq,ha⟩ := simulate L d hp ht hε he
  exact ⟨gs,hl,hq',hg.trans (bounded hm hq hh hu n k),heq,ha⟩

end Qatlib.Papers.LindbladSim16.MainResults.EncoderCost
