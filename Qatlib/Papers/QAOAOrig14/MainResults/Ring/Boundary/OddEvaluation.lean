/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.OddLayer
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.OddResponse
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Evaluation

@[expose] public section

/-!
# Exact success on the ordinary odd ring at depth (N−1)/2

The antiperiodic change of coordinates recovers the same polynomial
recurrence as on the marked ring. Evaluating the odd-ring target
gives an optimal measured string with probability one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Matrix Signal Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)

variable {n p : ℕ} {b : ℂ}

private theorem last_ordinary (β γ : Fin (p+1) → ℝ) :
    state β γ (plain n) =
    mixed (β (Fin.last p)) (costAction (γ (Fin.last p))
      (state (fun i : Fin p => β i.castSucc) (fun i => γ i.castSucc) (plain n))) := by
  rw [state,last_layer,step,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rfl

/-- A pair of conjugate phase updates for the ordinary odd ring. -/
theorem odd_layer (hn : Odd (n+3)) (k : Site n) (β γ : ℝ) {ψ : Ket n}
    (hs : symmetric ψ) {zs : List ℂ} (h : realizes k b zs (siteP k ψ) (siteQ k ψ)) :
    realizes k b (wave (-(2*β)) :: wave γ :: zs)
      (siteP k (mixed β (costAction γ ψ))) (siteQ k (mixed β (costAction γ ψ))) := by
  have ht : realizes k b (wave γ :: zs) (oddP k (costAction γ ψ)) (oddQ k (costAction γ ψ)) := by
    rw [oddP_cost,oddQ_cost,odd_forwardP hn k ψ hs,odd_forwardQ hn k ψ hs]
    exact advance k b zs h _ _
  rw [siteP_mix,siteQ_mix,odd_backwardP hn k _ (symmetric_cost _ _ hs),
    odd_backwardQ hn k _ (symmetric_cost _ _ hs)]
  exact advance k b _ ht _ _

/-- The ordinary circuit has this response pair at every depth. -/
theorem odd_evaluation (hn : Odd (n+3)) (k : Site n)
    (hb : IsPhase b) (β γ : Fin p → ℝ) :
    symmetric (state β γ (plain n)) ∧
      realizes k b (gates p β γ) (siteP k (state β γ (plain n)))
        (siteQ k (state β γ (plain n))) := by
  induction p with
  | zero =>
    rw [state,circuit,Matrix.one_mulVec,gates]
    exact ⟨fun _ => rfl,initial k hb⟩
  | succ p ih =>
    obtain ⟨hs,ht⟩ := ih (fun i => β i.castSucc) (fun i => γ i.castSucc)
    rw [last_ordinary,gates]
    exact ⟨symmetric_mix _ _ (symmetric_cost _ _ hs),odd_layer hn k _ _ hs ht⟩

variable (hn : n+3 = 2*p+1)
include hn

/-- At the odd boundary the physical state has all the specified zeros. -/
theorem odd_filtered_state (β γ : Fin p → ℝ) {u : ℂ} (hb : IsPhase b) (hu : IsPhase u)
    (he : responseP b (u :: gates p β γ) = oddTarget p) :
    oddFiltered (state β γ (plain n)) := by
  intro x k hk
  have hN : Odd (n+3) := ⟨p,hn⟩
  obtain ⟨hs,hr⟩ := odd_evaluation hN k hb β γ
  have h := advance k b _ hr u 1
  rw [← odd_forwardP hN k _ hs,← odd_forwardQ hN k _ hs,Matrix.one_mulVec,Matrix.one_mulVec] at h
  have hz := first_zero k b _ h (by rw [he]; exact odd_zeros hn hk)
  have hx := congrFun hz x
  rw [Pi.smul_apply,smul_eq_mul,oddP,Pi.smul_apply,smul_eq_mul,mode_apply,Pi.zero_apply] at hx
  have hu' : u ≠ 0 := by
    intro heq
    simp [IsPhase,heq] at hu
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hu')).resolve_left (wave_ne _)

/-- Every supported output string of the ordinary ring is optimal
at the angles synthesized for the boundary size. -/
theorem ordinary_support :
    ∃ a ∈ box p, ∀ x, state a.1 a.2 (plain n) x ≠ 0 → plain n x = ((n+2:ℕ):ℝ) := by
  obtain ⟨a,ha,b,u,hb,hu,he⟩ := odd_angles p
  exact ⟨a,ha,fun _ hx => odd_support ⟨p,hn⟩ (odd_filtered_state hn _ _ hb hu he) hx⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
