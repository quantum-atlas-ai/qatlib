/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.CostLayer
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.MixerLayer
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Recurrence

@[expose] public section

/-!
# The physical ring realizes the synthesized response

Starting with the actual uniform state, each cost step changes
from site to bond coordinates and each mixer step changes back.
An induction by final layer gives the required list order.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)

variable {n p : ℕ}

/-- Split off the final physical cost-mixer pair for an arbitrary cost. -/
theorem last_layer {V : Type} [DecidableEq V] [Fintype V]
    (β γ : Fin (p+1) → ℝ) (C : (V → Bool) → ℝ) :
    circuit (p+1) β γ C = step (β (Fin.last p)) (γ (Fin.last p)) C *
      circuit p (fun i => β i.castSucc) (fun i => γ i.castSucc) C := by
  induction p with
  | zero =>
    rw [circuit,circuit,circuit,Matrix.one_mul,Matrix.mul_one]
    rfl
  | succ p ih =>
    rw [circuit,ih,Matrix.mul_assoc]
    conv_rhs => rw [circuit]
    rfl

private theorem last_state (β γ : Fin (p+1) → ℝ) :
    state β γ (marked n) =
    mixed (β (Fin.last p)) (phased (γ (Fin.last p))
      (state (fun i : Fin p => β i.castSucc) (fun i => γ i.castSucc) (marked n))) := by
  rw [state,last_layer,step,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rfl

/-- An arbitrary unit base phase is compatible with the initial product state. -/
theorem initial (k : Site n) {b : ℂ} (hb : IsPhase b) :
    realizes k b [] (siteP k (plus _)) (siteQ k (plus _)) := by
  have hn : b ≠ 0 := by
    intro h
    simp [IsPhase,h] at hb
  have he (j : Site n) : left j (plus _) = right j (plus _) := rfl
  refine ⟨b⁻¹ • siteP k (plus _),?_,?_⟩
  · simp [smul_smul,hn]
  · simp [siteQ,he,mode]

variable (hn : Even (n+3)) (k : Site n) {b : ℂ}
include hn

/-- A physical cost phase followed by a mixer phase implements
two signal updates, with a common residual vector. -/
theorem layer (β γ : ℝ) {ψ : Ket n} (hs : symmetric ψ)
    {zs : List ℂ} (h : realizes k b zs (siteP k ψ) (siteQ k ψ)) :
    realizes k b (wave (-(2*β)) :: wave γ :: zs)
      (siteP k (mixed β (phased γ ψ))) (siteQ k (mixed β (phased γ ψ))) := by
  have ht : realizes k b (wave γ :: zs) (bondP k (phased γ ψ)) (bondQ k (phased γ ψ)) := by
    rw [bondP_phase,bondQ_phase,forwardP hn k ψ hs,forwardQ hn k ψ hs]
    exact advance k b zs h _ _
  rw [siteP_mix,siteQ_mix,backwardP hn k _ (symmetric_phase _ _ hs),
    backwardQ hn k _ (symmetric_phase _ _ hs)]
  exact advance k b _ ht _ _

/-- Full-register evaluation in the actual source circuit at any depth. -/
theorem evaluation (hb : IsPhase b) (β γ : Fin p → ℝ) :
    symmetric (state β γ (marked n)) ∧
      realizes k b (gates p β γ) (siteP k (state β γ (marked n)))
        (siteQ k (state β γ (marked n))) := by
  induction p with
  | zero =>
    rw [state,circuit,Matrix.one_mulVec,gates]
    exact ⟨fun _ => rfl,initial k hb⟩
  | succ p ih =>
    obtain ⟨hs,ht⟩ := ih (fun i => β i.castSucc) (fun i => γ i.castSucc)
    rw [last_state,gates]
    exact ⟨symmetric_mix _ _ (symmetric_phase _ _ hs),layer hn k _ _ hs ht⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
