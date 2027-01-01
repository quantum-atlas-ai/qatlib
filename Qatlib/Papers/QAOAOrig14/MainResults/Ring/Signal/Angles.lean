/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Response
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Wave
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Converting the phase sequence to physical angles

The 2p inner phases enter in reverse execution order, one cost
and one mixer phase per layer. The first response phase and the
base phase are free and preserve the required zeros.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real Optimization
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)

/-- Phases associated with p layers, last physical layer first. -/
def gates : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → List ℂ
  | 0,_,_ => []
  | p+1,β,γ => wave (-(2*β (Fin.last p))) :: wave (γ (Fin.last p)) ::
      gates p (fun i => β i.castSucc) (fun i => γ i.castSucc)

/-- Any even list of unit phases has a preimage under the physical angle map. -/
theorem fill_angles (p : ℕ) (zs : List ℂ) (hph : ∀ z ∈ zs, IsPhase z)
    (hl : zs.length = 2*p) :
    ∃ a ∈ box p, gates p a.1 a.2 = zs := by
  induction p generalizing zs with
  | zero =>
    have he : zs = [] := by simpa using hl
    exact ⟨0,zero_in_box,he.symm⟩
  | succ p ih =>
    obtain _|⟨u,_|⟨v,zs⟩⟩ := zs
    · simp at hl
    · simp at hl
      omega
    obtain ⟨b,⟨hb,hb'⟩,hu⟩ := mixer_angle (hph u (by simp))
    obtain ⟨c,⟨hc,hc'⟩,hv⟩ := cost_angle (hph v (by simp))
    obtain ⟨⟨β,γ⟩,⟨⟨hβ,hγ⟩,hβ',hγ'⟩,he⟩ := ih zs (fun z h => hph z (by simp [h]))
      (by simp at hl; omega)
    refine ⟨(Fin.snoc β b,Fin.snoc γ c),⟨⟨fun i => ?_,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩,?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hb
      | cast i => simpa using hβ i
    · induction i using Fin.lastCases with
      | last => simpa using hc
      | cast i => simpa using hγ i
    · induction i using Fin.lastCases with
      | last => simpa using hb'
      | cast i => simpa using hβ' i
    · induction i using Fin.lastCases with
      | last => simpa using hc'
      | cast i => simpa using hγ' i
    · simp only [gates,Fin.snoc_last,Fin.snoc_castSucc,hu,hv]
      exact congrArg (fun t => u :: v :: t) he

/-- A feasible angle pair whose phase response is the target,
up to a unit base and a unit phase at the readout. -/
theorem angles (p : ℕ) :
    ∃ a ∈ box p, ∃ b u : ℂ, IsPhase b ∧ IsPhase u ∧
      responseP b (u :: gates p a.1 a.2) = target p := by
  obtain ⟨b,_|⟨u,zs⟩,hb,hz,hl,he⟩ := phases p
  · simp at hl
  obtain ⟨a,ha,ht⟩ := fill_angles p zs (fun z h => hz z (List.mem_cons_of_mem u h)) (by simpa using hl)
  exact ⟨a,ha,b,u,hb,hz u (by simp),by rw [ht,he]⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
