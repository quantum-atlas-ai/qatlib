/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.CoherentBorrow

/-!
# A fully coherent implementation with two true work bits

For comparison with the syntax of Eq. (210) in [GluzaEtAl2024ImagDBrak],
this circuit measures neither borrowed inputs nor genuine clean bits.
Its native expenses are those of two literal copies up to adjoint. The
counts describe these two implementations, without any optimality claim.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.CoherentReflection

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open PairedPhase
open CoherentBorrow CoherentPulse ZeroControls ZeroWires ZeroPlacement
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase (referenceMatrix)

variable {m : ℕ}

/-- Zero-address phase with literal adjoint, one angle and no measurements. -/
def execute (exactLast : Bool) (m : ℕ) (θ : ℝ) : Trace (m+2+2) :=
  wrap (sites (m+2) 2)
    (pulse (forward exactLast (first m 2) (second m 2) (flag m 0) (flag m 1)
      (remaining m 2)) (flag m 1) θ)

private theorem basis (hm : 0 < m) (exactLast : Bool) (θ : ℝ) (x : Reg (m+2)) :
    Acts (execute exactLast m θ) (.mcp θ false) (flag m 1) 0 (place 2 x)
      (zeroAddress (sites (m+2) 2) (place 2 x)) := by
  have hn : (sites (m+2) 2).Nodup := List.nodup_ofFn.mpr (Fin.castAdd_injective _ _)
  have hx (i : Fin 2) : complement (sites (m+2) 2) (place 2 x) (flag m i) = false := by
    rw [complement, flag, ite_eq_right (outside _)]
    exact Fin.append_right _ _ i
  obtain ⟨y,c,hy,he⟩ := forward_basis (borrowed_distinct m) (borrowed_nonempty hm)
    exactLast _ (hx 0) (hx 1)
  have hc := forward_cost (borrowed_distinct m) (borrowed_nonempty hm) exactLast
  have h := pulse_basis hc (flag m 1) θ he
  rw [hy,all_sites] at h
  exact wrap_basis hn _ h

/-- The actual exponential is realized coherently with no measurements,
on every input. A seven-T last write and its inverse add six T and six
CZ to the version using a relative last write. -/
theorem coherent_execution (hm : 0 < m) (exactLast : Bool) (θ : ℝ) :
    let w := execute exactLast m θ
    Costs w (8*(m+1)+(if exactLast then 6 else 0))
      (6*(m+1)+(if exactLast then 6 else 0)) 0 1 ∧
    phases w = [(flag m 1,θ)] ∧ effect w * embedding (m+2) 2 =
      embedding (m+2) 2 * referenceMatrix (m+2) θ := by
  intro w
  have hc := forward_cost (borrowed_distinct m) (borrowed_nonempty hm) exactLast
  obtain ⟨hc,hp⟩ := pulse_cost hc (flag m 1) θ
  have hl : (remaining m 2).length = m := List.length_ofFn
  rw [hl] at hc
  refine ⟨?_,(wrap_labels _ _).2.trans hp,?_⟩
  · have h := wrap_cost (sites (m+2) 2) hc
    change Costs (wrap _ _) _ _ 0 1
    convert h using 1 <;> split <;> omega
  · have h := realizes (basis hm exactLast θ)
    simpa only [scale,pow_zero,one_smul] using h

/-- With a full Toffoli pair the T count is 8n−2. The relative pair
costs 8n−8. Replacing the two true clean erasures in the measured
word by a literal inverse changes its T total by 11 or 5 respectively. -/
theorem measured_comparison (hm : 0 < m) (θ : ℝ) (bits : Reg 2) :
    let paid := tCount (gates (ZeroReflection.borrowed m θ bits))
    tCount (gates (execute true m θ)) = paid+11 ∧
    tCount (gates (execute false m θ)) = paid+5 := by
  dsimp only
  rw [(coherent_execution hm true θ).1.2.1, (coherent_execution hm false θ).1.2.1,
    (ZeroReflection.borrowed_execution hm θ bits).1]
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

end Qatlib.Papers.ImagDBrak24.MainResults.CoherentReflection
