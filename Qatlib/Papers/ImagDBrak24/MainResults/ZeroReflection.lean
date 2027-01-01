/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ZeroWires

/-!
# Measured circuits realizing the exponential in Eq. (208)

The logical width is n = m + 2. Counts refer to the complete native
sequences outside a single P(θ). Both implementations include the last
Toffoli, angle, resets, feedback and all data basis changes. The
matrices on the right are the same data-register exponential. In
Eq. (208) the angle is θ = √t.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ZeroReflection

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
open ZeroPlacement ZeroPrograms ZeroWires
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase (referenceMatrix)

variable {m : ℕ}

/-- View the physical measurement list as a record indexed by the work bits. -/
def record (bits : Reg (m+1)) : Reg ((pairs m).length+1) :=
  fun i => bits (Fin.cast (congrArg Nat.succ (pairs_length m)) i)

private theorem record_eq (bits : Reg (m+1)) : List.ofFn (record bits) = List.ofFn bits := by
  apply List.ext_getElem
  · simp [pairs_length]
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_ofFn]
  rfl

/-- Complete branch on n data wires and n−1 genuine zero flags. -/
def fresh (m : ℕ) (θ : ℝ) (bits : Reg (m+1)) : Trace (m+2+(m+1)) :=
  freshPulse (first m (m+1)) (second m (m+1)) (target m) (pairs m) θ (record bits)

/-- Complete branch on n data wires and two genuine zero flags. -/
def borrowed (m : ℕ) (θ : ℝ) (bits : Reg 2) : Trace (m+2+2) :=
  borrowedPulse (first m 2) (second m 2) (flag m 0) (flag m 1) (remaining m 2) θ bits

private theorem cast_count {w : Trace N} {q : Job} {t : Fin N} {k l : ℕ}
    {x : Reg N} {ok : Bool} (he : k = l) (h : Acts w q t k x ok) :
    Acts w q t l x ok := he ▸ h

/-- The fresh-flag word costs 4n−1 T gates plus one variable rotation.
All recorded outcomes are retained. The final work register is zero. -/
theorem fresh_execution (m : ℕ) (θ : ℝ) (bits : Reg (m+1)) :
    let w := fresh m θ bits
    tCount (gates w) = 4*(m+2)-1 ∧ phases w = [(target m,θ)] ∧
    (records w).map Prod.snd = List.ofFn bits ∧
    effect w * embedding (m+2) (m+1) =
      scale (m+1) • (embedding (m+2) (m+1) * referenceMatrix (m+2) θ) := by
  intro w
  obtain ⟨hc,hp,_,hr⟩ := fresh_cost (fresh_distinct m) θ (record bits)
  have ht := hc.2.1
  rw [fresh_sites,sites,List.length_ofFn] at ht
  refine ⟨ht,hp,hr.trans (record_eq bits),?_⟩
  apply realizes (m := record bits 0) (t := target m)
  intro x
  have h := fresh_basis (fresh_distinct m) θ (record bits) _ (fresh_clean x).1 (fresh_clean x).2
  rw [fresh_sites] at h
  have hl : (pairs m).length + 1 = m + 1 := congrArg Nat.succ (pairs_length m)
  exact cast_count hl h

/-- The borrowed-control word costs 8n−13 T gates plus one rotation.
Only the final clean flag and the first clean AND are measured. -/
theorem borrowed_execution (hm : 0 < m) (θ : ℝ) (bits : Reg 2) :
    let w := borrowed m θ bits
    tCount (gates w) = 8*(m+2)-13 ∧ phases w = [(flag m 1,θ)] ∧
    records w = [(flag m 1,bits 0),(flag m 0,bits 1)] ∧
    effect w * embedding (m+2) 2 =
      scale 2 • (embedding (m+2) 2 * referenceMatrix (m+2) θ) := by
  intro w
  have hne := borrowed_nonempty hm
  obtain ⟨hc,hp,hr⟩ := borrowed_cost (borrowed_distinct m) hne θ bits
  have ht := hc.2.1
  rw [all_sites,sites,List.length_ofFn] at ht
  refine ⟨ht,hp,hr,?_⟩
  apply realizes (m := bits 0) (t := flag m 1)
  intro x
  have h := borrowed_basis (borrowed_distinct m) hne θ bits (place 2 x)
    (Fin.append_right _ _ 0) (Fin.append_right _ _ 1)
  rw [all_sites] at h
  exact h

/-- For n≥3 the borrowed word saves exactly n−3 true work bits and
uses exactly 4(n−3) more T gates than the fresh word. Both differences
vanish at n=3. These are implementation costs, not optimality claims. -/
theorem tradeoff (hm : 0 < m) (θ : ℝ) (f : Reg (m+1)) (b : Reg 2) :
    m+1 = 2+(m-1) ∧
    tCount (gates (borrowed m θ b)) = tCount (gates (fresh m θ f)) + 4*(m-1) := by
  rw [(borrowed_execution hm θ b).1, (fresh_execution m θ f).1]
  omega

end Qatlib.Papers.ImagDBrak24.MainResults.ZeroReflection
