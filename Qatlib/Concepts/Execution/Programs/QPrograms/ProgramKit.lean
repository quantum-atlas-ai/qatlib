/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# A query word with classical readout

Open `Qatlib.Concepts.ProgramKit` to use `Program`. Fix the word and decoder before
supplying the oracle and input state. The decoder can forget workspace bits or compute
a classical statistic. Its fibers determine the outcome probabilities.

Counts are for one execution. A matrix instruction counts once regardless of the
number of wires or the cost of its synthesis. Neither state preparation outside the
word nor classical decoding is billed. A batch uses fresh inputs on every shot,
whereas `Program.prepend` composes words coherently without an intermediate readout.
-/

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.ProgramKit

/-- A fixed unitary circuit and the output computed from its final basis measurement. -/
structure Program (I O : Type*) [Fintype I] [DecidableEq I] where
  word : Circuit I
  unitary : IsUnitaryCircuit word
  decode : I → O

namespace Program

variable {I O : Type*} [Fintype I] [DecidableEq I] (p : Program I O)

/-- Oracle instructions per shot. -/
def queries : ℕ := QueryCount p.word

/-- Explicit matrix instructions per shot, excluding oracle calls. -/
def gates : ℕ := GateCount p.word

/-- Total number of instructions in the executed word. -/
def size : ℕ := Size p.word

/-- Every instruction is counted in exactly one of the two categories. -/
theorem size_eq_queries_add_gates : p.size = p.queries + p.gates := by
  suffices ∀ w : Circuit I, Size w = QueryCount w + GateCount w from this p.word
  intro w
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [ih] <;> omega

/-- Execute from the supplied state before reading out any wires. -/
noncomputable def run (U : Matrix I I ℂ) (ψ : QState I) : QState I := Run U p.word ψ

/-- The Born mass of a decoded output, summing over all discarded basis labels. -/
noncomputable def prob [DecidableEq O] (U : Matrix I I ℂ) (ψ : QState I) (o : O) : ℝ :=
  MeasureProb (p.run U ψ) (Finset.univ.filter fun i => p.decode i = o)

/-- A valid oracle preserves normalization through the complete word. -/
theorem normalized {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    {ψ : QState I} (hψ : Normalized ψ) : Normalized (p.run U ψ) :=
  p.unitary.normalized_run hU hψ

/-- All output masses are nonnegative, even on unnormalized input. -/
theorem prob_nonneg [DecidableEq O] (U : Matrix I I ℂ) (ψ : QState I) (o : O) :
    0 ≤ p.prob U ψ o :=
  measureProb_nonneg _ _

/-- The decoder partitions the normalized output, including non-injective readouts. -/
theorem sum_prob [Fintype O] [DecidableEq O] {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {ψ : QState I} (hψ : Normalized ψ) :
    ∑ o, p.prob U ψ o = 1 :=
  (Finset.sum_fiberwise Finset.univ p.decode (BornProb (p.run U ψ))).trans
    (bornProb_sum_eq_one (p.normalized hU hψ))

/-- Full readout returns the individual Born weights. -/
theorem prob_of_decode_eq_id (q : Program I I) (h : q.decode = id)
    (U : Matrix I I ℂ) (ψ : QState I) (i : I) :
    q.prob U ψ i = BornProb (q.run U ψ) i := by
  simp [prob, MeasureProb, h, Finset.sum_filter]

/-- With no oracle instructions the whole output law is independent of the oracle. -/
theorem prob_eq_of_queries_eq_zero [DecidableEq O] (h : p.queries = 0)
    (U V : Matrix I I ℂ) (ψ : QState I) : p.prob U ψ = p.prob V ψ := by
  funext o
  unfold prob run
  rw [run_eq_of_queryCount_eq_zero U V p.word h ψ]

/-- Prefix a coherent computation, retaining the final decoder. -/
def prepend (w : Circuit I) (hw : IsUnitaryCircuit w) : Program I O where
  word := w ++ p.word
  unitary := (isUnitaryCircuit_append _ _).mpr ⟨hw, p.unitary⟩
  decode := p.decode

/-- A prefix feeds its output state into the original computation. -/
theorem prob_prepend [DecidableEq O] (w : Circuit I) (hw : IsUnitaryCircuit w)
    (U : Matrix I I ℂ) (ψ : QState I) :
    (p.prepend w hw).prob U ψ = p.prob U (Run U w ψ) := by
  funext o
  simp only [prob, prepend, run, run_append]
  rfl

/-- The prefixed queries are charged exactly once. -/
@[simp] theorem queries_prepend (w : Circuit I) (hw : IsUnitaryCircuit w) :
    (p.prepend w hw).queries = QueryCount w + p.queries :=
  queryCount_append w p.word

/-- The prefixed gates are charged exactly once. -/
@[simp] theorem gates_prepend (w : Circuit I) (hw : IsUnitaryCircuit w) :
    (p.prepend w hw).gates = GateCount w + p.gates :=
  gateCount_append w p.word

end Program

end Qatlib.Concepts.ProgramKit
