/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Communication.HybridComm.ProtocolModel.ClassicalPrefix
public import Qatlib.Concepts.Information.Communication.HybridComm.ProtocolModel.QuantumRounds

@[expose] public section

/-!
# Restricting a hybrid protocol to a transcript

On finite input alphabets, a deterministic classical prefix selects a quantum continuation.
Once the transcript is fixed, the continuation is an ordinary two-party quantum protocol
on its rectangle, with the same outcome law and message lengths. The two-phase model follows
[Wu–Yang–Yao, Section 2.3](https://arxiv.org/html/2511.17227v2#Concepts.SS3).
Each continuation may use its own input-independent prior state. The finitely many required
states can be pre-shared, since the entanglement dimension is uncharged in this model.
The results concern finite schedules and worst-case error and do not assert a lifting bound.
-/

namespace Qatlib.Concepts.HybridComm

/-- An entanglement-assisted continuation, with a fixed joint initial state and local schedule. -/
structure QuantumProtocol (X Y O : Type) [Fintype O] where
  aliceDim : ℕ
  bobDim : ℕ
  prior : JointState (Fin aliceDim) (Fin bobDim)
  rounds : QuantumRounds X Y O aliceDim bobDim

namespace QuantumProtocol

variable {X Y O : Type} [Fintype O]

/-- The total number of communicated qubits across the whole schedule. -/
def qubits (P : QuantumProtocol X Y O) : ℕ :=
  P.rounds.messageLengths.sum

/-- The output distribution at a pair of local inputs. -/
noncomputable def output (P : QuantumProtocol X Y O) (x : X) (y : Y) : OutcomeLaw O :=
  P.rounds.run x y P.prior

/-- The error bound holds pointwise on the specified input promise. -/
def ComputesOn (P : QuantumProtocol X Y O) (promise : X → Y → Prop)
    (answer : X → Y → O) (ε : ℝ) : Prop :=
  ∀ x y, promise x y → (P.output x y).error (answer x y) ≤ ε

/-- A promise problem has a quantum protocol with at most the given qubits and worst-case error. -/
def SolvableWithin (promise : X → Y → Prop) (answer : X → Y → O) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ P : QuantumProtocol X Y O, P.qubits ≤ q ∧ P.ComputesOn promise answer ε

variable {X' Y' : Type}

/-- Substitute the two local input maps without changing the shared state. -/
def comap (P : QuantumProtocol X Y O) (f : X' → X) (g : Y' → Y) : QuantumProtocol X' Y' O :=
  ⟨P.aliceDim, P.bobDim, P.prior, P.rounds.comap f g⟩

/-- Substitution preserves the total qubit count. -/
@[simp] theorem qubits_comap (P : QuantumProtocol X Y O) (f : X' → X) (g : Y' → Y) :
    (P.comap f g).qubits = P.qubits := by
  simp [qubits, comap]

/-- Substitution preserves the entire output law at the mapped inputs. -/
@[simp] theorem output_comap (P : QuantumProtocol X Y O) (f : X' → X) (g : Y' → Y)
    (x : X') (y : Y') : (P.comap f g).output x y = P.output (f x) (g y) := by
  simp [output, comap]

/-- The same uniform bounds hold after further local restriction of a promise problem. -/
theorem solvable_within_comap {promise : X → Y → Prop} {answer : X → Y → O}
    {ε : ℝ} {q : ℕ} (h : SolvableWithin promise answer ε q) (f : X' → X) (g : Y' → Y) :
    SolvableWithin (fun x y => promise (f x) (g y)) (fun x y => answer (f x) (g y)) ε q := by
  obtain ⟨P, hq, hε⟩ := h
  refine ⟨P.comap f g, by simpa using hq, ?_⟩
  intro x y hxy
  rw [output_comap]
  exact hε (f x) (g y) hxy

end QuantumProtocol

/-- A classical prefix followed by a quantum protocol chosen using the public transcript. -/
structure HybridProtocol (X Y O : Type) [Fintype X] [Fintype Y] [Fintype O] where
  classicalPrefix : ClassicalPrefix X Y
  continuation : List Bool → QuantumProtocol X Y O

namespace HybridProtocol

variable {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]

/-- The output law obtained by running the continuation on the realized transcript. -/
noncomputable def output (P : HybridProtocol X Y O) (x : X) (y : Y) : OutcomeLaw O :=
  (P.continuation (P.classicalPrefix.transcript x y)).output x y

/-- A single worst-case quantum budget, checked on every realized transcript. -/
def WithinQubits (P : HybridProtocol X Y O) (q : ℕ) : Prop :=
  ∀ x y, (P.continuation (P.classicalPrefix.transcript x y)).qubits ≤ q

/-- A single worst-case error bound, checked on every promised input pair. -/
def ComputesOn (P : HybridProtocol X Y O) (promise : X → Y → Prop)
    (answer : X → Y → O) (ε : ℝ) : Prop :=
  ∀ x y, promise x y → (P.output x y).error (answer x y) ≤ ε

/-- With a public transcript fixed, the two parties can run the continuation on their
respective local subtypes without sending the classical prefix. -/
def restrictTranscript (P : HybridProtocol X Y O) (m : List Bool) :
    QuantumProtocol (P.classicalPrefix.rectangle m).1 (P.classicalPrefix.rectangle m).2 O :=
  (P.continuation m).comap Subtype.val Subtype.val

/-- The restricted protocol has exactly the selected continuation's qubit cost. -/
@[simp] theorem qubits_restrict_transcript (P : HybridProtocol X Y O) (m : List Bool) :
    (P.restrictTranscript m).qubits = (P.continuation m).qubits := by
  simp [restrictTranscript]

/-- The restricted protocol agrees with the hybrid on the full output law, including
for inputs outside the promise on which correctness is required. -/
theorem output_restrict_transcript (P : HybridProtocol X Y O) (m : List Bool)
    (x : (P.classicalPrefix.rectangle m).1) (y : (P.classicalPrefix.rectangle m).2) :
    (P.restrictTranscript m).output x y = P.output x.val y.val := by
  have hm := (P.classicalPrefix.transcript_eq_iff m x.val y.val).mpr ⟨x.property, y.property⟩
  simp [restrictTranscript, output, hm]

/-- Worst-case correctness decomposes into correctness on every transcript rectangle,
with the same error parameter on every rectangle. -/
theorem computes_on_iff_forall_transcript (P : HybridProtocol X Y O) (promise : X → Y → Prop)
    (answer : X → Y → O) (ε : ℝ) :
    P.ComputesOn promise answer ε ↔ ∀ m, (P.restrictTranscript m).ComputesOn
      (fun x y => promise x.val y.val) (fun x y => answer x.val y.val) ε := by
  constructor
  · intro h m x y hxy
    rw [P.output_restrict_transcript]
    exact h x.val y.val hxy
  · intro h x y hxy
    let m := P.classicalPrefix.transcript x y
    obtain ⟨hx, hy⟩ := (P.classicalPrefix.transcript_eq_iff m x y).mp rfl
    have hs := h m ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rwa [P.output_restrict_transcript] at hs

/-- A realized transcript of a bounded-error hybrid yields a quantum-only witness on
its rectangle with the original uniform error and qubit bounds. This is the
transcript-restriction step of Wu–Yang–Yao, Proposition 2.7, for the present model. -/
theorem solvable_within_transcript (P : HybridProtocol X Y O) {promise : X → Y → Prop}
    {answer : X → Y → O} {ε : ℝ} {q : ℕ} (hq : P.WithinQubits q)
    (hε : P.ComputesOn promise answer ε) (m : List Bool)
    (hm : ∃ x y, P.classicalPrefix.transcript x y = m) :
    QuantumProtocol.SolvableWithin (fun (x : (P.classicalPrefix.rectangle m).1)
      (y : (P.classicalPrefix.rectangle m).2) => promise x.val y.val)
      (fun x y => answer x.val y.val) ε q := by
  obtain ⟨x, y, rfl⟩ := hm
  refine ⟨P.restrictTranscript _, ?_, (P.computes_on_iff_forall_transcript _ _ _).mp hε _⟩
  simpa using hq x y

end HybridProtocol
end Qatlib.Concepts.HybridComm
