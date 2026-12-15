/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.Ledger
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError

/-!
# Operator-norm certificates for located gate replacement

Each source gate is replaced by a located word with a local Euclidean
operator-norm budget. The emitted artifact concatenates those words in source
order. The error bound compares the two execution operators and sums the
local budgets, with contractivity required at each source and replacement.
-/

@[expose] public section

namespace Qatlib.Concepts.GateArtifacts

open Ledger
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator

variable {W R : Type*}

/-- A replacement word together with its claimed local error budget. -/
structure Replacement (W : Type*) where
  /-- The located gates emitted in execution order. -/
  word : Artifact W
  /-- The bound to be certified against the realized operator. -/
  error : ℝ

/-- The emitted artifact uses the actual words, including their wire sets and costs. -/
def compiledArtifact (replace : LocatedGate W → Replacement W) (p : Artifact W) : Artifact W :=
  p.flatMap fun g => (replace g).word

/-- The sum of local error budgets for every source gate occurrence. -/
noncomputable def compilationError (replace : LocatedGate W → Replacement W)
    (p : Artifact W) : ℝ :=
  (p.map fun g => (replace g).error).sum

/-- The execution operator multiplies in reverse list order so that the first
gate acts first. -/
noncomputable def executionOperator [Fintype R] [DecidableEq R]
    (realize : LocatedGate W → Matrix R R ℂ) (p : Artifact W) : Matrix R R ℂ :=
  (p.reverse.map realize).prod

/-- A suffix acts after a prefix, so its matrix multiplies on the left. -/
theorem execution_operator_append [Fintype R] [DecidableEq R]
    (realize : LocatedGate W → Matrix R R ℂ) (p q : Artifact W) :
    executionOperator realize (p ++ q) =
      executionOperator realize q * executionOperator realize p := by
  simp [executionOperator, List.reverse_append, List.prod_append]

/-- The computed operator acts exactly as interpreting the located word through
the public circuit runner. The oracle argument is arbitrary. -/
theorem run_to_circuit_eq_execution [Fintype R] [DecidableEq R]
    (realize : LocatedGate W → Matrix R R ℂ) (p : Artifact W)
    (oracle : Matrix R R ℂ) (ψ : QState R) :
    Run oracle (toCircuit R realize p) ψ = ApplyGate (executionOperator realize p) ψ := by
  induction p generalizing ψ with
  | nil => simp [toCircuit, executionOperator]
  | cons g p ih =>
      rw [toCircuit_cons, Run, ih]
      simpa [executionOperator, List.reverse_cons, List.prod_append] using
        (applyGate_mul (executionOperator realize p) (realize g) ψ).symm

/-- Each used replacement relates its realized operator to the source operator.
The contractivity clauses support composition without error amplification. -/
structure ApproximationCertificate [Fintype R] [DecidableEq R]
    (ideal actual : LocatedGate W → Matrix R R ℂ)
    (replace : LocatedGate W → Replacement W) (p : Artifact W) : Prop where
  /-- Source operators are contractive at the used gates. -/
  ideal_norm_le : ∀ g ∈ p, ‖ideal g‖ ≤ 1
  /-- Replacement operators are contractive at the used gates. -/
  replacement_norm_le : ∀ g ∈ p, ‖executionOperator actual (replace g).word‖ ≤ 1
  /-- Each replacement meets the error budget declared on its word. -/
  local_error_le : ∀ g ∈ p, ‖ideal g - executionOperator actual (replace g).word‖ ≤ (replace g).error

/-- Compiling and interpreting a source list gives the reversed product of
the interpreted replacement blocks. -/
private theorem execution_compiled_eq_prod [Fintype R] [DecidableEq R]
    (actual : LocatedGate W → Matrix R R ℂ) (replace : LocatedGate W → Replacement W)
    (p : Artifact W) :
    executionOperator actual (compiledArtifact replace p) =
      (p.reverse.map fun g => executionOperator actual (replace g).word).prod := by
  induction p with
  | nil => rfl
  | cons g p ih =>
      change executionOperator actual ((replace g).word ++ compiledArtifact replace p) = _
      rw [execution_operator_append, ih]
      simp [List.reverse_cons, List.prod_append]

/-- A certificate bounds the actual emitted word's error by the sum of its
local replacement budgets. -/
theorem compilation_error_le [Fintype R] [DecidableEq R]
    {ideal actual : LocatedGate W → Matrix R R ℂ}
    {replace : LocatedGate W → Replacement W} {p : Artifact W}
    (h : ApproximationCertificate ideal actual replace p) :
    ‖executionOperator ideal p - executionOperator actual (compiledArtifact replace p)‖ ≤
      compilationError replace p := by
  let block := fun g => executionOperator actual (replace g).word
  rw [execution_compiled_eq_prod, executionOperator]
  apply (l2_norm_list_map_prod_sub_prod_le p.reverse ideal block
    (fun g hg => h.ideal_norm_le g (List.mem_reverse.mp hg))
    (fun g hg => h.replacement_norm_le g (List.mem_reverse.mp hg))).trans
  rw [List.map_reverse, List.sum_reverse, compilationError]
  have compare : ∀ (xs : Artifact W), (∀ g ∈ xs, ‖ideal g - block g‖ ≤ (replace g).error) →
      (xs.map fun g => ‖ideal g - block g‖).sum ≤ (xs.map fun g => (replace g).error).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons g xs ih =>
        intro hx
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hx g List.mem_cons_self)
          (ih fun j hj => hx j (List.mem_cons_of_mem g hj))
  exact compare p h.local_error_le

/-- Error budgets add when source words are concatenated. -/
theorem compilation_error_append (replace : LocatedGate W → Replacement W) (p q : Artifact W) :
    compilationError replace (p ++ q) =
      compilationError replace p + compilationError replace q := by
  simp [compilationError]

/-- The same local certificate data can be combined across two source words. -/
theorem ApproximationCertificate.append [Fintype R] [DecidableEq R]
    {ideal actual : LocatedGate W → Matrix R R ℂ}
    {replace : LocatedGate W → Replacement W} {p q : Artifact W}
    (hp : ApproximationCertificate ideal actual replace p)
    (hq : ApproximationCertificate ideal actual replace q) :
    ApproximationCertificate ideal actual replace (p ++ q) where
  ideal_norm_le g hg :=
    (List.mem_append.mp hg).elim (hp.ideal_norm_le g) (hq.ideal_norm_le g)
  replacement_norm_le g hg :=
    (List.mem_append.mp hg).elim (hp.replacement_norm_le g) (hq.replacement_norm_le g)
  local_error_le g hg :=
    (List.mem_append.mp hg).elim (hp.local_error_le g) (hq.local_error_le g)

end Qatlib.Concepts.GateArtifacts
