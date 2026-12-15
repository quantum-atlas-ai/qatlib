/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

/-!
# QAOA cost and mixer circuits

Equations (3)–(4) of arXiv:2503.12789v2 give the MaxCut circuit and its edge
cost. Equation (28) uses a weighted ZZ and Z driver for independent set.
Both drivers admit words of diagonal gates followed by single-wire X
rotations. The cost and mixer angles are supplied as part of the circuit.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Papers.MaxCutGirth25.LayerCircuit

/-- A local diagonal term is a weighted MaxCut edge, a ZZ edge, or a Z vertex. -/
inductive PhaseTerm (n : ℕ) where
  | cut : (Fin n × Fin n) → ℝ → PhaseTerm n
  | zz : (Fin n × Fin n) → ℝ → PhaseTerm n
  | z : Fin n → ℝ → PhaseTerm n

/-- The eigenvalue of a Pauli Z observable on a basis bit. -/
def zSign (x : Bool) : ℝ := if x then -1 else 1

/-- The local cost eigenvalue on a basis assignment. -/
noncomputable def eigenvalue {n : ℕ} (x : Reg n) : PhaseTerm n → ℝ
  | .cut (a, b) γ => γ * ((1 - zSign (x a) * zSign (x b)) / 2)
  | .zz (a, b) γ => γ * zSign (x a) * zSign (x b)
  | .z a γ => γ * zSign (x a)

/-- The diagonal matrix implementing one local cost phase. -/
noncomputable def localPhase {n : ℕ} (term : PhaseTerm n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal (fun x => Complex.exp ((-(eigenvalue x term : ℂ)) * Complex.I))

/-- Compile local cost terms in their scheduled order. -/
noncomputable def driverWord {n : ℕ} (terms : List (PhaseTerm n)) : Circuit (Reg n) :=
  terms.map (fun term => Step.gate (localPhase term))

/-- The compiled driver multiplies each basis amplitude by the exponential of the summed cost. -/
theorem run_driverWord {n : ℕ} (terms : List (PhaseTerm n)) (ψ : QState (Reg n)) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (driverWord terms) ψ x =
      Complex.exp ((-((terms.map (eigenvalue x)).sum : ℂ)) * Complex.I) * ψ x := by
  induction terms generalizing ψ with
  | nil => simp [driverWord]
  | cons term terms ih =>
    simp only [driverWord, List.map_cons, run_gate]
    change Run (1 : Matrix (Reg n) (Reg n) ℂ) (driverWord terms)
        (ApplyGate (localPhase term) ψ) x = _
    rw [ih, localPhase, applyGate_diagonal]
    simp only [List.sum_cons, Complex.ofReal_add, neg_add, add_mul,
      Complex.exp_add]
    ac_rfl

/-- Equation (4) contributes the angle precisely when an edge crosses the cut. -/
theorem maxCut_eigenvalue {n : ℕ} (x : Reg n) (e : Fin n × Fin n) (γ : ℝ) :
    eigenvalue x (.cut e γ) = if x e.1 = x e.2 then 0 else γ := by
  rcases e with ⟨a, b⟩
  cases ha : x a <;> cases hb : x b <;> simp [eigenvalue, zSign, ha, hb]

/-- Execute the Eq. (4) gates color by color according to the supplied edge schedule. -/
noncomputable def coloredDriver {n : ℕ} (colors : List (List (Fin n × Fin n))) (γ : ℝ) :
    Circuit (Reg n) :=
  driverWord (colors.flatten.map fun e => .cut e γ)

/-- A coloring changes the scheduling but the implemented basis phase is the sum of the
scheduled edge costs. -/
theorem run_coloredDriver {n : ℕ} (colors : List (List (Fin n × Fin n))) (γ : ℝ)
    (ψ : QState (Reg n)) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (coloredDriver colors γ) ψ x =
      Complex.exp
        ((-((colors.flatten.map fun e => if x e.1 = x e.2 then (0 : ℝ) else γ).sum : ℂ)) *
          Complex.I) * ψ x := by
  have hTerm :
      (eigenvalue x ∘ fun e : Fin n × Fin n => PhaseTerm.cut e γ) =
        (fun e => if x e.1 = x e.2 then 0 else γ) := by
    funext e
    exact maxCut_eigenvalue x e γ
  simp only [coloredDriver, run_driverWord, List.map_map, hTerm]

/-- The mixer of Eq. (3) is the chronological word of rotations about X on all wires. -/
noncomputable def mixerGates (n : ℕ) (β : ℝ) : List (ReflectionGate n) :=
  List.ofFn (fun w : Fin n => .inl (w, HamiltonianEvolution PauliX β))

/-- One QAOA layer first drives the objective and then mixes the assignment register. -/
noncomputable def layerWord {n : ℕ} (terms : List (PhaseTerm n)) (β : ℝ) :
    Circuit (Reg n) :=
  driverWord terms ++ reflectionCompile (mixerGates n β)

/-- Apply the QAOA layers in chronological order, from the uniform basis superposition. -/
noncomputable def qaoaState {n : ℕ} (layers : List (List (PhaseTerm n) × ℝ)) :
    QState (Reg n) :=
  Run (1 : Matrix (Reg n) (Reg n) ℂ)
    (layers.flatMap fun layer => layerWord layer.1 layer.2) (Uniform (Reg n))

/-- One layer implements the mixer program applied to the cost-phased amplitudes. -/
theorem run_layerWord {n : ℕ} (terms : List (PhaseTerm n)) (β : ℝ) (ψ : QState (Reg n)) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (layerWord terms β) ψ =
      ApplyGate (reflectionProgramMatrix (mixerGates n β))
        (fun x => Complex.exp ((-((terms.map (eigenvalue x)).sum : ℂ)) * Complex.I) * ψ x) := by
  rw [layerWord, run_append, run_reflectionCompile]
  congr 1
  funext x
  exact run_driverWord terms ψ x

/-- The Eq. (28) driver on a graph comprises all edge ZZ and vertex Z terms. -/
def weightedDriver {n : ℕ} (edges : List (Fin n × Fin n)) (γ γ' : ℝ) :
    List (PhaseTerm n) :=
  (edges.map fun e => .zz e γ) ++ List.ofFn (fun w : Fin n => .z w γ')

/-- The Born weight of a measured bit assignment in the QAOA state. -/
noncomputable def outputWeight {n : ℕ} (layers : List (List (PhaseTerm n) × ℝ)) (x : Reg n) : ℝ :=
  BornProb (qaoaState layers) x

end Qatlib.Papers.MaxCutGirth25.LayerCircuit
