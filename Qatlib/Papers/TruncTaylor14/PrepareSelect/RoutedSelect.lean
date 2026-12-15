/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.PrepareSelectCount
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.TaylorDiscardSegment

@[expose] public section

/-!
# Taylor SELECT through one fixed controlled term oracle

The SELECT operation of [BerryEtAl2015Taylor], Eq. (24), uses the same controlled
term oracle for every position. Swapping the unary control and label registers
into a fixed port, then swapping them back, implements the position-dependent
blocks even for general noncommuting unitaries. The adjoint word evaluates
products in list order, so the stated order implements the paper's product.
The costs count controlled oracle calls and routing macros. Elementary synthesis
and rotation precision are outside this model.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.TruncTaylor14.PrepareSelectCount
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QspSimulation.Achievability
open scoped Matrix

namespace Qatlib.Papers.TruncTaylor14.PrepareSelect

section Select

variable {K L : ℕ} {Sys : Type*}

/-- Swap two label positions and their corresponding unary control wires. -/
def swapPositions (port i : Fin K) (x : TTWs K L Sys) : TTWs K L Sys :=
  (x.1, x.2.1 ∘ Equiv.swap port i, x.2.2 ∘ Equiv.swap port i)

/-- Both moves of a route use the same position-swap permutation. -/
theorem swap_positions_involutive (port i : Fin K) :
    Function.Involutive (swapPositions (L := L) (Sys := Sys) port i) := by
  intro x
  rcases x with ⟨s, b, a⟩
  simp [swapPositions, Function.comp_def]

variable [Fintype Sys] [DecidableEq Sys]

/-- The position swap as a fixed matrix macro independent of the term oracle. -/
def routeMatrix (port i : Fin K) : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ :=
  permMatrix (swapPositions port i)

/-- The phase-dressed terms of the Taylor SELECT product. -/
def taylorTerms (U : Fin L → Matrix Sys Sys ℂ) : Fin L → Matrix Sys Sys ℂ :=
  fun j => (-Complex.I) • U j

/-- Conjugation by the routing permutation sends the port SELECT to the specified
position, including on inputs outside the unary subspace. -/
theorem route_select_step (V : Fin L → Matrix Sys Sys ℂ) (port i : Fin K) :
    routeMatrix (L := L) (Sys := Sys) port i * selStep K L Sys V port *
      routeMatrix (L := L) (Sys := Sys) port i = selStep K L Sys V i := by
  let σ := swapPositions (L := L) (Sys := Sys) port i
  have hσ := swap_positions_involutive (L := L) (Sys := Sys) port i
  have hrow (x y : TTWs K L Sys) : x = σ y ↔ y = σ x := by
    constructor
    · rintro rfl
      exact (hσ y).symm
    · rintro rfl
      exact (hσ x).symm
  have hleft (M : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ) (x y : TTWs K L Sys) :
      (routeMatrix (L := L) (Sys := Sys) port i * M) x y = M (σ x) y := by
    change (permMatrix σ * M) x y = _
    simp [permMatrix, Matrix.mul_apply, hrow x]
  have hright (M : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ) (x y : TTWs K L Sys) :
      (M * routeMatrix (L := L) (Sys := Sys) port i) x y = M x (σ y) := by
    change (M * permMatrix σ) x y = _
    simp [permMatrix, Matrix.mul_apply]
  ext x y
  rw [hright, hleft]
  have hlabel : (σ x).2 = (σ y).2 ↔ x.2 = y.2 := by
    constructor
    · intro h
      have hh := congrArg (fun p : (Fin K → Bool) × TTIdx K L =>
        (p.1 ∘ Equiv.swap port i, p.2 ∘ Equiv.swap port i)) h
      simpa [σ, swapPositions, Function.comp_def] using hh
    · intro h
      simp [σ, swapPositions, h]
  simp only [selStep, Matrix.blockDiagonal_apply, hlabel]
  simp [σ, swapPositions, Function.comp_def]

/-- Expand a product over positions into swaps and calls to the one fixed oracle.
Every block contains a forward query between two routing macros. -/
def routedSelect (port : Fin K) : List (Fin K) → List (AdjointStep (TTWs K L Sys))
  | [] => []
  | i :: is => [.gate (routeMatrix port i), .forward, .gate (routeMatrix port i)] ++
      routedSelect port is

/-- The ordered SELECT implemented by the routed word has one query and two
routing macros per listed position. The product multiplies in the listed order. -/
theorem routed_select_semantics (V : Fin L → Matrix Sys Sys ℂ) (port : Fin K)
    (positions : List (Fin K)) :
    evaluate (selStep K L Sys V port) (routedSelect port positions) =
      positions.foldr (fun i P => selStep K L Sys V i * P) 1 ∧
    adjointQueryCount (routedSelect (L := L) (Sys := Sys) port positions) = positions.length ∧
    adjointGateCount (routedSelect (L := L) (Sys := Sys) port positions) = 2 * positions.length := by
  induction positions with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨he, hq, hg⟩ := ih
    simp only [routedSelect, evaluate_append, adjointQueryCount_append, adjointGateCount_append,
      he, hq, hg, List.foldr_cons, List.length_cons]
    change (routeMatrix port i * (selStep K L Sys V port * (routeMatrix port i * 1))) *
        is.foldr (fun j P => selStep K L Sys V j * P) 1 = _ ∧
      1 + is.length = is.length + 1 ∧ 2 + 2 * is.length = 2 * (is.length + 1)
    rw [Matrix.mul_one, ← Matrix.mul_assoc, route_select_step]
    exact ⟨rfl, by omega, by omega⟩

/-- Routing gates are unitary independently of the term matrices. -/
theorem routed_select_well_formed (port : Fin K) (positions : List (Fin K)) :
    WellFormedAdjointCircuit (routedSelect (L := L) (Sys := Sys) port positions) := by
  induction positions with
  | nil => exact WellFormedAdjointCircuit.nil
  | cons i is ih =>
    have hs : routeMatrix (L := L) (Sys := Sys) port i ∈
        Matrix.unitaryGroup (TTWs K L Sys) ℂ :=
      permMatrix_unitary (swap_positions_involutive port i)
    have hword : WellFormedAdjointCircuit
        [.gate (routeMatrix (L := L) (Sys := Sys) port i), .forward,
          .gate (routeMatrix (L := L) (Sys := Sys) port i)] := by
      simp [WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.forward_cons_iff,
        WellFormedAdjointCircuit.nil, hs]
    exact hword.append ih

/-- On each control-and-label block the routed SELECT applies the ordered
product of its active terms. Inactive positions contribute the identity. -/
theorem routed_select_blocks (V : Fin L → Matrix Sys Sys ℂ) (port : Fin K)
    (positions : List (Fin K)) :
    evaluate (selStep K L Sys V port) (routedSelect port positions) =
      Matrix.blockDiagonal fun om : ((Fin K → Bool) × TTIdx K L) =>
        positions.foldr (fun i P => (if om.1 i then V (om.2 i) else 1) * P) 1 := by
  rw [(routed_select_semantics V port positions).1]
  induction positions with
  | nil => exact Matrix.blockDiagonal_one.symm
  | cons i is ih =>
    rw [List.foldr_cons, ih]
    simp only [List.foldr_cons, selStep, Matrix.blockDiagonal_mul]

/-- Taking the positions in reverse matrix order gives the public SELECT macro,
whose list is in execution order. -/
theorem routed_select_eq_public_select (V : Fin L → Matrix Sys Sys ℂ) (port : Fin K) :
    evaluate (selStep K L Sys V port) (routedSelect port (List.finRange K).reverse) =
      taylorSelect K L Sys V := by
  rw [routed_select_blocks]
  unfold taylorSelect
  congr 1
  funext om
  rw [List.foldr_reverse]
  let A (i : Fin K) := if om.1 i then V (om.2 i) else 1
  have h (is : List (Fin K)) (M : Matrix Sys Sys ℂ) :
      is.foldl (fun P i => A i * P) M =
        is.foldr (fun i P => P * A i) 1 * M := by
    induction is generalizing M with
    | nil => simp
    | cons i is ih => simp [ih, Matrix.mul_assoc]
  simpa only [Matrix.mul_one] using h (List.finRange K) 1

end Select

section Amplification

variable {K L : ℕ} {Sys : Type} [Fintype Sys] [DecidableEq Sys]

/-- One PREPARE–SELECT–unprepare body, in matrix product order.
PREPARE and its adjoint are each counted as one macro. -/
noncomputable def routedTaylorBody (port : Fin K) (B : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ) :
    List (AdjointStep (TTWs K L Sys)) :=
  [.gate Bᴴ] ++ routedSelect port (List.finRange K) ++ [.gate B]

/-- Substitute the routed body into the source OAA word. The middle invocation uses
the true adjoint, including a backward call to the fixed controlled oracle at each position. -/
noncomputable def routedTaylorOAA (port : Fin K)
    (B P : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ) : List (AdjointStep (TTWs K L Sys)) :=
  substituteAdjointCircuit (routedTaylorBody port B) (sourceDiscardOAAWord P)

/-- The expanded word evaluates to source OAA on the expected PREPARE–SELECT
operator. It uses exactly three controlled term queries per position and counts
the fixed routing, reflection, and PREPARE macros separately. -/
theorem routed_taylor_oaa_semantics (U : Fin L → Matrix Sys Sys ℂ) (port : Fin K)
    (B P : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ) :
    evaluate (selStep K L Sys (taylorTerms U) port) (routedTaylorOAA port B P) =
      ObliviousAmplitudeAmplification P
        (Bᴴ * ((List.finRange K).foldr (fun i M => selStep K L Sys (taylorTerms U) i * M) 1) * B) ∧
    adjointQueryCount (routedTaylorOAA port B P) = 3 * K ∧
    adjointGateCount (routedTaylorOAA port B P) = 3 + 3 * (2 * K + 2) := by
  let V := taylorTerms U
  have hsel := routed_select_semantics V port (List.finRange K)
  have hb : evaluate (selStep K L Sys V port) (routedTaylorBody port B) =
      Bᴴ * ((List.finRange K).foldr (fun i M => selStep K L Sys V i * M) 1) * B := by
    simp [routedTaylorBody, evaluate_append, evaluate, instructionMatrix, hsel.1,
      Matrix.mul_assoc]
  have hq : adjointQueryCount (routedTaylorBody port B) = K := by
    simp [routedTaylorBody, adjointQueryCount, hsel.2.1]
  have hg : adjointGateCount (routedTaylorBody port B) = 2 * K + 2 := by
    simp [routedTaylorBody, adjointGateCount, hsel.2.2]
  have hexpand := substitute_adjoint_evaluate_cost (selStep K L Sys V port)
    (routedTaylorBody port B) (sourceDiscardOAAWord P)
  have hoaa := source_discard_oaa_semantics (evaluate (selStep K L Sys V port)
    (routedTaylorBody port B)) P
  exact ⟨hexpand.1.trans (hoaa.1.trans (congrArg (ObliviousAmplitudeAmplification P) hb)),
    hexpand.2.1.trans (by rw [hoaa.2.1, hq]), hexpand.2.2.1.trans (by rw [hoaa.2.1, hoaa.2.2, hg])⟩

/-- The expanded OAA circuit is unitary for a unitary PREPARE, a projection
used in the reflections, and unitary system terms. -/
theorem routed_taylor_oaa_unitary (U : Fin L → Matrix Sys Sys ℂ) (port : Fin K)
    (B P : Matrix (TTWs K L Sys) (TTWs K L Sys) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup Sys ℂ)
    (hB : B ∈ Matrix.unitaryGroup (TTWs K L Sys) ℂ) (hP : IsStarProjection P) :
    evaluate (selStep K L Sys (taylorTerms U) port) (routedTaylorOAA port B P) ∈
      Matrix.unitaryGroup (TTWs K L Sys) ℂ := by
  have hp : -Complex.I ∈ unitary ℂ := by constructor <;> simp
  have hV (j : Fin L) : taylorTerms U j ∈ Matrix.unitaryGroup Sys ℂ :=
    Unitary.smul_mem_of_mem hp (hU j)
  have hB' : Bᴴ ∈ Matrix.unitaryGroup (TTWs K L Sys) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hB
  have hbody : WellFormedAdjointCircuit (routedTaylorBody port B) := by
    simpa [routedTaylorBody, WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.nil, hB, hB'] using
      (routed_select_well_formed (Sys := Sys) (L := L) port (List.finRange K)).append
        (show WellFormedAdjointCircuit [.gate B] from by simp [hB])
  exact ((substitute_adjoint_evaluate_cost (selStep K L Sys (taylorTerms U) port)
    (routedTaylorBody port B) (sourceDiscardOAAWord P)).2.2.2 hbody
      (source_discard_oaa_wellFormed P hP)).evaluate_unitary
        (selStepUni K L Sys (taylorTerms U) hV port)

end Amplification

end Qatlib.Papers.TruncTaylor14.PrepareSelect
