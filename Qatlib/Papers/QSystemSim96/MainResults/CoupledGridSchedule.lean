/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSystemSim96.MainResults.ValuePhaseWords
public import Qatlib.Papers.QSystemSim96.MainResults.QftKernelBridge

@[expose] public section

/-!
# Coupled finite-grid simulation and readout

Equations (5), (8) and (10) of [Zalka1998] compose local short steps with diagonal
phases computed from a joint grid configuration. Each supplied reversible value
word computes the joint configuration's phase, which is applied bit by bit
before uncomputation. The compiled schedule implements the discrete short-step
product on an encoded arbitrary state and preserves the logical Born readout.
The theorem includes the loader word's gates and all scheduled operations.

[Fixed source, pp. 2–3](https://arxiv.org/pdf/quant-ph/9603026v2#page=2).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.QSystemSim96.MainResults

namespace Qatlib.Papers.QSystemSim96.MainResults

variable {X : Type} [Fintype X] {n r : ℕ}

/-- Encode a logical wavefunction into the computational basis with workspace included. -/
def encodeGrid (basis : X ↪ Reg n) : QState X →ₗ[ℂ] QState (Reg n) where
  toFun a := ∑ x, a x • Ket (basis x)
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Encoded coefficients at the logical labels retain their original values. -/
theorem encode_grid_apply (basis : X ↪ Reg n) (a : QState X) (x : X) :
    encodeGrid basis a (basis x) = a x := by
  classical
  change (∑ y, a y • Ket (basis y)) (basis x) = a x
  simp [Finset.sum_apply, ket_apply, basis.injective.eq_iff]

/-- One slice contains the per-coordinate evolution and a reversible value computation
for the joint coupling. The values may depend on every coordinate. -/
structure CoupledGridSlice (basis : X ↪ Reg n) (r : ℕ) where
  axisWord : List (ReflectionGate n)
  axisMatrix : Matrix X X ℂ
  axisLegal : reflectionLegal axisWord
  axisAction : ∀ a, Run 1 (reflectionCompile axisWord) (encodeGrid basis a) =
    encodeGrid basis (ApplyGate axisMatrix a)
  computeWord : List (ReflectionGate n)
  computeLegal : reflectionLegal computeWord
  result : X → Reg n
  value : X → Reg r
  wires : Fin r ↪ Fin n
  scale : ℝ
  computeAction : ∀ x, Run 1 (reflectionCompile computeWord) (Ket (basis x)) = Ket (result x)
  resultValue : ∀ x j, result x (wires j) = value x j

variable {basis : X ↪ Reg n}

/-- The physical time slice applies the axis word and then computes, phases and uncomputes. -/
def coupledSliceWord (slice : CoupledGridSlice basis r) : List (ReflectionGate n) :=
  slice.axisWord ++ (slice.computeWord ++ bitPhaseWord (valuePhaseAngles slice.wires slice.scale) ++
    reflectionAdjoint slice.computeWord)

/-- The corresponding exact discrete short step multiplies the axis-evolved amplitudes by
the coupling phases. -/
def coupledSliceState (slice : CoupledGridSlice basis r) (a : QState X) : QState X :=
  fun x => ApplyGate slice.axisMatrix a x *
    Complex.exp (Complex.I * ((slice.scale * (bitVecEquiv r (slice.value x)).val : ℝ) : ℂ))

/-- The joint value computation uncomputes all work wires for an arbitrary grid input. -/
theorem run_coupled_slice (slice : CoupledGridSlice basis r) (a : QState X) :
    Run 1 (reflectionCompile (coupledSliceWord slice)) (encodeGrid basis a) =
      encodeGrid basis (coupledSliceState slice a) := by
  rw [coupledSliceWord, reflectionCompile_append, run_append, slice.axisAction]
  exact computed_value_phase_superposition slice.computeWord slice.computeLegal
    slice.wires slice.scale basis slice.result slice.value (ApplyGate slice.axisMatrix a)
    slice.computeAction slice.resultValue

/-- The physical and logical schedules use the same chronological order. -/
def coupledScheduleWord (slices : List (CoupledGridSlice basis r)) : List (ReflectionGate n) :=
  (slices.map coupledSliceWord).flatten

/-- The target discrete evolution, with each exact short step applied in order. -/
def coupledScheduleState (slices : List (CoupledGridSlice basis r)) (a : QState X) : QState X :=
  slices.foldl (fun state slice => coupledSliceState slice state) a

/-- Running the compiled schedule agrees with the full short-step product. -/
theorem run_coupled_schedule (slices : List (CoupledGridSlice basis r)) (a : QState X) :
    Run 1 (reflectionCompile (coupledScheduleWord slices)) (encodeGrid basis a) =
      encodeGrid basis (coupledScheduleState slices a) := by
  induction slices generalizing a with
  | nil => rfl
  | cons slice rest ih =>
    rw [coupledScheduleWord, List.map_cons, List.flatten_cons, reflectionCompile_append,
      run_append, run_coupled_slice]
    exact ih (coupledSliceState slice a)

/-- The schedule counts each local word, the two value-computation directions and the
individual value-bit phase gates. -/
theorem coupled_schedule_resources (slices : List (CoupledGridSlice basis r)) :
    GateCount (reflectionCompile (coupledScheduleWord slices)) =
      (slices.map fun slice => slice.axisWord.length + 2 * slice.computeWord.length + r).sum := by
  induction slices with
  | nil => rfl
  | cons slice rest ih =>
    rw [coupledScheduleWord, List.map_cons, List.flatten_cons, reflectionCompile_append,
      gateCount_append, show (rest.map coupledSliceWord).flatten = coupledScheduleWord rest from rfl,
      ih, List.map_cons, List.sum_cons]
    rw [coupledSliceWord, reflectionCompile_append, gateCount_append, gateCount_reflectionCompile,
      (computed_value_phase_cost slice.computeWord slice.wires slice.scale).1]
    omega

/-- The compiled schedule consists of legal local words. -/
theorem coupled_schedule_legal (slices : List (CoupledGridSlice basis r)) :
    reflectionLegal (coupledScheduleWord slices) := by
  induction slices with
  | nil => simp [coupledScheduleWord, reflectionLegal]
  | cons slice rest ih =>
    rw [coupledScheduleWord, List.map_cons, List.flatten_cons, reflectionLegal_append]
    refine ⟨?_, ih⟩
    rw [coupledSliceWord, reflectionLegal_append]
    exact ⟨slice.axisLegal, computed_value_phase_legal slice.computeWord slice.computeLegal
      slice.wires slice.scale⟩

/-- Measuring an encoded logical event gives the same Born probability. -/
theorem measure_encoded_grid (basis : X ↪ Reg n) (a : QState X) (event : Finset X) :
    MeasureProb (encodeGrid basis a) (event.map basis) = MeasureProb a event := by
  simp [MeasureProb, Finset.sum_map, BornProb, encode_grid_apply]

/-- The loader and every coupled time slice form one physical word. Every logical readout
event has the probability of the discrete evolution, with an exact gate count and no
oracle queries. Loading and the per-axis actions are certified inputs. -/
theorem coupled_grid_simulation (basis : X ↪ Reg n) (initial : Reg n) (a : QState X)
    (loader : List (ReflectionGate n))
    (hlegal : reflectionLegal loader)
    (hload : Run 1 (reflectionCompile loader) (Ket initial) = encodeGrid basis a)
    (slices : List (CoupledGridSlice basis r)) (event : Finset X) :
    let circuit := reflectionCompile (loader ++ coupledScheduleWord slices)
    MeasureProb (Run 1 circuit (Ket initial)) (event.map basis) =
      MeasureProb (coupledScheduleState slices a) event ∧
    GateCount circuit = loader.length +
      (slices.map fun slice => slice.axisWord.length + 2 * slice.computeWord.length + r).sum ∧
    QueryCount circuit = 0 ∧ reflectionLegal (loader ++ coupledScheduleWord slices) := by
  dsimp only
  refine ⟨?_, ?_, queryCount_reflectionCompile _,
    (reflectionLegal_append _ _).2 ⟨hlegal, coupled_schedule_legal slices⟩⟩
  · rw [reflectionCompile_append, run_append, hload, run_coupled_schedule, measure_encoded_grid]
  · rw [reflectionCompile_append, gateCount_append, gateCount_reflectionCompile,
      coupled_schedule_resources]

end Qatlib.Papers.QSystemSim96.MainResults
