/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSystemSim96.MainResults.FiniteGridComponents
public import Qatlib.Papers.QSystemSim96.MainResults.SimulationCost
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# A coupled two-register grid circuit

The two-degree-of-freedom kernel of [Zalka1998], Section 2.2, has a product
kinetic part and a joint input phase. The registers may be entangled.
The finite-grid result uses the resonance relation for each register.
The endpoint phase circuits are inputs to the construction.
-/

noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQft
open Qatlib.Papers.QSystemSim96.MainResults

namespace Qatlib.Papers.QSystemSim96.MainResults

/-- Grid basis for a pair of registers with possibly different widths. -/
abbrev CoupledGrid (n k : ℕ) := ZMod (2 ^ n) × ZMod (2 ^ k)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Product of explicit gates in execution order with an identity oracle. -/
private def gateProduct : Circuit I → Matrix I I ℂ
  | [] => 1
  | .gate U :: C => gateProduct C * U
  | .query :: C => gateProduct C

/-- The identity-oracle circuit applies its gate product to any state. -/
private theorem gateProduct_run (C : Circuit I) (ψ : QState I) :
    Run 1 C ψ = ApplyGate (gateProduct C) ψ := by
  induction C generalizing ψ with
  | nil => simp [gateProduct]
  | cons g C ih =>
    cases g with
    | gate U => rw [run_gate, ih, gateProduct, applyGate_mul]
    | query => rw [run_query, applyGate_one, ih, gateProduct]

/-- A matrix is determined by its action on basis vectors. -/
private theorem gateProduct_eq_of_run (C : Circuit I) (U : Matrix I I ℂ)
    (h : ∀ ψ, Run 1 C ψ = ApplyGate U ψ) : gateProduct C = U := by
  ext i j
  have he := congrFun ((gateProduct_run C (Pi.single j 1)).symm.trans (h (Pi.single j 1))) i
  simpa only [ApplyGate, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using he

/-- Lift gates by a multiplicative identity-preserving map while retaining query instructions. -/
def mapGates (f : Matrix I I ℂ → Matrix J J ℂ) : Circuit I → Circuit J
  | [] => []
  | .gate U :: C => .gate (f U) :: mapGates f C
  | .query :: C => .query :: mapGates f C

/-- Lifting a gate product agrees with the product of lifted gates. -/
private theorem gateProduct_mapGates (f : Matrix I I ℂ → Matrix J J ℂ)
    (h1 : f 1 = 1) (hmul : ∀ U V, f (U * V) = f U * f V) (C : Circuit I) :
    gateProduct (mapGates f C) = f (gateProduct C) := by
  induction C with
  | nil => exact h1.symm
  | cons g C ih => cases g <;> simp [mapGates, gateProduct, ih, hmul]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Gate lifting retains all charges by instruction type. -/
private theorem mapGates_cost (f : Matrix I I ℂ → Matrix J J ℂ) (C : Circuit I) :
    GateCount (mapGates f C) = GateCount C ∧ QueryCount (mapGates f C) = QueryCount C := by
  induction C with
  | nil => exact ⟨rfl, rfl⟩
  | cons g C ih => cases g <;> simp [mapGates, ih.1, ih.2]

/-- The actual local Fourier circuit expressed in the cyclic lattice basis. -/
def latticeQft (n : ℕ) : Circuit (ZMod (2 ^ n)) :=
  relabelCircuit (latticeRegEquiv n) (localProgramCircuit (localQFT n))

/-- The relabeled circuit has the normalized cyclic Fourier matrix. -/
private theorem latticeQft_product (n : ℕ) : gateProduct (latticeQft n) = zmodFourier (2 ^ n) := by
  apply gateProduct_eq_of_run
  intro ψ
  let e := latticeRegEquiv n
  let φ := relabelState e.symm ψ
  have hψ : relabelState e φ = ψ := by
    funext a
    simp [relabelState, φ, e]
  have hone : relabelGate e 1 = 1 := by
    ext a b
    simp [relabelGate, Matrix.one_apply]
  have h := (run_relabelCircuit_readout e 1 (localProgramCircuit (localQFT n)) φ ∅).1
  rw [hone, (localDyadicProgram_run_adjoint_cost n (localQFT n) φ).1,
    ← applyGate_relabelGate, localQFT_lattice_matrix, hψ] at h
  exact h

/-- Local Fourier circuits lifted to the first and second registers, in execution order. -/
def coupledQft (n k : ℕ) : Circuit (CoupledGrid n k) :=
  mapGates (fun U => TensorGate U 1) (latticeQft n) ++
    mapGates (fun U => TensorGate 1 U) (latticeQft k)

/-- The two local Fourier circuits implement the tensor Fourier matrix with their exact
combined gate count and zero queries. -/
theorem coupled_qft_run_and_cost (n k : ℕ) (ψ : QState (CoupledGrid n k)) :
    Run 1 (coupledQft n k) ψ =
      ApplyGate (TensorGate (zmodFourier (2 ^ n)) (zmodFourier (2 ^ k))) ψ ∧
    GateCount (coupledQft n k) = qftGateCost n + qftGateCost k ∧
    QueryCount (coupledQft n k) = 0 := by
  have hf := gateProduct_mapGates (fun U => TensorGate U (1 : Matrix (ZMod (2 ^ k)) _ ℂ))
    tensorGate_one (fun U V => by rw [tensorGate_mul, Matrix.one_mul]) (latticeQft n)
  have hs := gateProduct_mapGates (fun U => TensorGate (1 : Matrix (ZMod (2 ^ n)) _ ℂ) U)
    tensorGate_one (fun U V => by rw [tensorGate_mul, Matrix.one_mul]) (latticeQft k)
  have costs (l : ℕ) :
      GateCount (latticeQft l) = qftGateCost l ∧ QueryCount (latticeQft l) = 0 := by
    have h := relabelCircuit_legality_resources (latticeRegEquiv l) (localProgramCircuit (localQFT l))
    exact ⟨h.2.2.1.trans (aqLocalQFT_actual_matrix_and_cost l).2.1,
      h.2.1.trans (aqLocalQFT_actual_matrix_and_cost l).2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [coupledQft, run_append, gateProduct_run, gateProduct_run, hf, hs,
      latticeQft_product, latticeQft_product, ← applyGate_mul, tensorGate_mul,
      Matrix.one_mul, Matrix.mul_one]
  · simp only [coupledQft, gateCount_append, (mapGates_cost _ _).1, (costs n).1, (costs k).1]
  · simp only [coupledQft, queryCount_append, (mapGates_cost _ _).2, (costs n).2, (costs k).2,
      Nat.add_zero]

/-- The coupled source kernel is the product of the two free short-time kernels with a joint
potential phase at the input position. -/
def coupledStepMatrix (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ) (V : CoupledGrid n k → ℝ) :
    Matrix (CoupledGrid n k) (CoupledGrid n k) ℂ :=
  TensorGate (stepMatrix (2 ^ n) m₁ dx₁ dt 0) (stepMatrix (2 ^ k) m₂ dx₂ dt 0) *
    multiRegisterPhase (fun x => V x * dt)

/-- Run the supplied pre-phase circuit, both local Fourier circuits, and the post-phase circuit. -/
def coupledStep (n k : ℕ) (pre post : Circuit (CoupledGrid n k)) : Circuit (CoupledGrid n k) :=
  pre ++ coupledQft n k ++ post

/-- On the resonant grids, the circuit word implements the coupled source kernel and accounts
for every Fourier and endpoint gate and query. The pre-phase includes the joint potential. -/
theorem coupled_step_run_and_cost (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ)
    (V : CoupledGrid n k → ℝ) (pre post : Circuit (CoupledGrid n k))
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ))
    (hpre : ∀ ψ, Run 1 pre ψ = ApplyGate
      (TensorGate (diagonalLeft (2 ^ n) m₁ dx₁ dt 0) (diagonalLeft (2 ^ k) m₂ dx₂ dt 0) *
        multiRegisterPhase (fun x => V x * dt)) ψ)
    (hpost : ∀ ψ, Run 1 post ψ = ApplyGate
      (TensorGate (diagonalRight (2 ^ n) m₁ dx₁ dt) (diagonalRight (2 ^ k) m₂ dx₂ dt)) ψ)
    (ψ : QState (CoupledGrid n k)) :
    Run 1 (coupledStep n k pre post) ψ =
      ApplyGate (coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt V) ψ ∧
    GateCount (coupledStep n k pre post) = GateCount pre + (qftGateCost n + qftGateCost k) +
      GateCount post ∧
    QueryCount (coupledStep n k pre post) = QueryCount pre + QueryCount post := by
  obtain ⟨hrun, hg, hq⟩ := coupled_qft_run_and_cost n k (Run 1 pre ψ)
  refine ⟨?_, ?_, ?_⟩
  · rw [coupledStep, run_append, run_append, hrun, hpost, hpre]
    simp only [← applyGate_mul]
    rw [coupledStepMatrix, source_basis_map_qft_sandwich _ _ _ _ _ h₁,
      source_basis_map_qft_sandwich _ _ _ _ _ h₂]
    simp only [Matrix.mul_assoc, ← tensorGate_mul]
  · simp [coupledStep, gateCount_append, hg, Nat.add_assoc]
  · simp [coupledStep, queryCount_append, hq]

/-- A time slice carries its joint potential and the two endpoint phase circuits. -/
structure CoupledSlice (n k : ℕ) where
  potential : CoupledGrid n k → ℝ
  pre : Circuit (CoupledGrid n k)
  post : Circuit (CoupledGrid n k)

/-- Concatenate the actual circuits for a sequence of time slices. -/
def coupledEvolution (n k : ℕ) (slices : List (CoupledSlice n k)) : Circuit (CoupledGrid n k) :=
  slices.flatMap fun s => coupledStep n k s.pre s.post

/-- Ordered application of the source kernels on the same coupled grid. -/
def coupledTarget (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ) (slices : List (CoupledSlice n k))
    (ψ : QState (CoupledGrid n k)) : QState (CoupledGrid n k) :=
  slices.foldl (fun state s => ApplyGate (coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt s.potential) state) ψ

/-- All slices compose in source order. The resource count is the sum of their actual phase
words and one local Fourier circuit per register per slice. -/
theorem coupled_evolution_run_and_cost (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ)
    (slices : List (CoupledSlice n k)) (ψ : QState (CoupledGrid n k))
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ))
    (hpre : ∀ s ∈ slices, ∀ v, Run 1 s.pre v = ApplyGate
      (TensorGate (diagonalLeft (2 ^ n) m₁ dx₁ dt 0) (diagonalLeft (2 ^ k) m₂ dx₂ dt 0) *
        multiRegisterPhase (fun x => s.potential x * dt)) v)
    (hpost : ∀ s ∈ slices, ∀ v, Run 1 s.post v = ApplyGate
      (TensorGate (diagonalRight (2 ^ n) m₁ dx₁ dt) (diagonalRight (2 ^ k) m₂ dx₂ dt)) v) :
    Run 1 (coupledEvolution n k slices) ψ = coupledTarget n k m₁ dx₁ m₂ dx₂ dt slices ψ ∧
    GateCount (coupledEvolution n k slices) =
      (slices.map (fun s => GateCount s.pre + GateCount s.post)).sum +
        slices.length * (qftGateCost n + qftGateCost k) ∧
    QueryCount (coupledEvolution n k slices) =
      (slices.map (fun s => QueryCount s.pre + QueryCount s.post)).sum := by
  induction slices generalizing ψ with
  | nil => simp [coupledEvolution, coupledTarget]
  | cons s rest ih =>
    obtain ⟨hrun, hg, hq⟩ := coupled_step_run_and_cost n k m₁ dx₁ m₂ dx₂ dt
      s.potential s.pre s.post h₁ h₂ (hpre s (by simp)) (hpost s (by simp)) ψ
    have hrest := ih (ApplyGate (coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt s.potential) ψ)
      (fun u hu => hpre u (List.mem_cons_of_mem _ hu))
      (fun u hu => hpost u (List.mem_cons_of_mem _ hu))
    simp only [coupledEvolution, List.flatMap_cons, run_append, gateCount_append, queryCount_append,
      List.map_cons, List.sum_cons, List.length_cons, coupledTarget, List.foldl_cons] at ⊢
    rw [hrun]
    change _ = coupledTarget n k m₁ dx₁ m₂ dx₂ dt rest _ ∧ _ ∧ _
    rw [← coupledEvolution, hrest.1, hg, hq]
    rw [hrest.2.1, hrest.2.2]
    refine ⟨rfl, ?_, rfl⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Each resonant coupled kernel is unitary, including for a nonseparable potential. -/
theorem coupled_step_unitary (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ) (V : CoupledGrid n k → ℝ)
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ)) :
    coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt V ∈ Matrix.unitaryGroup (CoupledGrid n k) ℂ := by
  unfold coupledStepMatrix
  exact mul_mem (tensorGate_unitary (source_basis_map_unitary _ _ _ _ _ h₁)
    (source_basis_map_unitary _ _ _ _ _ h₂)) (multiRegisterPhase_mem_unitaryGroup _)

/-- Euclidean distance between two sampled grid states. -/
noncomputable def gridStateDistance (u v : QState I) : ℝ :=
  dist (toEuclidean_fromVec u) (toEuclidean_fromVec v)

/-- A unitary grid step does not amplify differences between its inputs. -/
private theorem gridStateDistance_applyGate (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (u v : QState I) :
    gridStateDistance (ApplyGate U u) (ApplyGate U v) = gridStateDistance u v := by
  unfold gridStateDistance
  simp only [dist_eq_norm, ← toEuclideanCLM_applyGate, ← map_sub]
  exact norm_toEuclideanCLM_of_mem_unitaryGroup hU _

/-- Sum the local defects relative to supplied target grid samples. Each entry is a time slice
paired with the target state after it. -/
def coupledDefectTotal (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ) :
    QState (CoupledGrid n k) → List (CoupledSlice n k × QState (CoupledGrid n k)) → ℝ
  | _, [] => 0
  | ψ, (s, next) :: tail =>
    gridStateDistance (ApplyGate (coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt s.potential) ψ) next +
      coupledDefectTotal n k m₁ dx₁ m₂ dx₂ dt next tail

/-- The propagated grid error is bounded by the loading mismatch plus the sum of local kernel
defects. The target samples are supplied by the caller. -/
theorem coupled_evolution_error (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ)
    (path : List (CoupledSlice n k × QState (CoupledGrid n k))) (u v : QState (CoupledGrid n k))
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ)) :
    gridStateDistance (coupledTarget n k m₁ dx₁ m₂ dx₂ dt (path.map Prod.fst) u)
      (path.foldl (fun _ entry => entry.2) v) ≤
      gridStateDistance u v + coupledDefectTotal n k m₁ dx₁ m₂ dx₂ dt v path := by
  induction path generalizing u v with
  | nil => simp [coupledTarget, coupledDefectTotal]
  | cons entry tail ih =>
    obtain ⟨s, next⟩ := entry
    let U := coupledStepMatrix n k m₁ dx₁ m₂ dx₂ dt s.potential
    have hU := coupled_step_unitary n k m₁ dx₁ m₂ dx₂ dt s.potential h₁ h₂
    have htri : gridStateDistance (ApplyGate U u) next ≤
        gridStateDistance (ApplyGate U u) (ApplyGate U v) +
          gridStateDistance (ApplyGate U v) next :=
      dist_triangle _ (toEuclidean_fromVec (ApplyGate U v)) _
    rw [gridStateDistance_applyGate U hU] at htri
    have ht := ih (ApplyGate U u) next
    simp only [List.map_cons, List.foldl_cons, coupledTarget, coupledDefectTotal] at ht ⊢
    linarith

/-- Every sequence of resonant coupled kernels preserves normalization. -/
theorem coupled_target_normalized (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ)
    (slices : List (CoupledSlice n k)) (ψ : QState (CoupledGrid n k))
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ))
    (hψ : Normalized ψ) :
    Normalized (coupledTarget n k m₁ dx₁ m₂ dx₂ dt slices ψ) := by
  induction slices generalizing ψ with
  | nil => exact hψ
  | cons s rest ih =>
    exact ih _ (normalized_applyGate (coupled_step_unitary n k m₁ dx₁ m₂ dx₂ dt
      s.potential h₁ h₂) hψ)

/-- For the actual word beginning with the supplied loader, the grid error is bounded by the
initial loading error plus the local defects. The final event has the finite-grid target
probability and the counts include the loader and every time slice. -/
theorem loaded_coupled_readout_and_cost (n k : ℕ) (m₁ dx₁ m₂ dx₂ dt : ℝ)
    (path : List (CoupledSlice n k × QState (CoupledGrid n k)))
    (loader : Circuit (CoupledGrid n k)) (seed reference : QState (CoupledGrid n k))
    (event : Finset (CoupledGrid n k)) (hloader : IsUnitaryCircuit loader) (hseed : Normalized seed)
    (h₁ : m₁ * dx₁ ^ 2 / dt = 2 * Real.pi / ((2 ^ n : ℕ) : ℝ))
    (h₂ : m₂ * dx₂ ^ 2 / dt = 2 * Real.pi / ((2 ^ k : ℕ) : ℝ))
    (hpre : ∀ s ∈ path.map Prod.fst, ∀ v, Run 1 s.pre v = ApplyGate
      (TensorGate (diagonalLeft (2 ^ n) m₁ dx₁ dt 0) (diagonalLeft (2 ^ k) m₂ dx₂ dt 0) *
        multiRegisterPhase (fun x => s.potential x * dt)) v)
    (hpost : ∀ s ∈ path.map Prod.fst, ∀ v, Run 1 s.post v = ApplyGate
      (TensorGate (diagonalRight (2 ^ n) m₁ dx₁ dt) (diagonalRight (2 ^ k) m₂ dx₂ dt)) v) :
    let slices := path.map Prod.fst
    let C := loader ++ coupledEvolution n k slices
    let loaded := Run 1 loader seed
    gridStateDistance (Run 1 C seed) (path.foldl (fun _ entry => entry.2) reference) ≤
      gridStateDistance loaded reference + coupledDefectTotal n k m₁ dx₁ m₂ dx₂ dt reference path ∧
    MeasureProb (Run 1 C seed) event =
      MeasureProb (coupledTarget n k m₁ dx₁ m₂ dx₂ dt slices loaded) event ∧
    GateCount C = GateCount loader + ((slices.map (fun s => GateCount s.pre + GateCount s.post)).sum +
      slices.length * (qftGateCost n + qftGateCost k)) ∧
    QueryCount C = QueryCount loader + (slices.map (fun s => QueryCount s.pre + QueryCount s.post)).sum ∧
    Normalized (Run 1 C seed) := by
  dsimp only
  obtain ⟨hrun, hg, hq⟩ := coupled_evolution_run_and_cost n k m₁ dx₁ m₂ dx₂ dt
    (path.map Prod.fst) (Run 1 loader seed) h₁ h₂ hpre hpost
  rw [run_append, hrun, gateCount_append, hg, queryCount_append, hq]
  refine ⟨coupled_evolution_error n k m₁ dx₁ m₂ dx₂ dt path _ reference h₁ h₂, rfl, rfl, rfl, ?_⟩
  exact coupled_target_normalized n k m₁ dx₁ m₂ dx₂ dt _ _ h₁ h₂
    (hloader.normalized_run (by simp) hseed)

end Qatlib.Papers.QSystemSim96.MainResults
