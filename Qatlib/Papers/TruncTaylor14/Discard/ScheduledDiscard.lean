/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.Discard.DiscardLinearMap
public import Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries

@[expose] public section

/-!
# A common schedule for Taylor simulation, discard error and queries

Use the full segments and possible shorter last segment from
`WordSeries.segment_normalization`. Each segment executes `sourceTaylorDiscardWord`
on a fresh workspace and discards the entire ancillary output. The channel uses
the Kraus operators of the evaluated word, including all outcomes. The same
list of words determines the query and gate counts. Its routed PREPARE uses the
balanced coefficients of `taylorLCUWord`. By `WordSeries.compensated_encoding`
each such compression agrees with the one-qubit correction of the unpadded
polynomial. Costs here refer to the routed implementation.

## Main statements

* `scheduled_error` gives the error accumulated over an arbitrary list of admissible
  segments at a user-selected degree.
* `scheduled_discard` bounds the trace-norm error on density matrices and the finite
  diamond distance. It gives the exact totals of controlled term queries (forward
  and inverse combined) and fixed matrix instructions for the same schedule.
* `scheduled_cost_rate` bounds these totals in terms of the total scaled time and
  requested error.

One query is a call to `taylorQuery` or its adjoint. A fixed matrix instruction
counts once regardless of its width. A compilation into elementary gates or
queries to a sparse row oracle would require additional cost bounds.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], pp. 2–3, Eqs. (7)–(21).
* [Watrous, 2018][Watrous2018], channel distance.
-/

noncomputable section
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries

namespace Qatlib.Papers.TruncTaylor14.DiscardCore

/-- The chronological segment durations for coefficient mass `Λ` and time `t`.
An exact multiple of `log 2` in scaled time has no final correction. -/
def segmentTimes (Λ t : ℝ) : List ℝ :=
  let q := ⌊Λ * t / Real.log 2⌋₊
  let u := Real.log 2 / Λ
  let v := t - q * u
  List.replicate q u ++ if v = 0 then [] else [v]

/-- The common Taylor degree. The factor `32` accounts for the cubic amplification
and discard error when converting the unamplified polynomial error to trace norm. -/
def discardOrder (r : ℕ) (ε : ℝ) : ℕ :=
  factorialTaylorCutoff (Nat.clog 2 ⌈2 * (r : ℝ) / (ε / 32)⌉₊)

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  {D : ℕ}

/-- Evaluate an amplified Taylor word on the query oracle and trace out the
workspace initialized at the empty word, false control and address `j₀`. -/
def discardStep (h : J → ℝ) (U : J → Operator D) (j₀ : J) (K : ℕ) (τ : ℝ) :
    Operator D →ₗ[ℂ] Operator D :=
  let A := relabelGate (taylorDiscardEquiv J (Fin D) K)
    (evaluate (taylorQuery U K) (sourceTaylorDiscardWord h j₀ τ K))
  let z := (taylorEmptyLabel J K, false, j₀)
  ∑ a, conjBranch (fun i j => A (a, i) (z, j))

/-- Compose the discarded outputs in chronological order. Each call to
`discardStep` starts with the same clean ancilla. The empty list acts as the identity. -/
def scheduledChannel (h : J → ℝ) (U : J → Operator D) (j₀ : J) (K : ℕ) :
    List ℝ → (Operator D →ₗ[ℂ] Operator D)
  | [] => LinearMap.id
  | τ :: ts => (scheduledChannel h U j₀ K ts).comp (discardStep h U j₀ K τ)

private theorem step_eq (h : J → ℝ) (U : J → Operator D) (j₀ : J) (K : ℕ) (τ : ℝ) :
    discardStep h U j₀ K τ =
      sourceDiscardLinearMap (sourceTaylorDiscardWorkspace h U j₀ τ K)
        (taylorEmptyLabel J K, false, j₀) := by
  let body := taylorLCUWord (I := Fin D) h j₀ τ K
  let P := rangeProjector (taylorFrame (I := Fin D) j₀ K)
  have he := (substitute_adjoint_evaluate_cost (taylorQuery U K) body
    (sourceDiscardOAAWord P)).1
  have ho := (source_discard_oaa_semantics (evaluate (taylorQuery U K) body) P).1
  have hs := relabel_rangeProjector_taylorFrame J (Fin D) j₀ K
  -- Resolve equality on the regrouped registers one product at a time.
  let : DecidableEq ((TaylorWordLabel J K × Bool × J) × Fin D) :=
    @instDecidableEqProd (TaylorWordLabel J K × Bool × J) (Fin D) inferInstance inferInstance
  unfold discardStep sourceTaylorDiscardWord
  rw [he, ho, relabelGate_obliviousAmplitudeAmplification, hs]
  rfl

private theorem word_cost (h : J → ℝ) (j₀ : J) (K : ℕ) (τ : ℝ)
    (hτ : taylorLambda h * |τ| ≤ Real.log 2) :
    let w := sourceTaylorDiscardWord (I := I) h j₀ τ K
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 3 * K ∧
      adjointGateCount w = 6 * K + 12 := by
  intro w
  let body := taylorLCUWord (I := I) h j₀ τ K
  let P := rangeProjector (taylorFrame (I := I) j₀ K)
  have hsub := substitute_adjoint_evaluate_cost 1 body (sourceDiscardOAAWord P)
  obtain ⟨hf, hw, hq, hg⟩ := taylor_lcu_actual_prepare_select_and_counts_ln2
    (I := I) h j₀ τ K hτ
  obtain ⟨_, hoq, hog⟩ := source_discard_oaa_semantics 1 P
  refine ⟨hsub.2.2.2 hw (source_discard_oaa_wellFormed P
      (rangeProjector_isOrthogonalProjector hf)), hsub.2.1.trans ?_, hsub.2.2.1.trans ?_⟩
  · rw [hoq, hq]
  · rw [hog, hoq, hg]
    ring

omit [DecidableEq J] in
private theorem schedule_spec (h : J → ℝ) (t ε : ℝ)
    (hΛ : 0 < taylorLambda h) (ht : 0 ≤ t) (he : 0 < ε) :
    let ts := segmentTimes (taylorLambda h) t
    let r := ⌈taylorLambda h * t / Real.log 2⌉₊
    let K := discardOrder r ε
    ts.length = r ∧ ts.sum = t ∧
    (∀ τ ∈ ts, 0 < τ ∧ taylorLambda h * |τ| ≤ Real.log 2) ∧
    (r : ℝ) * (32 * (2 / ((K + 1).factorial : ℝ))) ≤ ε := by
  rcases ht.eq_or_lt with hzero | ht
  · subst t
    simp [segmentTimes, he.le]
  intro ts r K
  let q := ⌊taylorLambda h * t / Real.log 2⌋₊
  let u := Real.log 2 / taylorLambda h
  let v := t - q * u
  obtain ⟨hr, hu, hfull, hv, hshort, duration, count, _, _, _, _, _, _, hf, _⟩ :=
    segment_normalization h t (ε / 32) hΛ ht (by positivity)
  change 2 / ((K + 1).factorial : ℝ) ≤ ε / 32 / r at hf
  change r = q + (if v = 0 then 0 else 1) at count
  have hlist : ts = List.replicate q u ++ if v = 0 then [] else [v] := rfl
  rw [hlist]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hz : v = 0 <;> simp [hz, count]
  · change (q : ℝ) * u + v = t at duration
    rw [List.sum_append, List.sum_replicate, nsmul_eq_mul]
    split
    · rename_i hz
      simpa only [List.sum_nil, hz] using duration
    · simpa only [List.sum_cons, List.sum_nil, add_zero] using duration
  · intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hτ
      exact ⟨hu, by rw [abs_of_pos hu]; exact hfull.le⟩
    · split at hτ
      · contradiction
      · rename_i hz
        obtain rfl := List.mem_singleton.mp hτ
        exact ⟨lt_of_le_of_ne hv (Ne.symm hz), by rw [abs_of_nonneg hv]; exact hshort.le⟩
  · have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hbound := (le_div_iff₀ hp).mp hf
    linarith

-- At scale two the cubic defect is at most 8δ for 0 ≤ δ ≤ 2. Discarding the
-- whole ancilla costs at most a further factor of four on a density matrix.
private theorem step_accuracy {A : Type} [Fintype A] [DecidableEq A]
    {W : Matrix (A × I) (A × I) ℂ} {z : A} {P V : Matrix I I ℂ}
    (enc : IsBlockEncoding W z P 2) (hV : V ∈ unitaryGroup I ℂ)
    {δ : ℝ} (herr : ‖P - V‖ ≤ δ) (hd : δ ≤ 2)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (ResetDiscardStepCorrected W z ρ).PosSemidef ∧
    (ResetDiscardStepCorrected W z ρ).trace = 1 ∧
    (ResetDiscardStepCorrected W z ρ - V * ρ * Vᴴ).traceNorm ≤ 32 * δ := by
  obtain ⟨hp, htr⟩ := resetDiscardStepCorrected_density W z enc.1 ρ hρ ht
  have hδ := (norm_nonneg _).trans herr
  refine ⟨hp, htr, ?_⟩
  rw [show 32 * δ = 4 * (8 * δ) by ring]
  refine resetDiscardStepCorrected_error W z V _ enc.1 hV ?_ ρ hρ ht
  rw [resetDiscardStepCorrected_corner W z P 2 enc]
  have hc := l2_norm_scaled_cubic_sub_unitary_le hV herr ((3 / 2 : ℝ) : ℂ)
    ((4 / 2 ^ 3 : ℝ) : ℂ)
  apply hc.trans
  rw [show ((3 / 2 : ℝ) : ℂ) - ((4 / 2 ^ 3 : ℝ) : ℂ) - 1 = 0 by norm_num,
    norm_zero, add_zero, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)]
  apply mul_le_mul_of_nonneg_right _ hδ
  nlinarith [pow_le_pow_left₀ hδ hd 2]

-- Apply each amplified workspace to the current density and trace the entire
-- ancilla. This form admits an arbitrary finite spectator system in the index I.
private def execution (h : J → ℝ) (U : J → Matrix I I ℂ) (j₀ : J) (K : ℕ)
    (ts : List ℝ) (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  ts.foldl (fun X τ => ResetDiscardStepCorrected
    (sourceTaylorDiscardWorkspace h U j₀ τ K) (taylorEmptyLabel J K, false, j₀) X) ρ

private theorem execution_accuracy (h : J → ℝ) (U : J → Matrix I I ℂ) (j₀ : J)
    (hU : ∀ j, U j ∈ unitaryGroup I ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian) (K : ℕ)
    (ts : List ℝ) (hseg : ∀ τ ∈ ts, taylorLambda h * |τ| ≤ Real.log 2)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let V := HamiltonianEvolution (∑ j, (h j : ℂ) • U j) ts.sum
    (execution h U j₀ K ts ρ - V * ρ * Vᴴ).traceNorm ≤
      ts.length * (32 * (2 / ((K + 1).factorial : ℝ))) := by
  intro V
  let H := ∑ j, (h j : ℂ) • U j
  let δ := 2 / ((K + 1).factorial : ℝ)
  have hd : δ ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast Nat.factorial_pos _)
  induction ts generalizing ρ with
  | nil => simp [V, execution]
  | cons τ ts ih =>
    have hτ := hseg τ List.mem_cons_self
    let W := sourceTaylorDiscardWorkspace h U j₀ τ K
    let z := (taylorEmptyLabel J K, false, j₀)
    let V₁ := HamiltonianEvolution H τ
    let V₂ := HamiltonianEvolution H ts.sum
    let σ := ResetDiscardStepCorrected W z ρ
    have henc := taylor_discard_block_encoding_ln2 J I h U j₀ τ K hU hτ
    have herr := taylor_ln2_matrix_remainder J I h U τ K hU hτ
    obtain ⟨hσ, ht, hstep⟩ := step_accuracy henc (hamiltonianEvolution_unitary hH τ) herr hd ρ hρ htr
    have hrest := ih (fun t ht' => hseg t (List.mem_cons_of_mem _ ht')) σ hσ ht
    have hnorm : ‖V₂‖ ≤ 1 := l2_norm_unitary_le_one (hamiltonianEvolution_unitary hH _)
    have hsand : (V₂ * (σ - V₁ * ρ * V₁ᴴ) * V₂ᴴ).traceNorm ≤ 32 * δ :=
      (Matrix.traceNorm_sandwich_le hnorm
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact hnorm)).trans hstep
    have hv : V = V₂ * V₁ := by
      unfold V
      rw [List.sum_cons, add_comm, hamiltonianEvolution_add]
    have hsplit : execution h U j₀ K (τ :: ts) ρ - V * ρ * Vᴴ =
        (execution h U j₀ K ts σ - V₂ * σ * V₂ᴴ) + V₂ * (σ - V₁ * ρ * V₁ᴴ) * V₂ᴴ := by
      rw [hv, Matrix.conjTranspose_mul]
      change execution h U j₀ K ts σ - _ = _
      simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      abel
    rw [hsplit]
    refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add hrest hsand).trans_eq ?_)
    unfold δ
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem execution_eq (h : J → ℝ) (U : J → Operator D) (j₀ : J) (K : ℕ)
    (ts : List ℝ) (X : Operator D) :
    scheduledChannel h U j₀ K ts X = execution h U j₀ K ts X := by
  induction ts generalizing X with
  | nil => rfl
  | cons τ ts ih =>
    rw [scheduledChannel, LinearMap.comp_apply, ih, step_eq]
    let W := sourceTaylorDiscardWorkspace h U j₀ τ K
    let z := (taylorEmptyLabel J K, false, j₀)
    have step : sourceDiscardLinearMap W z X = ResetDiscardStepCorrected W z X :=
      (sourceDiscardLinearMap_semantics _ D W z).1 1 X
    rw [step]
    rfl

private theorem execution_reference (h : J → ℝ) (U : J → Operator D) (j₀ : J) (K : ℕ)
    (ts : List ℝ) (a : ℕ) (X : Matrix (Fin D × Fin a) (Fin D × Fin a) ℂ) :
    tensorLeft (scheduledChannel h U j₀ K ts) X =
      execution h (fun j => TensorGate (U j) (1 : Operator a)) j₀ K ts X := by
  induction ts generalizing X with
  | nil => exact tensorLeft_id X
  | cons τ ts ih =>
    let W := sourceTaylorDiscardWorkspace h U j₀ τ K
    let z := (taylorEmptyLabel J K, false, j₀)
    have step : tensorLeft (sourceDiscardLinearMap W z) X =
        ResetDiscardStepCorrected (sourceDiscardWorkspaceReference a W) z X :=
      (sourceDiscardLinearMap_semantics _ D W z).2 a 1 X
    rw [scheduledChannel, tensorLeft_comp, ih, step_eq, step,
      ← sourceTaylorDiscardWorkspace_reference]
    rfl

private theorem channel_properties (h : J → ℝ) (U : J → Operator D) (j₀ : J)
    (hU : ∀ j, U j ∈ unitaryGroup (Fin D) ℂ) (K : ℕ)
    (ts : List ℝ) (hseg : ∀ τ ∈ ts, taylorLambda h * |τ| ≤ Real.log 2) :
    CompletelyPositive (scheduledChannel h U j₀ K ts) ∧
      TracePreserving (scheduledChannel h U j₀ K ts) := by
  induction ts with
  | nil => exact ⟨(QuantumChannel.id D).completelyPositive, (QuantumChannel.id D).tracePreserving⟩
  | cons τ ts ih =>
    have hτ := hseg τ List.mem_cons_self
    have hW := (taylor_discard_block_encoding_ln2 J (Fin D) h U j₀ τ K hU hτ).1
    have hs := sourceDiscardLinearMap_channel _ D (sourceTaylorDiscardWorkspace h U j₀ τ K)
      (taylorEmptyLabel J K, false, j₀) hW
    have ht := ih (fun t ht' => hseg t (List.mem_cons_of_mem _ ht'))
    rw [scheduledChannel, step_eq]
    refine ⟨ht.1.comp hs.1, fun X => ?_⟩
    rw [LinearMap.comp_apply, ht.2, hs.2]

/-- For any list of segment durations satisfying the log-two bound and any common
degree `K`, the discarded channel is completely positive and trace preserving.
The error on density matrices and the finite diamond distance are at most
`32 r δ`, where `δ = 2/(K+1)!` controls the polynomial error on each of the `r`
segments. The bound refers to the full output after each discard, without
postselection [BerryEtAl2015Taylor]. -/
theorem scheduled_error (h : J → ℝ) (U : J → Operator D) (j₀ : J)
    (hU : ∀ j, U j ∈ unitaryGroup (Fin D) ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian) (K : ℕ)
    (ts : List ℝ) (hseg : ∀ τ ∈ ts, taylorLambda h * |τ| ≤ Real.log 2) :
    let ε := ts.length * (32 * (2 / ((K + 1).factorial : ℝ)))
    let Φ := scheduledChannel h U j₀ K ts
    let V := HamiltonianEvolution (∑ j, (h j : ℂ) • U j) ts.sum
    CompletelyPositive Φ ∧ TracePreserving Φ ∧
    (∀ ρ : Operator D, ρ.PosSemidef → ρ.trace = 1 → (Φ ρ - V * ρ * Vᴴ).traceNorm ≤ ε) ∧
    finiteDiamondDistance Φ (conjBranch V) ≤ ENNReal.ofReal ε := by
  intro ε Φ V
  have hε : 0 ≤ ε := by unfold ε; positivity
  obtain ⟨hp, htr⟩ := channel_properties h U j₀ hU K ts hseg
  refine ⟨hp, htr, ?_, ?_⟩
  · intro ρ hρ ht
    unfold Φ
    rw [execution_eq]
    exact execution_accuracy h U j₀ hU hH K ts hseg ρ hρ ht
  have density (a : ℕ) (ρ : Matrix (Fin D × Fin a) (Fin D × Fin a) ℂ)
      (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
      (tensorLeft (Φ - conjBranch V) ρ).traceNorm ≤ ε := by
    let U' := fun j => TensorGate (U j) (1 : Operator a)
    have he : (∑ j, (h j : ℂ) • U' j) = TensorGate (∑ j, (h j : ℂ) • U j) (1 : Operator a) := by
      ext i k
      simp [U', TensorGate, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
    have hu (j) : U' j ∈ unitaryGroup _ ℂ :=
      tensorGate_unitary (hU j) (unitaryGroup _ ℂ).one_mem
    have hh : (∑ j, (h j : ℂ) • U' j).IsHermitian := by
      rw [he, IsHermitian, tensorGate_conjTranspose, hH.eq, Matrix.conjTranspose_one]
    have err := execution_accuracy h U' j₀ hu hh K ts hseg ρ hρ ht
    have target : HamiltonianEvolution (∑ j, (h j : ℂ) • U' j) ts.sum =
        TensorGate V (1 : Operator a) := by
      rw [he]
      exact sourceTaylorReferenceEvolution D a _ _
    rw [target] at err
    unfold Φ
    rw [diamond_tensorLeft_map_sub, execution_reference, tensorLeft_conjBranch]
    exact err
  have raw := finite_reference_density_error_to_raw D D (Φ - conjBranch V) ε hε density
  have dist := finiteDiamondDistance_le_of_uniform Φ (conjBranch V) (2 * ε) (by positivity)
    (fun a X => by rw [← diamond_tensorLeft_map_sub]; exact raw a X)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at dist

private theorem list_counts (h : J → ℝ) (j₀ : J) (K : ℕ)
    (ts : List ℝ) (hseg : ∀ τ ∈ ts, taylorLambda h * |τ| ≤ Real.log 2) :
    let words := ts.map (fun τ => sourceTaylorDiscardWord (I := I) h j₀ τ K)
    (∀ w ∈ words, WellFormedAdjointCircuit w) ∧
    (words.map adjointQueryCount).sum = 3 * ts.length * K ∧
    (words.map adjointGateCount).sum = ts.length * (6 * K + 12) := by
  intro words
  have each (w) (hw : w ∈ words) :
      WellFormedAdjointCircuit w ∧ adjointQueryCount w = 3 * K ∧
        adjointGateCount w = 6 * K + 12 := by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
    exact word_cost h j₀ K τ (hseg τ hτ)
  refine ⟨fun w hw => (each w hw).1, ?_, ?_⟩
  · rw [List.map_congr_left (g := fun _ => 3 * K) (fun w hw => (each w hw).2.1),
      List.map_const', List.sum_replicate]
    simp only [words, List.length_map, smul_eq_mul]
    ring
  · rw [List.map_congr_left (g := fun _ => 6 * K + 12) (fun w hw => (each w hw).2.2),
      List.map_const', List.sum_replicate]
    simp only [words, List.length_map, smul_eq_mul]

/-- The same executed list has the stated accuracy and cost. For any positive
coefficient mass, any `t ≥ 0` and any `ε > 0`, divide the error budget by `32`
before selecting the Taylor degree. Each full segment has scaled duration `log 2`.
A positive remainder uses one final, shorter word with the same degree.

Every list element in `words` is evaluated on `taylorQuery U K` by `discardStep`.
The system output has trace-norm error at most `ε` on every density matrix.
The channel is completely positive, trace preserving and within finite diamond
distance `ε` of the ideal evolution. The counts sum the forward and adjoint
queries and fixed matrix instructions across the resets [BerryEtAl2015Taylor]. -/
theorem scheduled_discard (h : J → ℝ) (U : J → Operator D) (j₀ : J)
    (hU : ∀ j, U j ∈ unitaryGroup (Fin D) ℂ)
    (hH : (∑ j, (h j : ℂ) • U j).IsHermitian) (hΛ : 0 < taylorLambda h)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    let ts := segmentTimes (taylorLambda h) t
    let r := ⌈taylorLambda h * t / Real.log 2⌉₊
    let K := discardOrder r ε
    let words := ts.map (fun τ => sourceTaylorDiscardWord (I := Fin D) h j₀ τ K)
    let Φ := scheduledChannel h U j₀ K ts
    let V := HamiltonianEvolution (∑ j, (h j : ℂ) • U j) t
    ts.length = r ∧ ts.sum = t ∧
    (∀ τ ∈ ts, 0 < τ ∧ taylorLambda h * |τ| ≤ Real.log 2) ∧
    (∀ w ∈ words, WellFormedAdjointCircuit w) ∧
    (words.map adjointQueryCount).sum = 3 * r * K ∧
    (words.map adjointGateCount).sum = r * (6 * K + 12) ∧
    CompletelyPositive Φ ∧ TracePreserving Φ ∧
    (∀ ρ : Operator D, ρ.PosSemidef → ρ.trace = 1 → (Φ ρ - V * ρ * Vᴴ).traceNorm ≤ ε) ∧
    finiteDiamondDistance Φ (conjBranch V) ≤ ENNReal.ofReal ε := by
  intro ts r K words Φ V
  obtain ⟨hlen, hsum, hseg, budget⟩ := schedule_spec h t ε hΛ ht he
  have valid (τ) (hτ : τ ∈ ts) := (hseg τ hτ).2
  obtain ⟨hw, hq, hg⟩ := list_counts (I := Fin D) h j₀ K ts valid
  have dist := scheduled_error h U j₀ hU hH K ts valid
  rw [show ts.sum = t from hsum, show ts.length = r from hlen] at dist
  obtain ⟨hp, htr, herr, hdiamond⟩ := dist
  refine ⟨hlen, hsum, hseg, hw, hq.trans ?_, hg.trans ?_, hp, htr,
    fun ρ hρ htρ => (herr ρ hρ htρ).trans budget,
    hdiamond.trans (ENNReal.ofReal_le_ofReal budget)⟩
  · rw [show ts.length = r from hlen]
  · rw [show ts.length = r from hlen]

-- The constant rescaling of ε in discardOrder changes the logarithmic bound
-- by a bounded factor. Include the constant instruction overhead at degree zero.
private theorem adjusted_rate :
    ∃ C x₀ : ℝ, 0 < C ∧ 32 ≤ x₀ ∧ ∀ (T ε : ℝ), 1 ≤ T → 0 < ε →
      let x := T / ε
      let r := ⌈T / Real.log 2⌉₊
      let K := discardOrder r ε
      x₀ ≤ x → (r : ℝ) ≤ 3 * T ∧ 0 < Real.log (Real.log x) ∧
        ((K : ℝ) + 1) * Real.log (Real.log x) ≤ C * Real.log x := by
  obtain ⟨C, x₀, hC, _, rate⟩ := segment_cutoff_rate
  refine ⟨2 * C + 1, max 32 x₀, by positivity, le_max_left _ _, ?_⟩
  intro T ε hT he x r K hx
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  have hx' : x ≤ 32 * x := by linarith
  have scaled : T / (ε / 32) = 32 * x := by unfold x; ring
  have estimate := rate T (ε / 32) hT (by positivity)
  dsimp only at estimate
  rw [scaled] at estimate
  obtain ⟨_, hr, hpos, hk⟩ := estimate (hx₂.trans hx')
  have hlog : 1 < Real.log x := by
    have hb := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 3 ≤ x by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hb
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hlo : Real.log (Real.log x) ≤ Real.log (Real.log (32 * x)) :=
    Real.log_le_log (zero_lt_one.trans hlog) (Real.log_le_log hp hx')
  have hhi : Real.log (32 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num) hx₁]
  have hbound : (K : ℝ) * Real.log (Real.log x) ≤ C * (2 * Real.log x) :=
    (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg K)).trans
      (((le_div_iff₀ hpos).mp hk).trans (mul_le_mul_of_nonneg_left hhi hC.le))
  refine ⟨hr, Real.log_pos hlog, ?_⟩
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog)]

/-- For scaled time `T ≥ 1` and sufficiently large `x = T / ε`, the scheduled
words take `O(T log x / log log x)` controlled term queries and fixed matrix
instructions. The same cutoff `discardOrder` budgets amplification, fresh
ancillas and the possible final short segment in `scheduled_discard`.
The oracle and the system dimension do not enter the constants. -/
theorem scheduled_cost_rate :
    ∃ C x₀ : ℝ, 0 < C ∧ 32 ≤ x₀ ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (D : ℕ) (h : J → ℝ) (j₀ : J)
      (t ε : ℝ), 0 < t → 0 < ε →
      let T := taylorLambda h * t
      let x := T / ε
      let r := ⌈T / Real.log 2⌉₊
      let K := discardOrder r ε
      let ts := segmentTimes (taylorLambda h) t
      let words := ts.map (fun τ => sourceTaylorDiscardWord (I := Fin D) h j₀ τ K)
      1 ≤ T → x₀ ≤ x →
        ((words.map adjointQueryCount).sum : ℝ) ≤ C * T * Real.log x / Real.log (Real.log x) ∧
        ((words.map adjointGateCount).sum : ℝ) ≤ C * T * Real.log x / Real.log (Real.log x) := by
  obtain ⟨C, x₀, hC, hx₀, rate⟩ := adjusted_rate
  refine ⟨36 * C, x₀, by positivity, hx₀, ?_⟩
  intro J _ _ D h j₀ t ε ht he T x r K ts words hT hx
  have hΛ : 0 < taylorLambda h := pos_of_mul_pos_left (zero_lt_one.trans_le hT) ht.le
  obtain ⟨hlen, _, hseg, _⟩ := schedule_spec h t ε hΛ ht.le he
  obtain ⟨_, hq, hg⟩ := list_counts (I := Fin D) h j₀ K ts (fun τ hτ => (hseg τ hτ).2)
  obtain ⟨hr, hp, hk⟩ := rate T ε hT he hx
  have main : (r : ℝ) * (12 * ((K : ℝ) + 1)) ≤
      36 * C * T * Real.log x / Real.log (Real.log x) := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ 3 * T * (12 * ((K : ℝ) + 1)) * Real.log (Real.log x) := by gcongr
      _ = 36 * T * (((K : ℝ) + 1) * Real.log (Real.log x)) := by ring
      _ ≤ 36 * T * (C * Real.log x) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  unfold words
  rw [hq, hg, show ts.length = r from hlen]
  push_cast
  constructor
  · exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) K]) main
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) K])
      (Nat.cast_nonneg r)) main

end Qatlib.Papers.TruncTaylor14.DiscardCore
