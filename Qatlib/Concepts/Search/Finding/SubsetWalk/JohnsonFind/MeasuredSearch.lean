/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.SubsetWalk.JohnsonFind.CacheUpdate
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.PhaseReflectionSearch
public import Qatlib.Concepts.Search.Walks.WalkSearch.Detection.CorrectedSzegedyDetector
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.BitSampledPreparedSearch
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Measured find with fresh phase registers

The search alternates a unitary marked check with a phase reflection of the walk, using
fresh phase registers at each round, and measures the vertex label. The spectral input is
an orthonormal family spanning the ideal reachable states, with the prepared uniform
data state as its distinguished zero-phase member. This interface makes that spectral
requirement explicit, including for walks with additional zero-phase workspace states.
The word uses the phase-reflection construction for search via quantum walks
[MagniezNayakRolandSantha2011].
-/

namespace Qatlib.Concepts.SubsetWalk.JohnsonFind

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.WalkSearch.CountedWalk
open Qatlib.Concepts.WalkSearch.ProjectorCS
open scoped BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Johnson row superposition with a coherent cache of the current subset. -/
noncomputable def johnsonStart {n r b : ℕ} (x : Fin n → Fin b → Bool) :
    QState ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) :=
  dataTagEmbed (n * b) (fun p => packedCache x p.1.1) (detectionInitial (johnsonKernel (n := n) (r := r)))

/-- The marked data configurations are exactly those with a marked current subset. -/
noncomputable def johnsonMarked {n r : ℕ} (b : ℕ) (S : Finset (Vertex n r)) :
    Finset ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) :=
  dataTagMarked (n * b) (Finset.univ.filter fun p => p.1 ∈ S)

/-- In the balanced range, the initial marked Born mass of the genuine Johnson
row-and-cache state is exactly the marked fraction of actual subsets. -/
theorem johnson_start_mass {n r b : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    (x : Fin n → Fin b → Bool) (S : Finset (Vertex n r)) :
    MeasureProb (johnsonStart x) (johnsonMarked b S) = (S.card : ℝ) / (n.choose r : ℝ) := by
  let _ := vertex_nonempty (show r ≤ n by omega)
  rw [johnsonStart, johnsonMarked, dataTagMeasure]
  rw [(detection_marked_initial_mass _ _ (johnsonKernel_isTransitionMatrix (by omega) hn)).2]
  rw [markedFraction, card_vertex]

/-- The coherent Johnson walk conjugated by the actual value cache. -/
noncomputable def johnsonDataWalk {n r b : ℕ} (x : Fin n → Fin b → Bool) :
    Matrix ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool))
      ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) ℂ :=
  dataTagWalk (n * b) (fun p => packedCache x p.1.1)
    (Qatlib.Concepts.WalkSearch.TwoLevelLower.SzegedyWalk (johnsonKernel (n := n) (r := r)))

/-- The cache conjugation preserves unitarity of the Johnson walk. -/
theorem johnson_data_walk_unitary {n r b : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    (x : Fin n → Fin b → Bool) :
    johnsonDataWalk (r := r) x ∈ Matrix.unitaryGroup _ ℂ := by
  unfold johnsonDataWalk dataTagWalk
  rw [dataTagGate_adjoint]
  exact (Matrix.unitaryGroup _ ℂ).mul_mem
    ((Matrix.unitaryGroup _ ℂ).mul_mem (dataTagGate_unitary _ _)
      (tensorGate_unitary
        (Qatlib.Concepts.WalkSearch.TwoLevelLower.szegedyWalk_unitary _
          (johnsonKernel_isTransitionMatrix (by omega) hn))
        ((Matrix.unitaryGroup _ ℂ).one_mem)))
    (dataTagGate_unitary _ _)

/-- Readout of a Johnson row-and-cache register projects onto the current subset. -/
def readJohnsonVertex {n r b M a : ℕ}
    (q : PhaseReflectionSpace ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) M a) :
    Vertex n r :=
  q.2.2.1.1

/-- Marked measurement outcomes yield actual marked subsets after discarding the
neighbor, data, and phase registers. -/
theorem read_johnson_vertex_mem {n r b M a : ℕ} (S : Finset (Vertex n r))
    {q : PhaseReflectionSpace ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) M a}
    (h : q.2.2 ∈ johnsonMarked b S) : readJohnsonVertex q ∈ S := by
  simpa [johnsonMarked, dataTagMarked, readJohnsonVertex] using h

/-- Recover the measured subset and return it only when the final verifier accepts. -/
def decodeJohnson {n r b M a : ℕ} (verify : Vertex n r → Bool)
    (q : PhaseReflectionSpace ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) M a) :
    Option (Vertex n r) :=
  if verify (readJohnsonVertex q) then some (readJohnsonVertex q) else none

/-- With an exact final verifier, measured marked data is precisely the event that
decodes to a subset. Every decoded subset is the actual measured vertex. -/
theorem decode_johnson_some_iff {n r b M a : ℕ} (S : Finset (Vertex n r))
    (verify : Vertex n r → Bool) (hv : ∀ v, verify v = true ↔ v ∈ S)
    (q : PhaseReflectionSpace ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)) M a)
    (v : Vertex n r) :
    decodeJohnson verify q = some v ↔ readJohnsonVertex q ∈ S ∧ readJohnsonVertex q = v := by
  by_cases h : verify (readJohnsonVertex q) = true
  · simp [decodeJohnson, h, (hv _).mp h]
  · have hn : readJohnsonVertex q ∉ S := fun hmem => h ((hv _).mpr hmem)
    simp [decodeJohnson, h, hn]

/-- At full subset size a classical verifier on the sole candidate suffices. -/
def findFull (n : ℕ) (verify : Vertex n n → Bool) : Option (Vertex n n) :=
  if verify (fullVertex n) then some (fullVertex n) else none

/-- The one-call full-set find returns the marked vertex whenever the check accepts it. -/
theorem find_full_eq_some {n : ℕ} (verify : Vertex n n → Bool) (v : Vertex n n)
    (h : verify v = true) : findFull n verify = some v := by
  rw [eq_full_vertex v] at h ⊢
  simp [findFull, h]

/-- The implemented search with a possibly inexact lifted check at each round.
The check is followed by the same fresh-register phase reflection as in exact search. -/
noncomputable def noisySearch (W : Matrix I I ℂ) (ψ : QState I) {M k : ℕ} (hM : 0 < M)
    (check : ∀ t, Matrix (PhaseReflectionSpace I M (k * (t + 1)))
      (PhaseReflectionSpace I M (k * (t + 1))) ℂ) :
    (t : ℕ) → QState (PhaseReflectionSpace I M (k * t))
  | 0 => phaseReflectionEmbed M (k * 0) ψ
  | t + 1 => ApplyGate (phaseFreshReflectionMatrix W M k t)
      (ApplyGate (check t) (phaseFreshAppend M k t hM (noisySearch W ψ hM check t)))

omit [Fintype I] [DecidableEq I] in
/-- Appending the fresh workspace preserves differences of amplitude vectors. -/
private theorem fresh_append_sub {M k : ℕ} (hM : 0 < M) (t : ℕ)
    (u v : QState (PhaseReflectionSpace I M (k * t))) :
    phaseFreshAppend M k t hM u - phaseFreshAppend M k t hM v =
      phaseFreshAppend M k t hM (u - v) := by
  funext q
  simp [phaseFreshAppend, relabelState, TensorState, mul_sub]

/-- A matrix gate commutes with subtraction of amplitude vectors. -/
private theorem apply_gate_sub {H : Type} [Fintype H] (U : Matrix H H ℂ)
    (u v : QState H) : ApplyGate U u - ApplyGate U v = ApplyGate U (u - v) :=
  (Matrix.mulVec_sub U u v).symm

/-- Unitary marking errors of at most `e` per use accumulate by at most `t*e`
in Euclidean distance to the exact-check execution. The hypothesis is on normalized
states in the full lifted workspace, so leakage is included. -/
theorem noisy_search_distance (W : Matrix I I ℂ) (ψ : QState I) (S : Finset I)
    {M k : ℕ} (hM : 2 ≤ M) (hW : W ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (check : ∀ t, Matrix (PhaseReflectionSpace I M (k * (t + 1)))
      (PhaseReflectionSpace I M (k * (t + 1))) ℂ)
    (hunit : ∀ t, check t ∈ Matrix.unitaryGroup _ ℂ) (e : ℝ)
    (herr : ∀ t (u : QState (PhaseReflectionSpace I M (k * (t + 1)))),
      Normalized u →
      ‖toEuclidean_fromVec (ApplyGate (check t) u -
        ApplyGate (phaseSearchCheck S M (k * (t + 1))) u)‖ ≤ e) (t : ℕ) :
    ‖toEuclidean_fromVec (noisySearch W ψ (by omega : 0 < M) check t -
        phaseSearchState W ψ S M k t)‖ ≤ (t : ℝ) * e := by
  induction t with
  | zero => simp [noisySearch, phaseSearchState, toEuclidean_fromVec]
  | succ t ih =>
    have hMp : 0 < M := by omega
    let a := phaseFreshAppend M k t hMp (noisySearch W ψ hMp check t)
    let b := phaseFreshAppend M k t hMp (phaseSearchState W ψ S M k t)
    have hb : Normalized b := (normalized_iff_norm_toEuclidean_fromVec _).mpr (by
      dsimp only [b]
      rw [phaseFreshAppend_norm, phaseSearchState_norm W ψ S M k t hW hM]
      exact (normalized_iff_norm_toEuclidean_fromVec _).mp hψ)
    rw [noisySearch, phaseSearchState, dite_eq_left hMp, apply_gate_sub,
      norm_applyGate_of_mem_unitaryGroup (phaseFreshReflectionMatrix_unitary W M k t hW hM)]
    change ‖toEuclidean_fromVec (ApplyGate (check t) a -
      ApplyGate (phaseSearchCheck S M (k * (t + 1))) b)‖ ≤ _
    rw [show ApplyGate (check t) a - ApplyGate (phaseSearchCheck S M (k * (t + 1))) b =
      (ApplyGate (check t) a - ApplyGate (check t) b) +
      (ApplyGate (check t) b - ApplyGate (phaseSearchCheck S M (k * (t + 1))) b) by abel]
    change ‖toEuclidean_fromVec (ApplyGate (check t) a - ApplyGate (check t) b) +
      toEuclidean_fromVec (ApplyGate (check t) b -
        ApplyGate (phaseSearchCheck S M (k * (t + 1))) b)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [apply_gate_sub, norm_applyGate_of_mem_unitaryGroup (hunit t)]
    dsimp only [a, b]
    rw [fresh_append_sub, phaseFreshAppend_norm]
    push_cast
    linarith [herr t b hb]

/-- All runs with unitary checks, including runs with approximation error, stay normalized. -/
theorem noisy_search_normalized (W : Matrix I I ℂ) (ψ : QState I) {M k : ℕ}
    (hM : 2 ≤ M) (hW : W ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (check : ∀ t, Matrix (PhaseReflectionSpace I M (k * (t + 1)))
      (PhaseReflectionSpace I M (k * (t + 1))) ℂ)
    (hunit : ∀ t, check t ∈ Matrix.unitaryGroup _ ℂ) (t : ℕ) :
    Normalized (noisySearch W ψ (by omega : 0 < M) check t) := by
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  induction t with
  | zero =>
    rw [noisySearch, phaseReflectionEmbed_norm _ _ (by omega)]
    exact (normalized_iff_norm_toEuclidean_fromVec _).mp hψ
  | succ t ih =>
    rw [noisySearch, norm_applyGate_of_mem_unitaryGroup
      (phaseFreshReflectionMatrix_unitary W M k t hW hM),
      norm_applyGate_of_mem_unitaryGroup (hunit t), phaseFreshAppend_norm]
    exact ih

/-- The spectral data for the reachable subspace of a unitary walk. The distinguished
state is its unique zero-phase basis vector. Ideal marking must preserve the span. -/
structure ReachableSpectrum (J : Type) [Fintype J] [DecidableEq J]
    (W : Matrix I I ℂ) (S : Finset I) (η : ℝ) where
  initial : J
  state : J → QState I
  phase : J → ℝ
  orthonormal : ∀ a b, Inner (state a) (state b) = if a = b then 1 else 0
  eigen : ∀ a, ApplyGate W (state a) = Complex.exp (2 * Real.pi * Complex.I * phase a) • state a
  initialPhase : phase initial = 0
  gap : ∀ a, a ≠ initial → η ≤ phaseDistance (phase a) 0
  closedUnderMark : ∀ c : J → ℂ, ∃ d : J → ℂ,
    ApplyGate (preparedMark S) (∑ a, c a • state a) = ∑ a, d a • state a

/-- The returned system label has at least the predicted Grover success probability
minus the phase-approximation and check-error budgets for the very same run. -/
theorem noisy_find_success {J : Type} [Fintype J] [DecidableEq J]
    (W : Matrix I I ℂ) (S : Finset I) (η θ : ℝ) (s : ReachableSpectrum J W S η)
    {M k : ℕ} (hM : 2 ≤ M) (hη : 0 < η) (hW : W ∈ Matrix.unitaryGroup I ℂ)
    (hθ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hp : MeasureProb (s.state s.initial) S = Real.sin θ ^ 2)
    (check : ∀ t, Matrix (PhaseReflectionSpace I M (k * (t + 1)))
      (PhaseReflectionSpace I M (k * (t + 1))) ℂ)
    (hunit : ∀ t, check t ∈ Matrix.unitaryGroup _ ℂ) (e : ℝ)
    (herr : ∀ t (u : QState (PhaseReflectionSpace I M (k * (t + 1)))),
      Normalized u →
      ‖toEuclidean_fromVec (ApplyGate (check t) u -
        ApplyGate (phaseSearchCheck S M (k * (t + 1))) u)‖ ≤ e) (t : ℕ) :
    Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 -
      4 * (t : ℝ) * (1 / (2 * (M : ℝ) * η)) ^ k - 2 * (t : ℝ) * e ≤
      MeasureProb (noisySearch W (s.state s.initial) (by omega : 0 < M) check t)
        (Finset.univ.filter fun q => q.2.2 ∈ S) := by
  let ψ := s.state s.initial
  have hψ : Normalized ψ := (normalized_iff_inner_self _).mpr (by
    simpa [ψ] using s.orthonormal s.initial s.initial)
  have hexact := phase_search_actual_marked_success J s.initial s.state s.phase W S M k t η θ
    hM hη hW s.orthonormal s.eigen s.initialPhase s.gap s.closedUnderMark hθ hθ₁ hp
  have hnorm : Normalized (phaseSearchState W ψ S M k t) :=
    (normalized_iff_norm_toEuclidean_fromVec _).mpr (by
      rw [phaseSearchState_norm W ψ S M k t hW hM]
      exact (normalized_iff_norm_toEuclidean_fromVec _).mp hψ)
  have hdiff := measureProb_sub_le_two_mul_l2
    (noisySearch W ψ (by omega : 0 < M) check t) (phaseSearchState W ψ S M k t)
    (Finset.univ.filter fun q => q.2.2 ∈ S)
    (noisy_search_normalized W ψ hM hW hψ check hunit t) hnorm
  have herror := noisy_search_distance W ψ S hM hW hψ check hunit e herr t
  have hdown := (neg_le_abs _).trans (hdiff.trans (mul_le_mul_of_nonneg_left herror (by norm_num)))
  dsimp only [ψ] at hdown
  linarith

/-- Uniform random Grover depth uses a window selected from the promised marked fraction.
The window works up to marked mass three quarters, since the doubled angle still has
sine at least the square root of the promise. -/
theorem find_window_size {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (hlo : ε ≤ Real.sin θ ^ 2)
    (hhi : Real.sin θ ^ 2 ≤ 3 / 4) :
    let m := ⌈1 / Real.sqrt ε⌉₊
    0 < m ∧ (m : ℝ) ≤ 2 / Real.sqrt ε ∧ 1 ≤ (m : ℝ) * Real.sin (2 * θ) := by
  dsimp only
  have hs := Real.sqrt_pos.mpr hε
  have hs' : Real.sqrt ε ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (hlo.trans (hhi.trans (show (3 : ℝ) / 4 ≤ 1 by norm_num)))
  have hbase : (1 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hs).mpr (by simpa using hs')
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hcos' : 1 / 2 ≤ Real.cos θ := by
    exact le_of_sq_le_sq (by nlinarith [Real.sin_sq_add_cos_sq θ]) hcos.le
  have hsine : Real.sqrt ε ≤ Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    calc
      _ ≤ Real.sin θ := (Real.sqrt_le_iff.mpr ⟨hsin.le, hlo⟩)
      _ ≤ 2 * Real.sin θ * Real.cos θ := by
        nlinarith [mul_nonneg hsin.le (sub_nonneg.mpr hcos')]
  have hceil := Nat.le_ceil (1 / Real.sqrt ε)
  have hpos : (0 : ℝ) < (↑(⌈1 / Real.sqrt ε⌉₊ : ℕ) : ℝ) :=
    (show (0 : ℝ) < 1 / Real.sqrt ε by positivity).trans_le hceil
  refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
  · have hceil2 := Nat.ceil_lt_add_one (show 0 ≤ 1 / Real.sqrt ε by positivity)
    have h2 : (2 : ℝ) / Real.sqrt ε = 1 / Real.sqrt ε + 1 / Real.sqrt ε := by ring
    linarith
  · calc
      1 = (1 / Real.sqrt ε) * Real.sqrt ε := by field_simp
      _ ≤ _ := mul_le_mul hceil hsine hs.le (by positivity)

/-- A uniform draw of the number of iterations has probability at least one eighth
of returning a marked label if the accumulated reflection and marking errors cost
at most one eighth in probability. The reference preparation is used only to
establish the ideal angle average and is called once in the actual run. -/
theorem noisy_find_window {J : Type} [Fintype J] [DecidableEq J]
    (W : Matrix I I ℂ) (S : Finset I) (η θ : ℝ) (s : ReachableSpectrum J W S η)
    {M k m : ℕ} (hM : 2 ≤ M) (hη : 0 < η) (hW : W ∈ Matrix.unitaryGroup I ℂ)
    (hθ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (A : Matrix I I ℂ) (anchor : I) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hprep : preparedAAState A anchor = s.state s.initial)
    (hp : MeasureProb (s.state s.initial) S = Real.sin θ ^ 2)
    (hm : 0 < m) (hwindow : 1 ≤ (m : ℝ) * Real.sin (2 * θ))
    (check : ∀ t, Matrix (PhaseReflectionSpace I M (k * (t + 1)))
      (PhaseReflectionSpace I M (k * (t + 1))) ℂ)
    (hunit : ∀ t, check t ∈ Matrix.unitaryGroup _ ℂ) (e : ℝ) (he : 0 ≤ e)
    (herr : ∀ t (u : QState (PhaseReflectionSpace I M (k * (t + 1)))),
      Normalized u →
      ‖toEuclidean_fromVec (ApplyGate (check t) u -
        ApplyGate (phaseSearchCheck S M (k * (t + 1))) u)‖ ≤ e)
    (herror : (m : ℝ) * (4 * (1 / (2 * (M : ℝ) * η)) ^ k + 2 * e) ≤ 1 / 8) :
    (1 / 8 : ℝ) ≤
      (∑ i : Fin m, MeasureProb
        (noisySearch W (s.state s.initial) (by omega : 0 < M) check i.val)
        (Finset.univ.filter fun q => q.2.2 ∈ S)) / (m : ℝ) := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hprob : MeasureProb (preparedAAState A anchor) S = Real.sin θ ^ 2 := by
    rw [hprep, hp]
  have hi := prepared_aa_uniform_success_lower A anchor S θ m hA hm hθ hθ₁ hprob hwindow
  have hi' := (le_div_iff₀ hmp).mp hi
  rw [← Finset.sum_congr rfl (fun (i : Fin m) _ =>
    (prepared_aa_born_success A anchor S θ i.val hA hθ hθ₁ hprob).symm)] at hi'
  let ideal : Fin m → ℝ := fun i => Real.sin ((2 * (i.val : ℝ) + 1) * θ) ^ 2
  let actual : Fin m → ℝ := fun i => MeasureProb
    (noisySearch W (s.state s.initial) (by omega : 0 < M) check i.val)
    (Finset.univ.filter fun q => q.2.2 ∈ S)
  have hsum : (∑ i, (ideal i - 1 / 8)) ≤ ∑ i, actual i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := noisy_find_success W S η θ s hM hη hW hθ hθ₁ hp check hunit e herr i.val
    have ht : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
    have hf : 0 ≤ 4 * (1 / (2 * (M : ℝ) * η)) ^ k + 2 * e := by positivity
    have hb := (mul_le_mul_of_nonneg_right ht hf).trans herror
    dsimp only [ideal, actual]
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change 1 / 4 * (m : ℝ) ≤ ∑ i, ideal i at hi'
  apply (le_div_iff₀ hmp).mpr
  change 1 / 8 * (m : ℝ) ≤ ∑ i, actual i
  linarith

/-- Charges one setup, all forward and inverse walk calls in the phase words,
one coherent check per round, and one final verifier call. -/
noncomputable def findQueries (M k t : ℕ) (setup walk check verify : ℝ) : ℝ :=
  setup + (phaseSearchLedger M k t).1 * walk + (phaseSearchLedger M k t).2.1 * check + verify

/-- A phase-estimation register width sufficient for gap `1/(π√r)` in turns. -/
noncomputable def phaseWidth (r : ℕ) : ℕ := ⌈Real.pi * Real.sqrt r⌉₊ + 2

/-- The phase width is bounded by a uniform multiple of `√r`, and at this width each
phase filter contracts the nonstationary component's reflection error factor by half. -/
theorem phase_width_bound {r : ℕ} (hr : 0 < r) :
    2 ≤ phaseWidth r ∧ (phaseWidth r : ℝ) ≤ 8 * Real.sqrt r ∧
      1 / (2 * (phaseWidth r : ℝ) * (1 / (Real.pi * Real.sqrt r))) ≤ 1 / 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr'
  have hπ : 0 < Real.pi * Real.sqrt r := by positivity
  have hlo := Nat.le_ceil (Real.pi * Real.sqrt r)
  have hhi := Nat.ceil_lt_add_one hπ.le
  refine ⟨by simp [phaseWidth], ?_, ?_⟩
  · simp only [phaseWidth, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [mul_nonneg (show 0 ≤ 4 - Real.pi by linarith [Real.pi_lt_d2])
      (Real.sqrt_nonneg (r : ℝ))]
  · have hw : Real.pi * Real.sqrt r ≤ (phaseWidth r : ℝ) := by
      simp only [phaseWidth, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hM : (0 : ℝ) < phaseWidth r := by
      simp only [phaseWidth, Nat.cast_add, Nat.cast_ofNat]
      positivity
    apply (div_le_iff₀ (by positivity : 0 < 2 * (phaseWidth r : ℝ) *
      (1 / (Real.pi * Real.sqrt r)))).mpr
    calc
      (1 : ℝ) ≤ (phaseWidth r : ℝ) / (Real.pi * Real.sqrt r) :=
        (le_div_iff₀ hπ).mpr (by simpa using hw)
      _ = _ := by ring

/-- With `t ≤ 2/√ε` and phase resolution `M ≤ 8√r`, the same finite search
has a uniform query bound. The accuracy multiplier `k` charges every repeated phase filter. -/
theorem find_queries_bound {M k t r : ℕ} {ε setup walk check verify : ℝ}
    (hM : 2 ≤ M) (ht : (t : ℝ) ≤ 2 / Real.sqrt ε) (hMr : (M : ℝ) ≤ 8 * Real.sqrt r)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hw : 0 ≤ walk) (hc : 0 ≤ check)
    (hv : verify ≤ check) :
    findQueries M k t setup walk check verify ≤
      setup + 32 / Real.sqrt ε * ((k : ℝ) * Real.sqrt r * walk + check) := by
  rw [findQueries, phase_search_fresh_access_ledger M k t hM]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h₁ : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε₁
  have ht₁ : (1 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hp).mpr (by simpa)
  have hM₁ : ((M - 1 : ℕ) : ℝ) ≤ 8 * Real.sqrt r :=
    (Nat.cast_le.mpr (Nat.sub_le M 1)).trans hMr
  calc
    _ ≤ setup + (2 * (k : ℝ) * (2 / Real.sqrt ε) * (8 * Real.sqrt r)) * walk +
        (2 / Real.sqrt ε) * check + check := by
      gcongr
    _ ≤ _ := by
      have h30 : (1 : ℝ) ≤ 30 / Real.sqrt ε := by
        rw [le_div_iff₀ hp]; linarith [h₁]
      have hring : (2 : ℝ) / Real.sqrt ε + 30 / Real.sqrt ε = 32 / Real.sqrt ε := by ring
      have h30' : (2 : ℝ) / Real.sqrt ε + 1 ≤ 32 / Real.sqrt ε := by linarith [h30, hring]
      have hcheck : (2 / Real.sqrt ε) * check + check ≤ 32 / Real.sqrt ε * check := by
        have h := mul_le_mul_of_nonneg_right h30' hc
        rwa [add_mul, one_mul] at h
      have hwalk : (2 * (k : ℝ) * (2 / Real.sqrt ε) * (8 * Real.sqrt r)) * walk =
          32 / Real.sqrt ε * ((k : ℝ) * Real.sqrt r * walk) := by ring
      rw [mul_add]
      linarith [hcheck, hwalk]

/-- A sufficiently accurate phase word at the Johnson resolution contributes at most
one sixteenth to the probability loss throughout the search window. -/
theorem phase_window_error {r k m : ℕ} (hr : 0 < r)
    (hk : 64 * (m : ℝ) ≤ (2 : ℝ) ^ k) :
    (m : ℝ) * (4 * (1 / (2 * (phaseWidth r : ℝ) *
      (1 / (Real.pi * Real.sqrt r)))) ^ k) ≤ 1 / 16 := by
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
    1 / (2 * (phaseWidth r : ℝ) * (1 / (Real.pi * Real.sqrt r)))) (phase_width_bound hr).2.2 k
  calc
    _ ≤ (m : ℝ) * (4 * (1 / 2 : ℝ) ^ k) := by gcongr
    _ = (4 * (m : ℝ)) / (2 : ℝ) ^ k := by rw [div_pow, one_pow]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- The phase filter uses the least number of repetitions whose power of two is
at least sixty-four times the largest allowed window length. -/
def phaseRepeats (m : ℕ) : ℕ := Nat.clog 2 (64 * m)

/-- The logarithmic repetition count meets the phase-error budget of the window. -/
theorem phase_repeats_sufficient (m : ℕ) : 64 * (m : ℝ) ≤ (2 : ℝ) ^ phaseRepeats m := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (64 * m)

/-- The pair of subset labels and the packed cache used by the Johnson search. -/
abbrev JohnsonWorkspace (n r b : ℕ) :=
  (Vertex n r × Vertex n r) × (Fin (n * b) → Bool)

instance {n r b : ℕ} : DecidableEq (JohnsonWorkspace n r b) :=
  inferInstanceAs (DecidableEq ((Vertex n r × Vertex n r) × (Fin (n * b) → Bool)))

/-- A random-depth execution of the data walk measures a marked current subset with
probability at least one eighth in the balanced range, given a reachable eigensystem,
an initial-state preparation and accurate coherent checks. At each depth the query
bound uses the supplied setup charge and the charges `U` for a controlled walk or
its inverse and `C` for a coherent check. The count also allows a final verification
at charge at most `C`. -/
theorem johnson_find_window {n r b k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (hr : 2 ≤ r) (hn : 2 * r ≤ n) (x : Fin n → Fin b → Bool)
    (S : Finset (Vertex n r)) (ε : ℝ)
    (s : ReachableSpectrum J (johnsonDataWalk x) (johnsonMarked b S)
      (1 / (Real.pi * Real.sqrt r)))
    (hstart : s.state s.initial = johnsonStart x)
    (A : Matrix (JohnsonWorkspace n r b) (JohnsonWorkspace n r b) ℂ)
    (anchor : JohnsonWorkspace n r b)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) (hprep : preparedAAState A anchor = johnsonStart x)
    (hε : 0 < ε)
    (hlo : ε ≤ (S.card : ℝ) / (n.choose r : ℝ))
    (hhi : (S.card : ℝ) / (n.choose r : ℝ) ≤ 3 / 4)
    (check : ∀ t, Matrix (PhaseReflectionSpace (JohnsonWorkspace n r b) (phaseWidth r) (k * (t + 1)))
      (PhaseReflectionSpace (JohnsonWorkspace n r b) (phaseWidth r) (k * (t + 1))) ℂ)
    (hunit : ∀ t, check t ∈ Matrix.unitaryGroup _ ℂ) (e : ℝ) (he : 0 ≤ e)
    (herr : ∀ t (u : QState (PhaseReflectionSpace (JohnsonWorkspace n r b) (phaseWidth r)
        (k * (t + 1)))), Normalized u →
      ‖toEuclidean_fromVec (ApplyGate (check t) u -
        ApplyGate (phaseSearchCheck (johnsonMarked b S) (phaseWidth r) (k * (t + 1))) u)‖ ≤ e)
    (hk : 64 * (↑(⌈1 / Real.sqrt ε⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
    (he' : (↑(⌈1 / Real.sqrt ε⌉₊ : ℕ) : ℝ) * (2 * e) ≤ 1 / 16)
    (setup U C verify : ℝ) (hU : 0 ≤ U) (hC : 0 ≤ C) (hv : verify ≤ C) :
    let m := ⌈1 / Real.sqrt ε⌉₊
    (1 / 8 : ℝ) ≤
      (∑ i : Fin m, MeasureProb
        (noisySearch (johnsonDataWalk x) (johnsonStart x)
          (by have := (phase_width_bound (show 0 < r by omega)).1; omega) check i.val)
        (Finset.univ.filter fun q => q.2.2 ∈ johnsonMarked b S)) / (m : ℝ) ∧
    ∀ i : Fin m, findQueries (phaseWidth r) k i.val setup U C verify ≤
      setup + 32 / Real.sqrt ε * ((k : ℝ) * Real.sqrt r * U + C) := by
  dsimp only
  have hrp : 0 < r := by omega
  obtain ⟨hM, hMr, _⟩ := phase_width_bound hrp
  let p : ℝ := (S.card : ℝ) / (n.choose r : ℝ)
  let θ := Real.arcsin (Real.sqrt p)
  have hp₀ : 0 < p := hε.trans_le hlo
  have hp₁ : p < 1 := hhi.trans_lt (by norm_num)
  have hroot : Real.sqrt p < 1 := by simpa using Real.sqrt_lt_sqrt hp₀.le hp₁
  have hθ : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hp₀)
  have hθ₁ : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hroot
  have hp : (S.card : ℝ) / (n.choose r : ℝ) = Real.sin θ ^ 2 := by
    change p = Real.sin (Real.arcsin (Real.sqrt p)) ^ 2
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hroot.le, Real.sq_sqrt hp₀.le]
  obtain ⟨hm, hmε, hmature⟩ := find_window_size hε hθ hθ₁ (hp ▸ hlo) (hp ▸ hhi)
  have hmass : MeasureProb (s.state s.initial) (johnsonMarked b S) = Real.sin θ ^ 2 := by
    rw [hstart, johnson_start_mass hr hn, hp]
  have hbudget := add_le_add (phase_window_error hrp hk) he'
  rw [← mul_add] at hbudget
  have he₀ : (0 : ℝ) < 1 / (Real.pi * Real.sqrt r) := by positivity
  have hs := noisy_find_window _ _ _ θ s hM he₀ (johnson_data_walk_unitary hr hn x) hθ hθ₁
    A anchor hA (hprep.trans hstart.symm) hmass hm hmature check
    hunit e he herr
    (hbudget.trans (by norm_num))
  refine ⟨?_, fun i => find_queries_bound hM ?_ hMr hε (by linarith) hU hC hv⟩
  · rw [hstart] at hs
    exact hs
  · exact (show (i.val : ℝ) ≤ (↑(⌈1 / Real.sqrt ε⌉₊ : ℕ) : ℝ) by
      exact_mod_cast i.isLt.le).trans hmε

end Qatlib.Concepts.SubsetWalk.JohnsonFind
