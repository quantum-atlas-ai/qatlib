/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Papers.DistTesting09.AmpEstimation.OracleState

@[expose] public section

/-!
# Sampling the original distribution oracle

The sample used in UTest and the other testers has the distribution of the classical
output induced by the given oracle table. The proof implements it by an actual measured
query to any original unitary oracle extension. The batch word reuses a single
physical oracle port and realizes the independent joint law on any finite event.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.DistTesting09.AmpEstimation
open scoped BigOperators

namespace Qatlib.Papers.DistTesting09.AmpEstimation

/-- Prepare the uniform seed in a zero-initialized pair and call the original oracle once. -/
noncomputable def sampleWord (S N : ℕ) : Circuit (Fin S × Fin (N+1)) :=
  [.gate (TensorGate (QFTMatrix S) (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)), .query]

/-- The preparation and single oracle query produce the original coherent sample state. -/
theorem sample_word_state {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s))) :
    Run O (sampleWord S N) (Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))) =
      fun p => oracleState sample p := by
  let c : ℂ := (Real.sqrt (S : ℝ) : ℂ)⁻¹
  simp only [sampleWord, run_gate, run_query, run_nil]
  rw [← tensorState_ket_ket, applyGate_tensorGate, applyGate_one, qftMatrix_ket_zero]
  have hclean : TensorState (fun _ : Fin S => c) (Ket (0 : Fin (N+1))) =
      ∑ s : Fin S, c • Ket (s, (0 : Fin (N+1))) := by
    funext p
    rcases p with ⟨s,y⟩
    rw [tensorState_apply, Finset.sum_apply, Finset.sum_eq_single s]
    · by_cases h : y = 0 <;> simp [Ket, h]
    · intro i _ hi
      have h : (s,y) ≠ (i, (0 : Fin (N+1))) := fun he => hi (congrArg Prod.fst he).symm
      change c * Ket (i, (0 : Fin (N+1))) (s,y) = _
      rw [ket_apply, ite_eq_right h, mul_zero]
    · simp
  rw [hclean]
  change O.mulVecLin _ = _
  rw [map_sum]
  simp_rw [map_smul, Matrix.mulVecLin_apply]
  change (∑ s : Fin S, c • ApplyGate O (Ket (s, (0 : Fin (N+1))))) = _
  simp_rw [hcompute]
  funext p
  rcases p with ⟨s,y⟩
  rw [Finset.sum_apply, Finset.sum_eq_single s, oracleState_apply]
  · by_cases h : y = regIncl (sample s) <;> simp [Ket, h, c]
  · intro i _ hi
    have h : (s,y) ≠ (i, regIncl (sample i)) := fun he => hi (congrArg Prod.fst he).symm
    change c * Ket (i, regIncl (sample i)) (s,y) = _
    rw [ket_apply, ite_eq_right h, mul_zero]
  · simp

/-- Measuring the output register of the one-query word yields exactly the original oracle
distribution on all selected events. -/
theorem sample_word_law {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (event : Finset (Fin N)) :
    let out := Run O (sampleWord S N) (Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1))))
    IsUnitaryCircuit (sampleWord S N) ∧ QueryCount (sampleWord S N) = 1 ∧
      MeasureProb out (Finset.univ ×ˢ event.map ⟨regIncl, regIncl_injective⟩) =
        ∑ y ∈ event, (oracleDist sample hS).prob y := by
  classical
  refine ⟨?_, rfl, ?_⟩
  · simp only [sampleWord, isUnitaryCircuit_gate, isUnitaryCircuit_query,
      isUnitaryCircuit_nil, and_true]
    exact tensorGate_unitary (qftMatrix_unitary hS) (Submonoid.one_mem _)
  · rw [sample_word_state hS sample O hcompute, oracleDist_mass]
    unfold MeasureProb BornProb
    rw [Finset.sum_product]
    have hinner (s : Fin S) :
        ∑ y ∈ event.map ⟨regIncl, regIncl_injective⟩, ‖oracleState sample (s,y)‖ ^ 2 =
          if sample s ∈ event then ((S : ℝ)⁻¹) else 0 := by
      rw [Finset.sum_map]
      by_cases hs : sample s ∈ event
      · rw [Finset.sum_eq_single (sample s)]
        · simp [hs, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S)]
        · intro y _ hy
          have hy' : regIncl y ≠ regIncl (sample s) := fun h => hy (regIncl_injective h)
          simp [hy']
        · exact fun hn => (hn hs).elim
      · rw [ite_eq_right hs]
        apply Finset.sum_eq_zero
        intro y hy
        have hy' : regIncl y ≠ regIncl (sample s) := by
          intro h
          exact hs ((regIncl_injective h) ▸ hy)
        simp [hy']
    rw [Finset.sum_congr rfl (fun s _ => hinner s), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rfl

variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J]
  [DecidableEq I] [DecidableEq R] [DecidableEq J]

/-- Extend every known gate by an independent right-hand register and leave oracle calls intact. -/
noncomputable def liftWithSpace (C : Circuit I) : Circuit (I × J) :=
  C.map fun
    | .query => .query
    | .gate G => .gate (TensorGate G (1 : Matrix J J ℂ))

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- Extending by an idle register preserves the exact number of paid calls. -/
theorem lift_with_space_count (C : Circuit I) :
    QueryCount (liftWithSpace (J := J) C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons step rest ih =>
    cases step <;> simp [liftWithSpace] at ih ⊢ <;> rw [ih]

/-- Unitary known gates stay unitary when the new register is idle. -/
theorem lift_with_space_legal (C : Circuit I) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (liftWithSpace (J := J) C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons step rest ih =>
    cases step with
    | query =>
      exact (isUnitaryCircuit_query _).2 (ih ((isUnitaryCircuit_query _).1 hC))
    | gate G =>
      have ⟨hG, hRest⟩ := (isUnitaryCircuit_gate G rest).1 hC
      exact (isUnitaryCircuit_gate _ _).2
        ⟨tensorGate_unitary hG (Submonoid.one_mem _), ih hRest⟩

omit [DecidableEq I] in
/-- Executing the extended circuit applies the old oracle on the old registers and leaves
an arbitrary product-state spectator unchanged. -/
theorem lift_with_space_run (O : Matrix I I ℂ) (C : Circuit I) (ψ : QState I) (φ : QState J) :
    Run (TensorGate O (1 : Matrix J J ℂ)) (liftWithSpace C) (TensorState ψ φ) =
      TensorState (Run O C ψ) φ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | query =>
      change Run _ (.query :: liftWithSpace rest) _ = _
      rw [run_query, applyGate_tensorGate, applyGate_one, ih, run_query]
    | gate G =>
      change Run _ (.gate (TensorGate G (1 : Matrix J J ℂ)) :: liftWithSpace rest) _ = _
      rw [run_gate, applyGate_tensorGate, applyGate_one, ih, run_gate]

/-- Exchange the active oracle register with the fresh copy, preserving retained results. -/
def swapEnd : ((I × R) × I) → ((I × R) × I) :=
  fun p => ((p.2,p.1.2), p.1.1)

omit [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] in
private theorem swap_end_involutive : Function.Involutive (swapEnd (I := I) (R := R)) := by
  rintro ⟨⟨a,b⟩,c⟩
  rfl

/-- One real call on the fresh copy, implemented by moving it through the shared port. -/
def appendSample : Circuit ((I × R) × I) :=
  [.gate (permMatrix swapEnd), .query, .gate (permMatrix swapEnd)]

private theorem append_sample_apply (O : Matrix I I ℂ) (ψ : QState (I × R)) (φ : QState I) :
    Run (TensorGate (TensorGate O (1 : Matrix R R ℂ)) (1 : Matrix I I ℂ)) appendSample
      (TensorState ψ φ) = TensorState ψ (ApplyGate O φ) := by
  let U := TensorGate (TensorGate O (1 : Matrix R R ℂ)) (1 : Matrix I I ℂ)
  let S := permMatrix (swapEnd (I := I) (R := R))
  change ApplyGate S (ApplyGate U (ApplyGate S (TensorState ψ φ))) = _
  funext p
  rcases p with ⟨⟨a,b⟩,c⟩
  rw [applyGate_permMatrix swap_end_involutive]
  change ApplyGate U (ApplyGate S (TensorState ψ φ)) ((c,b),a) = _
  have hin (x : I × R) (y : I) :
      ApplyGate S (TensorState ψ φ) (x,y) = φ x.1 * ψ (y,x.2) := by
    rw [applyGate_permMatrix swap_end_involutive]
    exact mul_comm _ _
  have hsum : ∑ z : I, O c z * (φ z * ψ (a,b)) =
      (∑ z : I, O c z * φ z) * ψ (a,b) := by
    simp_rw [← mul_assoc]
    rw [Finset.sum_mul]
  change (U *ᵥ ApplyGate S (TensorState ψ φ)) ((c,b),a) = _
  simp_rw [show ApplyGate S (TensorState ψ φ) = fun p => φ p.1.1 * ψ (p.2,p.1.2) from
    funext fun p => hin p.1 p.2]
  unfold ApplyGate
  simp only [U, Matrix.mulVec, dotProduct, tensorGate_apply, Fintype.sum_prod_type,
    TensorState]
  -- Both spectator identities contract to their fixed coordinates.
  simp [Matrix.one_apply, mul_ite, ite_mul]
  rw [hsum]
  ring

/-- Adding a fresh register to an arbitrary old program spends exactly one additional call
through the original oracle port, preserves all old output probabilities, and multiplies
them by the new fresh readout probabilities. -/
theorem append_independent_query (O : Matrix I I ℂ) (C : Circuit (I × R))
    (hC : IsUnitaryCircuit C) (ψ : QState (I × R)) (φ : QState I)
    (A : Finset (I × R)) (B : Finset I) :
    let D := liftWithSpace C ++ appendSample
    let V := TensorGate (TensorGate O (1 : Matrix R R ℂ)) (1 : Matrix I I ℂ)
    IsUnitaryCircuit D ∧ QueryCount D = QueryCount C + 1 ∧
      MeasureProb (Run V D (TensorState ψ φ)) (A ×ˢ B) =
        MeasureProb (Run (TensorGate O (1 : Matrix R R ℂ)) C ψ) A *
          MeasureProb (ApplyGate O φ) B := by
  refine ⟨(isUnitaryCircuit_append _ _).2 ⟨lift_with_space_legal C hC, ?_⟩, ?_, ?_⟩
  · simp only [appendSample, isUnitaryCircuit_gate, isUnitaryCircuit_query,
      isUnitaryCircuit_nil, and_true, and_self]
    exact permMatrix_unitary swap_end_involutive
  · rw [queryCount_append, lift_with_space_count]
    rfl
  · rw [run_append, lift_with_space_run, append_sample_apply, measureProb_tensorState_prod]


open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open scoped BigOperators

/-- A stack of independent oracle workspaces in the natural order of execution. -/
def BatchRegs (D : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => BatchRegs D n × D

/-- Finite input bases induce a finite nested batch workspace. -/
instance batchFintype (D : Type) [Fintype D] : (n : ℕ) → Fintype (BatchRegs D n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := batchFintype D n
    inferInstanceAs (Fintype (BatchRegs D n × D))

/-- Decidable equality of input bases extends to the batch workspace. -/
instance batchDecEq (D : Type) [DecidableEq D] : (n : ℕ) → DecidableEq (BatchRegs D n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI := batchDecEq D n
    inferInstanceAs (DecidableEq (BatchRegs D n × D))

/-- Reassociate the new workspace so that the original oracle port remains first. -/
def batchLayout (D : Type) (n : ℕ) :
    ((D × BatchRegs D n) × D) ≃ D × BatchRegs D (n+1) :=
  Equiv.prodAssoc D (BatchRegs D n) D

/-- A query program of the chosen batch size, using a single shared oracle port. -/
noncomputable def batchQueries (D : Type) [DecidableEq D] : (n : ℕ) → Circuit (D × BatchRegs D n)
  | 0 => []
  | n+1 => relabelCircuit (batchLayout D n) (liftWithSpace (batchQueries D n) ++ appendSample)

/-- Prepare the shared port and all independent sample inputs. -/
noncomputable def batchState {D : Type} [DecidableEq D] (idle : QState D) :
    (n : ℕ) → (Fin n → QState D) → QState (D × BatchRegs D n)
  | 0, _ => TensorState idle (Ket ())
  | n+1, inputs => relabelState (batchLayout D n)
    (TensorState (batchState idle n (inputs ∘ Fin.castSucc)) (inputs (Fin.last n)))

/-- Read the designated event in each sample register and marginalize the shared port. -/
def batchEvent {D : Type} [Fintype D] [DecidableEq D] :
    (n : ℕ) → (Fin n → Finset D) → Finset (D × BatchRegs D n)
  | 0, _ => Finset.univ
  | n+1, events => ((batchEvent n (events ∘ Fin.castSucc)) ×ˢ events (Fin.last n)).map
    (batchLayout D n).toEmbedding

omit [Fintype I] in
private theorem batch_oracle_layout (O : Matrix I I ℂ) (n : ℕ) :
    relabelGate (batchLayout I n)
      (TensorGate (TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ))
        (1 : Matrix I I ℂ)) =
      TensorGate O (1 : Matrix (BatchRegs I (n+1)) (BatchRegs I (n+1)) ℂ) := by
  ext p q
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  change BatchRegs I n × I at p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change (O i j * (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ) a c) *
      (1 : Matrix I I ℂ) b d =
    O i j * (1 : Matrix (BatchRegs I n × I) (BatchRegs I n × I) ℂ) (a,b) (c,d)
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;> simp [Matrix.one_apply,h₁,h₂]

/-- The actual batch word is legal, spends exactly one query per fresh sample, and has
the product output law for every product readout event. -/
theorem batch_queries_readout (O : Matrix I I ℂ) (idle : QState I) (hi : Normalized idle)
    (n : ℕ) (inputs : Fin n → QState I) (events : Fin n → Finset I) :
    let V := TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ)
    let C := batchQueries I n
    IsUnitaryCircuit C ∧ QueryCount C = n ∧
      MeasureProb (Run V C (batchState idle n inputs)) (batchEvent n events) =
        ∏ k, MeasureProb (ApplyGate O (inputs k)) (events k) := by
  induction n with
  | zero =>
    refine ⟨isUnitaryCircuit_nil, rfl, ?_⟩
    simp only [batchState, batchQueries, run_nil, batchEvent, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact measureProb_univ (normalized_tensorState hi (normalized_ket ()))
  | succ n ih =>
    let C := batchQueries I n
    let e := batchLayout I n
    let U := TensorGate (TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ))
      (1 : Matrix I I ℂ)
    let D := liftWithSpace C ++ appendSample
    have hOld := ih (inputs ∘ Fin.castSucc) (events ∘ Fin.castSucc)
    have hNew := append_independent_query O C hOld.1
      (batchState idle n (inputs ∘ Fin.castSucc)) (inputs (Fin.last n))
      (batchEvent n (events ∘ Fin.castSucc)) (events (Fin.last n))
    have hRel := relabelCircuit_legality_resources e D
    have hRun := (run_relabelCircuit_readout e U D
      (TensorState (batchState idle n (inputs ∘ Fin.castSucc)) (inputs (Fin.last n)))
      (batchEvent n (events ∘ Fin.castSucc) ×ˢ events (Fin.last n))).2
    rw [batch_oracle_layout O n] at hRun
    refine ⟨hRel.1.mpr hNew.1, hRel.2.1.trans (hNew.2.1.trans (by rw [hOld.2.1])), ?_⟩
    unfold batchQueries batchState batchEvent
    rw [hRun, hNew.2.2, hOld.2.2, Fin.prod_univ_castSucc]
    rfl

/-- The simultaneous finite readout of the source sampler has the independent product law,
with a single shared original oracle queried exactly once per sample. -/
theorem original_batch_sample {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (n : ℕ) (events : Fin n → Finset (Fin N)) :
    let I := Fin S × Fin (N+1)
    let idle : QState I := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
    let prepared := ApplyGate
      (TensorGate (QFTMatrix S) (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) idle
    let gather := fun k => (Finset.univ : Finset (Fin S)) ×ˢ
      (events k).map ⟨regIncl,regIncl_injective⟩
    let V := TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ)
    let C := batchQueries I n
    IsUnitaryCircuit C ∧ QueryCount C = n ∧
      MeasureProb (Run V C (batchState idle n (fun _ => prepared))) (batchEvent n gather) =
        ∏ k, ∑ y ∈ events k, (oracleDist sample hS).prob y := by
  dsimp only
  let I := Fin S × Fin (N+1)
  let idle : QState I := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
  let prepared := ApplyGate
    (TensorGate (QFTMatrix S) (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) idle
  let gather (k : Fin n) := (Finset.univ : Finset (Fin S)) ×ˢ
    (events k).map ⟨regIncl,regIncl_injective⟩
  have h := batch_queries_readout O idle (normalized_ket _) n (fun _ => prepared) gather
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp := (sample_word_law hS sample O hcompute (events k)).2.2
  simpa only [sampleWord, run_gate, run_query, run_nil] using hp

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Every exact sample record has the original iid probability, realized with exactly `n`
paid invocations of the shared distribution oracle. -/
theorem original_batch_record {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (n : ℕ) (record : Fin n → Fin N) :
    let I := Fin S × Fin (N+1)
    let idle : QState I := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
    let prepared := ApplyGate
      (TensorGate (QFTMatrix S) (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) idle
    let gather := fun k => (Finset.univ : Finset (Fin S)) ×ˢ {regIncl (record k)}
    let V := TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ)
    let C := batchQueries I n
    IsUnitaryCircuit C ∧ QueryCount C = n ∧
      MeasureProb (Run V C (batchState idle n (fun _ => prepared))) (batchEvent n gather) =
        (oracleDist sample hS).probOf record := by
  simpa only [Finset.map_singleton, Function.Embedding.coeFn_mk, Finset.sum_singleton,
    FinDist.probOf] using original_batch_sample hS sample O hcompute n (fun k => {record k})


/-- A disjoint pair of marginal events at one coordinate makes the full batch readout
events disjoint. -/
theorem batch_event_disjoint (n : ℕ) (A B : Fin n → Finset I) (k : Fin n)
    (h : Disjoint (A k) (B k)) : Disjoint (batchEvent n A) (batchEvent n B) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [batchEvent, batchEvent, Finset.disjoint_map]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨h₁',h₂'⟩ := Finset.mem_product.mp hz'
    by_cases hlast : k = Fin.last n
    · subst k
      exact Finset.disjoint_left.mp h h₂ h₂'
    · obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      exact Finset.disjoint_left.mp
        (ih (A ∘ Fin.castSucc) (B ∘ Fin.castSucc) j h) h₁ h₁'

/-- The event on the final workspace corresponding to a particular source output record. -/
def readRecord (S : ℕ) {N n : ℕ} (record : Fin n → Fin N) :
    Finset ((Fin S × Fin (N+1)) × BatchRegs (Fin S × Fin (N+1)) n) :=
  batchEvent n (fun k => (Finset.univ : Finset (Fin S)) ×ˢ {regIncl (record k)})

/-- Summing the original iid probabilities over any finite set of records gives exactly
the Born probability of accepting those records in the fixed-budget shared-port circuit. -/
theorem original_batch_events {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (n : ℕ) (records : Finset (Fin n → Fin N)) :
    let I := Fin S × Fin (N+1)
    let idle : QState I := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
    let prepared := ApplyGate
      (TensorGate (QFTMatrix S) (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)) idle
    let V := TensorGate O (1 : Matrix (BatchRegs I n) (BatchRegs I n) ℂ)
    let C := batchQueries I n
    MeasureProb (Run V C (batchState idle n (fun _ => prepared)))
      (records.biUnion (readRecord S)) = ∑ record ∈ records, (oracleDist sample hS).probOf record := by
  dsimp only
  have hd : Set.PairwiseDisjoint (↑records : Set (Fin n → Fin N)) (readRecord S) := by
    intro x _ y _ hxy
    obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by
      by_contra! h
      exact hxy (funext h)
    unfold readRecord
    apply batch_event_disjoint n _ _ k
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have he := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
    have he' := Finset.mem_singleton.mp (Finset.mem_product.mp hp').2
    exact hk (regIncl_injective (he.symm.trans he'))
  unfold MeasureProb
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro record _
  exact (original_batch_record hS sample O hcompute n record).2.2

end Qatlib.Papers.DistTesting09.AmpEstimation
