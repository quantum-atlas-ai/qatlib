/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
public import Qatlib.Concepts.HspRecovery.OpenSieve.NonabelianSieve
public import Qatlib.Concepts.HspRecovery.RecordExtract.NonabelianSieve

@[expose] public section

open Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.HspRecovery.SieveAlgorithm
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.HspRecovery.OpenSieve

/-! Consumers for the real `NormQ` sieve, the full cost counts, and the
non-degenerate Fourier records. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace QatlibTests.NonabelianSieveExecutionRegression

open scoped Classical BigOperators ENNReal


def slopeOracle {N : ℕ} (s : ZMod N) (p : DihedralReg N) : ZMod N :=
  if p.2 then p.1 - s else p.1

theorem slopeOracle_hides (N : ℕ) (s : ZMod N) :
    DihedralReflectionHides N (slopeOracle s) s := by
  intro ⟨a,b⟩ ⟨c,d⟩
  cases b with
  | false =>
      cases d with
      | false =>
          have h : a = c ↔ c = a := eq_comm
          simpa [slopeOracle, dihedralReflect] using h
      | true =>
          have h : a = c-s ↔ c = a+s := by
            constructor
            · intro he
              exact (eq_sub_iff_add_eq.mp he).symm
            · intro he
              exact eq_sub_iff_add_eq.mpr he.symm
          simpa [slopeOracle, dihedralReflect] using h
  | true =>
      cases d with
      | false =>
          have h : a-s = c ↔ c = a-s := eq_comm
          simpa [slopeOracle, dihedralReflect] using h
      | true =>
          have h : a-s = c-s ↔ c = a := by
            constructor
            · intro he
              have hh := congrArg (fun x : ZMod N => x+s) he
              simpa only [sub_add_cancel] using hh.symm
            · intro he
              rw [he]
          simpa [slopeOracle, dihedralReflect] using h

theorem schedule_two : Nat.ceil (Real.sqrt ((2 : ℝ)-1)) = 1 := by norm_num

theorem full_actual_bridge :
    (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT 2 1 (slopeOracle (1 : ZMod (2^2)))).map Prod.fst =
      dihedralSieveActual 2 1 (slopeOracle (1 : ZMod (2^2))) :=
  Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT_map 2 1 (slopeOracle (1 : ZMod (2^2)))

theorem full_source_costs (st : Option Bool × Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Charge)
    (h : st ∈ (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT 2 1 (slopeOracle (1 : ZMod (2^2)))).support) :
    Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.queries st.2 = 192 ∧ Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.macros st.2 ≤ 385 ∧
      Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.measurements st.2 ≤ 385 := by
  have hc := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT_costs 2 1 (slopeOracle (1 : ZMod (2^2))) st h
  norm_num at hc
  exact hc

theorem full_wrong_even_zero :
    ((Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT 2 1 (slopeOracle (1 : ZMod (2^2)))).map Prod.fst) (some false) = 0 := by
  have h := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT_wrong_zero 2 1 (ZMod (2^2)) (slopeOracle 1) 1
    (slopeOracle_hides (2^2) 1) false (by decide)
  exact h

theorem full_source_success :
    ENNReal.ofReal
      ((1 - Real.exp (-(2 : ℝ) ^ ((1 : ℝ)/3-2))) ^ (1 : ℕ) -
        (2 : ℝ) ^ (-((2 ^ (1 : ℕ) : ℕ) : ℝ))) ≤
      ((Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT 2 1 (slopeOracle (1 : ZMod (2^2)))).map Prod.fst) (some true) := by
  have hs := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT_success 2 (by omega) (ZMod (2^2)) (slopeOracle 1) 1
    (slopeOracle_hides (2^2) 1)
  have hb : decide ((1 : ZMod (2^2)).val % 2 = 1) = true := by decide
  norm_num only [Nat.cast_ofNat, show (2 : ℝ)-1 = 1 by norm_num, Real.sqrt_one,
    Nat.ceil_one, hb] at hs
  convert hs using 1; norm_num

/-! Actual extraction at a nonzero slope: the half-period sub-record is kept
and the actual Hadamard readout continues. -/

def qubit (k : ZMod 4) : NormQ :=
  ⟨dihedralQubitState 4 1 k, normalized_dihedralQubitState 4 1 k⟩

def parents : Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2 × Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2 := ((0,qubit 0),(2,qubit 2))

def extract02 : PMF (Bool × NormQ) :=
  dihedralExtraction (qubit 0).val (qubit 2).val
    (qubit 0).property (qubit 2).property

theorem extract02_fair : extract02.map Prod.fst = PMF.uniformOfFintype' Bool := by
  simpa only [extract02, qubit, one_smul] using
    (dihedralExtraction_fair 4 1 0 2 (1 : ℂ) (1 : ℂ) (by norm_num) (by norm_num))

private theorem parityReadout_unit_smul (u : ℂ) (hu : ‖u‖ = 1)
    (ψ : QState Bool) (hψ : Normalized ψ) (huψ : Normalized (u • ψ)) :
    parityReadout (u • ψ) huψ = parityReadout ψ hψ := by
  have hg : ApplyGate Hadamard (u • ψ) = u • ApplyGate Hadamard ψ := by
    simp [ApplyGate, Matrix.mulVec_smul]
  ext b
  simp only [parityReadout, bornDistribution_apply]
  rw [hg]
  simp only [BornProb, Pi.smul_apply, smul_eq_mul, norm_mul, hu, one_mul]

private theorem parityReadout_of_family (ξ ψ : QState Bool)
    (hξ : Normalized ξ) (hψ : Normalized ψ)
    (u : ℂ) (hu : ‖u‖ = 1) (he : ξ = u • ψ) :
    parityReadout ξ hξ = parityReadout ψ hψ := by
  subst ξ
  exact parityReadout_unit_smul u hu ψ hψ hξ

theorem extract02_kept_readout (q : Bool × NormQ)
    (hq : extract02 q ≠ 0) (hb : q.1 = true) :
    parityReadout q.2.val q.2.property = PMF.pure true := by
  obtain ⟨ξp, ξm, hp, hm, up, um, _hup, hum, _hep, hem, hlaw⟩ :=
    dihedralExtractionLaw 4 1 0 2
  have hmass := hlaw q.1 q.2.val q.2.property
  change extract02 q = _ at hmass
  have hξ : q.2.val = ξm := by
    by_contra hn
    have hc : ¬((q.1 = false ∧ q.2.val = ξp) ∨
        (q.1 = true ∧ q.2.val = ξm)) := by simp [hb, hn]
    rw [ite_eq_right hc] at hmass
    exact hq hmass
  have hd : (0 : ZMod 4) - 2 = 2 := by decide
  rw [hd] at hem
  have he : q.2.val = um • dihedralQubitState 4 1 2 := hξ.trans hem
  calc
    parityReadout q.2.val q.2.property =
        parityReadout (dihedralQubitState 4 1 2)
          (normalized_dihedralQubitState 4 1 2) :=
      parityReadout_of_family q.2.val _ q.2.property
        (normalized_dihedralQubitState 4 1 2) um hum he
    _ = PMF.pure true := by
      have hb1 : decide ((1 : ZMod 4).val % 2 = 1) = true := by decide
      have h := dihedralParityReadoutPure 2 (1 : ZMod 4)
      norm_num [hb1] at h
      exact h

theorem one_pair_layer :
    actualLayerAux 2 [parents] =
      extract02.bind (fun q => PMF.pure
        (if q.1 then [(2,q.2)] else ([] : List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2)))) := by
  change extract02.bind (fun q =>
      (PMF.pure ([] : List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2))).map
        (fun tail => if q.1 then ((0 : ZMod 4)-2,q.2)::tail else tail)) = _
  apply congrArg (fun k : (Bool × NormQ) → PMF (List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2)) => extract02.bind k)
  funext q
  have hd : (0 : ZMod 4)-2 = 2 := by decide
  have h :=
    (PMF.pure_map (f := fun tail : List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2) =>
      if q.1 then ((0 : ZMod 4)-2,q.2)::tail else tail) (a := []))
  rw [hd] at h
  exact h

theorem one_pair_label_law :
    (actualLayerAux 2 [parents]).map (List.map Prod.fst) =
      (PMF.uniformOfFintype' Bool).map
        (fun b => if b then [(2 : ZMod 4)] else []) := by
  rw [one_pair_layer, PMF.map_bind]
  have hk (q : Bool × NormQ) :
      (PMF.pure (if q.1 then [(2,q.2)] else ([] : List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2)))).map
          (List.map Prod.fst) =
        PMF.pure (if q.1 then [(2 : ZMod 4)] else []) := by
    rw [PMF.pure_map]
    cases hb : q.1 <;> rfl
  simp_rw [hk]
  change extract02.map (fun q => if q.1 then [(2 : ZMod 4)] else []) = _
  calc
    extract02.map (fun q => if q.1 then [(2 : ZMod 4)] else []) =
        (extract02.map Prod.fst).map
          (fun b => if b then [(2 : ZMod 4)] else []) :=
      (PMF.map_comp (p := extract02) (f := Prod.fst)
        (g := fun b => if b then [(2 : ZMod 4)] else [])).symm
    _ = _ := by rw [extract02_fair]

def onePairReadout : PMF (Option Bool) :=
  (actualLayerAux 2 [parents]).bind (actualReadout 2)

theorem onePairReadout_kernel :
    onePairReadout = extract02.bind
      (fun q => if q.1 then (parityReadout q.2.val q.2.property).map some
        else PMF.pure none) := by
  rw [onePairReadout, one_pair_layer, PMF.bind_bind]
  apply congrArg (fun k : (Bool × NormQ) → PMF (Option Bool) => extract02.bind k)
  funext q
  rw [PMF.pure_bind]
  cases hb : q.1 with
  | false => simp [actualReadout]; rfl
  | true => simp [actualReadout]

private theorem bind_on_support_congr {α β : Type*}
    (p : PMF α) (f g : α → PMF β)
    (h : ∀ a, p a ≠ 0 → f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp only [ha, zero_mul]
  · rw [h a ha]

theorem onePairReadout_law :
    onePairReadout = (PMF.uniformOfFintype' Bool).map
      (fun b => if b then some true else none) := by
  rw [onePairReadout_kernel]
  calc
    extract02.bind (fun q => if q.1 then
        (parityReadout q.2.val q.2.property).map some else PMF.pure none) =
        extract02.bind (fun q => PMF.pure (if q.1 then some true else none)) := by
      apply bind_on_support_congr
      intro q hq
      cases hb : q.1 with
      | false => rfl
      | true =>
          rw [extract02_kept_readout q hq hb]
          change (PMF.pure true).map some = PMF.pure (some true)
          exact PMF.pure_map (f := some) (a := true)
    _ = (extract02.map Prod.fst).bind
        (fun b => PMF.pure (if b then some true else none)) :=
      (PMF.bind_map extract02 Prod.fst
        (fun b => PMF.pure (if b then some true else none))).symm
    _ = _ := by rw [extract02_fair]; rfl

theorem onePairReadout_masses :
    onePairReadout (some true) = 1/2 ∧
      onePairReadout none = 1/2 ∧ onePairReadout (some false) = 0 := by
  simp only [onePairReadout_law]
  norm_num [PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    PMF.uniformOfFintype'_apply]

def onePairT : PMF (Option Bool × Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Charge) :=
  Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.writerBind (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.layerAuxT 2 [parents]) (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.readT 2)

theorem onePairT_forget : onePairT.map Prod.fst = onePairReadout := by
  rw [onePairT, Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.writerBind_map, Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.layerAuxT_map, onePairReadout]
  apply congrArg (fun k : List (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Record 2) → PMF (Option Bool) =>
    (actualLayerAux 2 [parents]).bind k)
  funext L
  exact Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.readT_map 2 L

theorem onePairT_costs (st : Option Bool × Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Charge)
    (h : st ∈ onePairT.support) :
    st.2.fresh = 0 ∧ st.2.pairs = 1 ∧ st.2.reads ≤ 1 := by
  unfold onePairT at h
  obtain ⟨x,hx,y,hy,he⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.writerBind_support _ _ _ h
  subst st
  obtain ⟨_hlen,hR,hE,hB⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.layerAuxT_inv 2 [parents] x hx
  obtain ⟨hR',hE',hB'⟩ := Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.readT_inv 2 x.1 y hy
  dsimp only [Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.serial]
  simp only [List.length_singleton] at hE
  refine ⟨?_,?_,?_⟩ <;> omega

/-! The positive failure probability at `m = 0`, guarding against reading the
ideal hit lower bound of 1 as a conclusion about the actual execution. -/

theorem zero_layer_failure :
    dihedralSieveActual 1 0 (slopeOracle (1 : ZMod 2)) none =
      ENNReal.ofReal ((2 : ℝ)^(-24 : ℝ)) := by
  rw [dihedralSieveBridge 1 0 (ZMod 2) (slopeOracle 1) 1 (slopeOracle_hides 2 1)]
  exact Qatlib.Concepts.HspRecovery.RecordExtract.sieveRun_one_none 1

theorem zero_layer_failure_pos :
    0 < dihedralSieveActual 1 0 (slopeOracle (1 : ZMod 2)) none := by
  rw [zero_layer_failure]
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)


theorem full_prepared_costs (st : Option Bool × Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.Charge)
    (h : st ∈ (Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.runT 2 1 (slopeOracle (1 : ZMod (2^2)))).support) :
    Resources.circuitQueries 2 (ZMod (2^2)) st.2 = 192 ∧
      Resources.circuitGates 2 (ZMod (2^2)) st.2 ≤ 961 ∧
      Qatlib.Concepts.HspRecovery.OpenSieve.PhysicalTrace.measurements st.2 ≤ 385 := by
  have hc := Resources.circuitCosts 2 1 (slopeOracle (1 : ZMod (2^2))) st h
  norm_num at hc
  exact hc

def pairThree : FourierEncoding.PairFreq 3 := ⟨1, by decide⟩
def pairFour : FourierEncoding.PairFreq 4 := ⟨1, by decide⟩

example (k : ZMod 1) : k = -k := FourierEncoding.self_one k
example (k : ZMod 2) : k = -k := FourierEncoding.self_two k
example : (∑ L : FourierEncoding.Label 3, (FourierEncoding.dim L)^2) = 6 :=
  FourierEncoding.dimensionCount
example : FourierEncoding.decode ((-pairThree.1), true) =
    ⟨.inr pairThree, ((1 : Fin 2), boolEquivFin2 true)⟩ :=
  FourierEncoding.decode_negative pairThree true
example (a : ZMod 3) (b t : Bool) :
    representationFourier (-pairThree.1,b) (a,t) =
      (Real.sqrt (3 : ℝ) : ℂ)⁻¹ * MatrixBlocks.pairBlock pairThree.1 a t true b :=
  MatrixBlocks.kernel_pair_negative pairThree a b t
example :
    RowTransport.rowDensity (slopeOracle (1 : ZMod 4)) (-pairFour.1) =
      ((1/(4 : ℝ) : ℝ) : ℂ) • outerProduct (dihedralQubitState 4 1 pairFour.1) :=
  RowTransport.pair_negative_density (slopeOracle 1) 1
    (slopeOracle_hides 4 1) pairFour

example (f : DihedralReg 3 → ZMod 3) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (AddOracle f) Preparation.freshReadbackCircuit Preparation.zeroInput =
      dihedralRecordJoint 3 f := Preparation.freshReadbackCircuit_run f

example : FiniteFourierTransport := nonabelian_sieve_transport_and_extraction.1
example : RepresentationRecordTransport := nonabelian_sieve_transport_and_extraction.2.1
example : ExplicitExtractionLaw := nonabelian_sieve_transport_and_extraction.2.2.1
example : ActualSieveConsumer := nonabelian_sieve_transport_and_extraction.2.2.2

example (s : ZMod 4) :
    Qatlib.Concepts.HspRecovery.RecordExtract.dimFixed (Irreps.pairIrrep pairFour) s = 1 :=
  FixedSubspace.pair_dimFixed pairFour s

example (s : ZMod 4) :
    LabelEvent.labelEventMass (slopeOracle s) (.inr pairFour) =
      Qatlib.Concepts.HspRecovery.RecordExtract.repLabelMass (Irreps.pairIrrep pairFour) s :=
  LabelEvent.labelEventMass_eq_repLabelMass (slopeOracle s) s (slopeOracle_hides 4 s) (.inr pairFour)

end QatlibTests.NonabelianSieveExecutionRegression
