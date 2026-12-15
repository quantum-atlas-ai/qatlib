/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.FreshFallback.BitScanLedger.ClassicalOracleWitnessBounds
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Strong-law two-oracle readout

The joint state retains the ordered source sample and Boolean oracle table as environment
labels. Its squared amplitudes realize the actual law in [BostanciHaferkampNirkheZhandry2026],
Definition 7.2 and Lemma 11.2. The workspace input is fixed independently of both labels.
For a classical witness one fixes the string first and uses the input prepared from that string.
This labelled purification provides an exact reference for a compressed representation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Concepts.CompressedQuery.BosonicNorm

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QmaCompleteness.WitnessSampler
open Qatlib.Concepts.WalshMoment.Forrelation (multisetInd strongBernoulliWeight
  strongBernoulliWeight_nonneg gammaOfMultiset regXor)
open Qatlib.Concepts.FreshFallback.BitScanLedger (strongAverage strongAverage_one)
open Qatlib.Concepts.QueryWordCore.QueryMachinery (phaseOracle_unitary)

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Ordered source samples and conditional Boolean oracle tables. -/
abbrev StrongLabels (n ℓ : ℕ) := (Fin ℓ → Reg n) × (Reg n → Bool)

/-- The joint mass of a uniform source sample and a Strong conditional Boolean table. -/
def strongLabelMass (κ : ℝ) (x : StrongLabels n ℓ) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → Reg n) : ℝ)) * strongBernoulliWeight n ℓ κ x.1 x.2

/-- The fixed workspace input evolves under the two literal phase oracles for each label. -/
def strongWorkspaceRun (C : TOCircuit (ForrSpace n W)) (ψ : QState (ForrSpace n W))
    (x : StrongLabels n ℓ) : QState (ForrSpace n W) :=
  TORun (forrPhaseOracleS n (multisetInd x.1) W) (forrPhaseOracleU n x.2 W) C ψ

/-- The coherent execution with the square-root Strong weights in the source registers. -/
def strongJointRun (κ : ℝ) (C : TOCircuit (ForrSpace n W)) (ψ : QState (ForrSpace n W)) :
    QState (StrongLabels n ℓ × ForrSpace n W) :=
  fun x => (Real.sqrt (strongLabelMass κ x.1) : ℂ) * strongWorkspaceRun C ψ x.1 x.2

/-- Tracing out the classical labels gives the Strong-weighted mixture of the two-oracle
workspace density matrices, entry by entry, including off-diagonal entries. -/
theorem strongJointRun_partialTrace (κ : ℝ) (hκ : 0 ≤ κ)
    (C : TOCircuit (ForrSpace n W)) (ψ : QState (ForrSpace n W)) (a b : ForrSpace n W) :
    (∑ x : StrongLabels n ℓ, outerProduct (strongJointRun κ C ψ) (x, a) (x, b)) =
      ∑ x : StrongLabels n ℓ, (strongLabelMass κ x : ℂ) * outerProduct (strongWorkspaceRun C ψ x) a b := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmass : 0 ≤ strongLabelMass κ x :=
    mul_nonneg (by positivity) (strongBernoulliWeight_nonneg n ℓ κ hκ x.1 x.2)
  have hs : (Real.sqrt (strongLabelMass κ x) : ℂ) ^ 2 = (strongLabelMass κ x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hmass
  simp only [outerProduct_apply, strongJointRun, map_mul, Complex.conj_ofReal]
  rw [← hs]
  ring

/-- A joint output event can depend on membership in the source set as well as the measured
workspace basis state. -/
def strongJointEvent (accept : (Fin ℓ → Reg n) → ForrSpace n W → Prop)
    [∀ s a, Decidable (accept s a)] : Finset (StrongLabels n ℓ × ForrSpace n W) :=
  Finset.univ.filter fun x => accept x.1.1 x.2

/-- The joint Born probability equals the actual Strong mixture of workspace measurements. -/
theorem strongJointRun_measureProb (κ : ℝ) (hκ : 0 ≤ κ)
    (C : TOCircuit (ForrSpace n W)) (ψ : QState (ForrSpace n W))
    (accept : (Fin ℓ → Reg n) → ForrSpace n W → Prop) [∀ s a, Decidable (accept s a)] :
    MeasureProb (strongJointRun κ C ψ) (strongJointEvent accept) =
      strongAverage n ℓ κ (fun s u =>
        MeasureProb (strongWorkspaceRun C ψ (s, u)) (Finset.univ.filter (accept s))) := by
  let p := 1 / (Fintype.card (Fin ℓ → Reg n) : ℝ)
  have hterm (s : Fin ℓ → Reg n) (u : Reg n → Bool) (a : ForrSpace n W) :
      BornProb (strongJointRun κ C ψ) ((s, u), a) =
        (p * strongBernoulliWeight n ℓ κ s u) * BornProb (strongWorkspaceRun C ψ (s, u)) a := by
    have hmass : 0 ≤ strongLabelMass κ (s, u) :=
      mul_nonneg (by positivity) (strongBernoulliWeight_nonneg n ℓ κ hκ s u)
    simp only [BornProb, strongJointRun, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hmass]
    rfl
  unfold MeasureProb strongJointEvent
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold strongAverage
  change _ = p * _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : accept s a <;> simp [ha, hterm, mul_assoc]

/-- Unitary fixed gates and the two actual phase oracles preserve workspace normalization. -/
theorem strongWorkspaceRun_normalized (C : TOCircuit (ForrSpace n W)) (hC : IsUnitaryTOCircuit C)
    (ψ : QState (ForrSpace n W)) (hψ : Normalized ψ) (x : StrongLabels n ℓ) :
    Normalized (strongWorkspaceRun C ψ x) := by
  have hgate (A : Matrix (ForrSpace n W) (ForrSpace n W) ℂ)
      (hA : A ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ForrSpace n W)) (hv : Normalized v) :
      Normalized (ApplyGate A v) := by
    rw [normalized_iff_norm_toEuclidean_fromVec] at hv ⊢
    rwa [← toEuclideanCLM_applyGate, norm_toEuclideanCLM_of_mem_unitaryGroup hA]
  unfold strongWorkspaceRun
  induction C generalizing ψ with
  | nil => exact hψ
  | cons g C ih =>
    have htail : IsUnitaryTOCircuit C := fun A hA => hC A (List.mem_cons_of_mem _ hA)
    cases g with
    | gate A =>
      exact ih htail _ (hgate A (hC A List.mem_cons_self) _ hψ)
    | queryS =>
      exact ih htail _ (hgate _
        (tensorGate_unitary (phaseOracle_unitary _) (Submonoid.one_mem _)) _ hψ)
    | queryU =>
      exact ih htail _ (hgate _ (tensorGate_unitary (Submonoid.one_mem _)
        (tensorGate_unitary (phaseOracle_unitary _) (Submonoid.one_mem _))) _ hψ)

/-- A normalized independent workspace input produces a normalized labelled joint execution. -/
theorem strongJointRun_normalized (κ : ℝ) (hκ : 0 ≤ κ)
    (C : TOCircuit (ForrSpace n W)) (hC : IsUnitaryTOCircuit C)
    (ψ : QState (ForrSpace n W)) (hψ : Normalized ψ) :
    Normalized (strongJointRun (ℓ := ℓ) κ C ψ) := by
  have h := strongJointRun_measureProb (ℓ := ℓ) κ hκ C ψ (fun _ _ => True)
  have htrue : strongJointEvent (fun (_ : Fin ℓ → Reg n) (_ : ForrSpace n W) => True) =
      Finset.univ := by simp [strongJointEvent]
  rw [htrue] at h
  have hone (s : Fin ℓ → Reg n) (u : Reg n → Bool) :
      MeasureProb (strongWorkspaceRun C ψ (s, u)) (Finset.univ.filter fun _ => True) = 1 := by
    simpa using measureProb_univ (strongWorkspaceRun_normalized C hC ψ hψ (s, u))
  simp only [hone, strongAverage_one] at h
  exact h

/-- The density matrix of the joint execution has Schatten one norm equal to one. -/
theorem strongJointRun_traceNorm (κ : ℝ) (hκ : 0 ≤ κ)
    (C : TOCircuit (ForrSpace n W)) (hC : IsUnitaryTOCircuit C)
    (ψ : QState (ForrSpace n W)) (hψ : Normalized ψ) :
    (outerProduct (strongJointRun (ℓ := ℓ) κ C ψ)).traceNorm = 1 := by
  obtain ⟨hpos, htr⟩ := outerProduct_density (strongJointRun_normalized (ℓ := ℓ) κ hκ C hC ψ hψ)
  simpa [htr] using congrArg Complex.re hpos.traceNorm_eq_trace

/-- Successful samples have distinct decoded outputs, each in the source support. -/
def strongSampleAccept {v : ℕ} (output : ForrSpace n W → Fin v → Reg n)
    (s : Fin ℓ → Reg n) (a : ForrSpace n W) : Prop :=
  Function.Injective (output a) ∧ ∀ i, multisetInd s (output a i) = true

instance {v : ℕ} (output : ForrSpace n W → Fin v → Reg n) (s : Fin ℓ → Reg n)
    (a : ForrSpace n W) : Decidable (strongSampleAccept output s a) := by
  unfold strongSampleAccept
  infer_instance

/-- A word with no queries to the first oracle is independent of that oracle. -/
private theorem torun_eq_of_no_first_query {I : Type} [Fintype I] [DecidableEq I]
    (S S' U : Matrix I I ℂ) (C : TOCircuit I) (hC : TOQueryCountS C = 0) (ψ : QState I) :
    TORun S U C ψ = TORun S' U C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih =>
    cases g with
    | gate A => exact ih hC _
    | queryS => simp [TOQueryCountS] at hC
    | queryU => exact ih hC _

/-- Translation of every particle by the same string permutes the ordered samples. -/
private def translateSample (d : Reg n) : (Fin ℓ → Reg n) ≃ (Fin ℓ → Reg n) where
  toFun s := fun j x => s j x ^^ d x
  invFun s := fun j x => s j x ^^ d x
  left_inv s := by
    funext j x
    change ((s j x ^^ d x) ^^ d x) = s j x
    simp
  right_inv s := by
    funext j x
    change ((s j x ^^ d x) ^^ d x) = s j x
    simp

/-- Pair differences, and hence the conditional Strong weight, are translation invariant. -/
private theorem strongWeight_translate (κ : ℝ) (s : Fin ℓ → Reg n) (u : Reg n → Bool)
    (d : Reg n) :
    strongBernoulliWeight n ℓ κ (translateSample d s) u =
      strongBernoulliWeight n ℓ κ s u := by
  have hxor (i j : Fin ℓ) :
      regXor (translateSample d s i) (translateSample d s j) = regXor (s i) (s j) := by
    funext x
    change ((s i x ^^ d x) ^^ (s j x ^^ d x)) = (s i x ^^ s j x)
    cases s i x <;> cases s j x <;> cases d x <;> rfl
  unfold strongBernoulliWeight
  simp only [gammaOfMultiset, hxor]

/-- In the unnormalized conditional law for a fixed second oracle, each specified particle
has the same mass at each position. -/
private theorem strongParticle_mass (κ : ℝ) (u : Reg n → Bool) (j : Fin ℓ) (z : Reg n) :
    (∑ s : Fin ℓ → Reg n, if s j = z then strongBernoulliWeight n ℓ κ s u else 0) =
      (∑ s : Fin ℓ → Reg n, strongBernoulliWeight n ℓ κ s u) / Fintype.card (Reg n) := by
  let hit (y : Reg n) := ∑ s : Fin ℓ → Reg n,
    if s j = y then strongBernoulliWeight n ℓ κ s u else 0
  have hconst (y : Reg n) : hit y = hit z := by
    let d : Reg n := fun x => y x ^^ z x
    have hiff (s : Fin ℓ → Reg n) : translateSample d s j = y ↔ s j = z := by
      constructor <;> intro h <;> funext x <;> have hx := congrFun h x
      · change (s j x ^^ (y x ^^ z x)) = y x at hx
        cases hs : s j x <;> cases hy : y x <;> cases hz : z x <;>
          simp_all
      · change (s j x ^^ (y x ^^ z x)) = y x
        rw [hx]
        cases y x <;> cases z x <;> rfl
    unfold hit
    rw [← (translateSample d : (Fin ℓ → Reg n) ≃ _).sum_comp
      (fun s => if s j = y then strongBernoulliWeight n ℓ κ s u else 0)]
    exact Finset.sum_congr rfl fun s _ => by
      simp [hiff s, strongWeight_translate κ s u d]
  have htotal : (∑ y, hit y) = ∑ s : Fin ℓ → Reg n, strongBernoulliWeight n ℓ κ s u := by
    unfold hit
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [eq_comm]
  change hit z = _
  rw [← htotal, Finset.sum_congr rfl fun y _ => hconst y]
  simp [nsmul_eq_mul]

/-- For every query count, successful nonempty sampling under the actual Strong law has
probability at most the particle-to-mode ratio. This translation bound only uses one of the
guesses and holds uniformly over fixed classical witnesses and algorithms querying only `U`. -/
theorem strong_sampler_le_particle_density {v : ℕ} (i : Fin v) (κ : ℝ) (hκ : 0 ≤ κ)
    (C : TOCircuit (ForrSpace n W)) (hC : IsUnitaryTOCircuit C) (hS : TOQueryCountS C = 0)
    (ψ : QState (ForrSpace n W)) (hψ : Normalized ψ)
    (output : ForrSpace n W → Fin v → Reg n) :
    MeasureProb (strongJointRun κ C ψ) (strongJointEvent (strongSampleAccept (ℓ := ℓ) output)) ≤
      (ℓ : ℝ) / Fintype.card (Reg n) := by
  let s₀ : Fin ℓ → Reg n := fun _ _ => false
  let p (u : Reg n → Bool) (a : ForrSpace n W) := BornProb (strongWorkspaceRun C ψ (s₀, u)) a
  have hp (s : Fin ℓ → Reg n) (u : Reg n → Bool) (a : ForrSpace n W) :
      BornProb (strongWorkspaceRun C ψ (s, u)) a = p u a := by
    change BornProb (TORun _ _ C ψ) a = BornProb (TORun _ _ C ψ) a
    rw [torun_eq_of_no_first_query _ (forrPhaseOracleS n (multisetInd s₀) W) _ C hS]
  let w := strongBernoulliWeight n ℓ κ
  let invCard := 1 / (Fintype.card (Fin ℓ → Reg n) : ℝ)
  have union (s : Fin ℓ → Reg n) (a : ForrSpace n W) :
      (if strongSampleAccept output s a then (1 : ℝ) else 0) ≤
        ∑ j : Fin ℓ, if s j = output a i then (1 : ℝ) else 0 := by
    by_cases h : strongSampleAccept output s a
    · have hj := h.2 i
      simp only [multisetInd, decide_eq_true_eq] at hj
      obtain ⟨j, hj⟩ := hj
      rw [ite_eq_left h]
      have hle := Finset.single_le_sum
        (f := fun j : Fin ℓ => if s j = output a i then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_univ j)
      simpa only [ite_eq_left hj] using hle
    · simp only [ite_eq_right h]
      exact Finset.sum_nonneg fun j _ => by split <;> positivity
  have htotal : invCard * ∑ u, ∑ s, w s u = 1 := by
    rw [Finset.sum_comm]
    simpa [invCard, w, strongAverage] using strongAverage_one n ℓ κ
  rw [strongJointRun_measureProb κ hκ]
  unfold strongAverage MeasureProb
  simp only [Finset.sum_filter, hp]
  have hflat : (∑ s, ∑ u, w s u * ∑ a, if strongSampleAccept output s a then p u a else 0) =
      ∑ s, ∑ u, ∑ a, w s u * (if strongSampleAccept output s a then p u a else 0) := by
    simp only [Finset.mul_sum]
  change invCard * (∑ s, ∑ u, w s u *
    ∑ a, if strongSampleAccept output s a then p u a else 0) ≤ _
  rw [hflat]
  have hinner (u : Reg n → Bool) (a : ForrSpace n W) :
      (∑ s, w s u * (if strongSampleAccept output s a then p u a else 0)) ≤
        p u a * ((ℓ : ℝ) / Fintype.card (Reg n)) * (∑ s, w s u) := by
    calc
      _ ≤ ∑ s, p u a * ∑ j : Fin ℓ,
            (if s j = output a i then w s u else 0) := by
        apply Finset.sum_le_sum
        intro s _
        have hpa : 0 ≤ p u a := by unfold p BornProb; positivity
        have h := mul_le_mul_of_nonneg_right (union s a)
          (mul_nonneg (strongBernoulliWeight_nonneg n ℓ κ hκ s u) hpa)
        calc
          _ = (if strongSampleAccept output s a then (1 : ℝ) else 0) * (w s u * p u a) := by
            split <;> simp_all
          _ ≤ _ := h
          _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : s j = output a i
            · simp only [ite_eq_left hj, one_mul]
              exact mul_comm _ _
            · simp only [ite_eq_right hj, zero_mul, mul_zero]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [w, strongParticle_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  rw [Finset.sum_comm]
  calc
    _ ≤ invCard * ∑ u, ∑ a, p u a * ((ℓ : ℝ) / Fintype.card (Reg n)) * (∑ s, w s u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun a _ => hinner u a
    _ = _ := by
      have hnorm (u : Reg n → Bool) : ∑ a, p u a = 1 :=
        bornProb_sum_eq_one (strongWorkspaceRun_normalized C hC ψ hψ (s₀, u))
      simp only [mul_assoc, ← Finset.sum_mul, hnorm, one_mul]
      rw [← Finset.mul_sum]
      calc
        invCard * ((ℓ : ℝ) / Fintype.card (Reg n) * ∑ u, ∑ s, w s u) =
            (ℓ : ℝ) / Fintype.card (Reg n) * (invCard * ∑ u, ∑ s, w s u) := by ring
        _ = _ := by rw [htotal, mul_one]

end Qatlib.Concepts.CompressedQuery.BosonicNorm
