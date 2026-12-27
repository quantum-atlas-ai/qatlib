/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.FactorialTaylor.FactorialTaylorSimulation
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.ResetDiscardSegmentationCorrectedSimu
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.TimeDependent.TimeDependentSegmentSplitSimu
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary
public import Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedGrid

@[expose] public section

/-!
# Amplify and discard the complete time-ordered grid

For each segment of [BerryEtAl2015Taylor], Eq. (28), prepare all time tuples
and summand tuples. A pair of cancelling terms adjusts the coefficient sum
to two. The SELECT operation applies the phased product with the latest
sample on the left. Each amplified step starts in a clean ancillary basis
state and traces out the entire ancilla after amplification.

## Main statements

* `workspace_encoding` gives an exact scale-two encoding of `orderedSegment`.
* `simulation_error` bounds the final trace-norm error relative to the exact
  time-ordered evolution for a bounded differentiable Hermitian field.
* `evolution_error` applies the same result directly to time-dependent
  coefficients and unitaries with a uniform bound on the total weight.

These bounds concern the input and output density matrices. They do not
assign elementary gate or query costs to loading and sorting the labels.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], pp. 2–4, Eqs. (9)–(16) and (26)–(28).
-/

noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound
open Qatlib.Concepts.CoherentSim.TimeDependent
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedGrid

namespace Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedDiscard

variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]
  {M K : ℕ}

/-- Length, sampled times and ordered summand labels in the discrete Dyson series. -/
abbrev Word (J : Type) (M K : ℕ) :=
  Σ k : Fin (K + 1), (Fin k.val → Fin M) × (Fin k.val → J)

/-- Prepare, select and unprepare the exact words in Eq. (28). The two
additional labels select opposite identities with the same weight.
The input ancilla is `Sum.inr false`. -/
def workspace (w : Fin M → J → ℝ) (V : Fin M → J → Matrix I I ℂ) (τ : ℝ) (K : ℕ) :
    Matrix ((Word J M K ⊕ Bool) × I) ((Word J M K ⊕ Bool) × I) ℂ :=
  let β := fun i : Word J M K => termWeight w τ i.2.1 i.2.2
  let U := fun i : Word J M K => termOperator V i.2.1 i.2.2
  let p := Sum.elim β fun _ : Bool => (2 - ∑ i, β i) / 2
  let A := Sum.elim U fun b : Bool => if b then -1 else 1
  LCUWorkspace A (nonnegativePrepare (fun i => Real.sqrt (p i / 2)) (.inr false))

private theorem balanced (β : J → ℝ) (U : J → Matrix I I ℂ)
    (hp : ∀ j, 0 ≤ β j) (hu : ∀ j, U j ∈ unitaryGroup I ℂ) (hs : ∑ j, β j ≤ 2) :
    let p := Sum.elim β fun _ : Bool => (2 - ∑ i, β i) / 2
    let A := Sum.elim U fun b : Bool => if b then -1 else 1
    let W := LCUWorkspace A (nonnegativePrepare (fun i => Real.sqrt (p i / 2)) (.inr false))
    IsBlockEncoding W (.inr false) (∑ i, (β i : ℂ) • U i) 2 := by
  intro p A W
  have nn : ∀ i, 0 ≤ p i := by
    rintro (i | _)
    · exact hp i
    · exact div_nonneg (sub_nonneg.mpr hs) (by norm_num)
  have norm : ∑ i, (Real.sqrt (p i / 2)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (div_nonneg (nn _) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [← Finset.sum_div, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [p, Sum.elim_inl, Sum.elim_inr]
    ring
  have u : ∀ i, A i ∈ unitaryGroup I ℂ := by
    rintro (i | b)
    · exact hu i
    · cases b <;> simp [A, Matrix.mem_unitaryGroup_iff]
  have corr : ∑ i, p i • A i = ∑ i, (β i : ℂ) • U i := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [A, p, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
      smul_neg, neg_add_cancel, add_zero]
    exact Finset.sum_congr rfl fun i _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [← corr]
  exact lcu_isBlockEncoding_of_isScaledPrepare A u nn
    ⟨nonnegativePrepare_unitary _ _ (fun _ => Real.sqrt_nonneg _) norm, by norm_num,
      nonnegativePrepare_mulVec_ket _ _ (fun _ => Real.sqrt_nonneg _)⟩

/-- The initialized workspace corner equals one half of the full ordered
polynomial, including all repeated time labels. -/
theorem workspace_encoding (H : ℝ → Matrix I I ℂ) (w : Fin M → J → ℝ)
    (V : Fin M → J → Matrix I I ℂ) {τ : ℝ} (K : ℕ) (ht : 0 ≤ τ) (hM : 0 < M)
    (hw : ∀ j l, 0 ≤ w j l) (hV : ∀ j l, V j l ∈ unitaryGroup I ℂ)
    (hH : ∀ j : Fin M, H (τ * j.val / M) = ∑ l, (w j l : ℂ) • V j l)
    (hs : ((∑ j, ∑ l, w j l) / M) * τ ≤ Real.log 2) :
    IsBlockEncoding (workspace w V τ K) (.inr false) (orderedSegment H τ M K) 2 := by
  let β := fun i : Word J M K => termWeight w τ i.2.1 i.2.2
  let U := fun i : Word J M K => termOperator V i.2.1 i.2.2
  obtain ⟨ok, hsum, _, _, _, hi⟩ := segment_unitary_sum H w V K ht hM hw hV hH
  have mass : ∑ i, β i ≤ 2 := by
    simpa only [β, Word, Finset.sum_range, Fintype.sum_sigma, Fintype.sum_prod_type] using hi hs
  have mat : orderedSegment H τ M K = ∑ i, (β i : ℂ) • U i := by
    simpa only [β, U, Word, Finset.sum_range, Fintype.sum_sigma, Fintype.sum_prod_type] using hsum
  rw [mat]
  exact balanced β U (fun i => (ok _ i.2.1 i.2.2).1) (fun i => (ok _ i.2.1 i.2.2).2) mass

-- A scale-two encoding of an approximate unitary is enough. In particular
-- the matrix P itself need not be unitary.
private theorem amplified_error {A : Type} [Fintype A] [DecidableEq A]
    {W : Matrix (A × I) (A × I) ℂ} {z : A} {P U : Matrix I I ℂ} {δ : ℝ}
    (enc : IsBlockEncoding W z P 2) (hu : U ∈ unitaryGroup I ℂ)
    (ht : ‖P - U‖ ≤ δ) (hd : δ ≤ 1)
    (ρ : Matrix I I ℂ) (hp : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (ResetDiscardStepCorrected W z ρ - U * ρ * Uᴴ).traceNorm ≤ 124 * δ := by
  have h := resetDiscardSegmentation A I W z P U 2 δ 0 1 enc hu ht
    (by norm_num) (by norm_num) (by norm_num) ρ hp htr
  have pos := (norm_nonneg _).trans ht
  have aux : 15 + 12 * δ + 4 * δ ^ 2 ≤ 31 := by
    nlinarith [pow_le_one₀ pos hd (n := 2)]
  norm_num [Function.iterate_one] at h
  exact h.trans (by linarith [mul_le_mul_of_nonneg_right aux pos])

private theorem shifted_evolution (H : ℝ → Matrix I I ℂ) (a τ : ℝ) :
    orderedEvolution (fun u => Complex.I • H (a + u)) 0 τ =
      orderedEvolution (fun u => Complex.I • H u) a (a + τ) := by
  unfold orderedEvolution
  apply tsum_congr
  intro n
  induction n generalizing τ with
  | zero => rfl
  | succ n ih =>
    simp only [orderedDysonTerm, ih]
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left
      (a := 0) (b := τ)
      (fun u => -(Complex.I • H u * orderedDysonTerm (fun s => Complex.I • H s) a n u)) a

private theorem reverse_prod (U : List (Matrix I I ℂ)) :
    composeUnitaryList U = U.reverse.prod := by
  induction U with
  | nil => rfl
  | cons x xs ih => simp [composeUnitaryList, ih]

private theorem local_derivative (H : ℝ → Matrix I I ℂ) {a t τ L : ℝ}
    (hL : 0 ≤ L) (hd : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hl : ∀ u ∈ Set.Icc 0 t, ‖derivWithin H (Set.Icc 0 t) u‖ ≤ L)
    (hmap : ∀ u ∈ Set.Icc 0 τ, a + u ∈ Set.Icc 0 t) :
    let F := fun u => H (a + u)
    DifferentiableOn ℝ F (Set.Icc 0 τ) ∧
      ∀ u ∈ Set.Icc 0 τ, ‖derivWithin F (Set.Icc 0 τ) u‖ ≤ L := by
  intro F
  have d (u) (hu : u ∈ Set.Icc 0 τ) :
      HasDerivWithinAt F (derivWithin H (Set.Icc 0 t) (a + u)) (Set.Icc 0 τ) u := by
    have ha : HasDerivWithinAt (fun s => a + s) 1 (Set.Icc 0 τ) u :=
      ((hasDerivAt_id u).const_add a).hasDerivWithinAt
    have h := (hd _ (hmap u hu)).hasDerivWithinAt.scomp u ha (fun v hv => hmap v hv)
    simpa only [one_smul, Function.comp_def] using h
  refine ⟨fun u hu => (d u hu).differentiableWithinAt, ?_⟩
  intro u hu
  by_cases h : UniqueDiffWithinAt ℝ (Set.Icc 0 τ) u
  · rw [(d u hu).derivWithin h]
    exact hl _ (hmap u hu)
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt h, norm_zero]
    exact hL

private theorem preserves (steps : List (SegmentStep I)) (ρ : Matrix I I ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let σ := applyChannelList (steps.map SegmentStep.channel) ρ
    σ.PosSemidef ∧ σ.trace = 1 := by
  induction steps generalizing ρ with
  | nil => exact ⟨hp, ht⟩
  | cons s l ih =>
    obtain ⟨hp', ht'⟩ := s.preserves_density ρ hp ht
    exact ih _ hp' ht'

variable {r : ℕ}

/-- Execute sampled segment workspaces in chronological order, with a clean
ancilla for every segment. `ResetDiscardStepCorrected` amplifies the encoding
and returns the unconditional reduced system state. -/
def simulate (w : Fin r → Fin M → J → ℝ)
    (V : Fin r → Fin M → J → Matrix I I ℂ) (τ : ℝ) (K : ℕ) :
    Matrix I I ℂ → Matrix I I ℂ :=
  applyChannelList (List.ofFn fun i =>
    ResetDiscardStepCorrected (workspace (w i) (V i) τ K) (.inr false))

private theorem compose (w : Fin r → Fin M → J → ℝ)
    (V : Fin r → Fin M → J → Matrix I I ℂ) (τ : ℝ) (K : ℕ)
    (P U : Fin r → Matrix I I ℂ) {δ : ℝ}
    (enc : ∀ i, IsBlockEncoding (workspace (w i) (V i) τ K) (.inr false) (P i) 2)
    (hu : ∀ i, U i ∈ unitaryGroup I ℂ)
    (hp : ∀ i, ‖P i - U i‖ ≤ δ) (hd : δ ≤ 1)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let σ := simulate w V τ K ρ
    let B := (List.ofFn U).reverse.prod
    σ.PosSemidef ∧ σ.trace = 1 ∧ (σ - B * ρ * Bᴴ).traceNorm ≤ r * (124 * δ) := by
  intro σ B
  let step (i : Fin r) : SegmentStep I :=
    { channel := ResetDiscardStepCorrected (workspace (w i) (V i) τ K) (.inr false)
      target := U i
      err := 124 * δ
      target_unitary := hu i
      preserves_density := resetDiscardStepCorrected_density _ _ (enc i).1
      step_error := amplified_error (enc i) (hu i) (hp i) hd }
  have density := preserves (List.ofFn step) ρ hρ htr
  rw [List.map_ofFn] at density
  refine ⟨density.1, density.2, ?_⟩
  have bound := traceNorm_heterogeneous_stepList_le (List.ofFn step) hρ htr
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn, reverse_prod] at bound
  refine bound.trans_eq ?_
  change (List.ofFn fun _ : Fin r => 124 * δ).sum = _
  rw [List.ofFn_const, List.sum_replicate, nsmul_eq_mul]

private theorem shifted_bound (H F : ℝ → Matrix I I ℂ) {a t τ Λ L δ : ℝ}
    (ht : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hs : Λ * τ ≤ Real.log 2)
    (hb : ∀ u ∈ Set.Icc 0 t, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hd : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hl : ∀ u ∈ Set.Icc 0 t, ‖derivWithin H (Set.Icc 0 t) u‖ ≤ L)
    (agree : ∀ u ∈ Set.Icc 0 t, F u = H u)
    (hmap : ∀ u ∈ Set.Icc 0 τ, a + u ∈ Set.Icc 0 t) :
    let M := ⌈(2 * Λ ^ 2 + L) * τ ^ 2 / (δ / 2)⌉₊ + 1
    let K := factorialTaylorCutoff (Nat.clog 2 ⌈4 / δ⌉₊)
    ‖orderedSegment (fun u => H (a + u)) τ M K -
      orderedEvolution (fun u => Complex.I • F u) a (a + τ)‖ ≤ δ := by
  intro M K
  have cut : 4 / δ ≤ ((K + 1).factorial : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le_pow_clog (by norm_num : 1 < 2) ⌈4 / δ⌉₊).trans
      (factorial_taylor_native_cutoff_and_rate.1 _).1
  obtain ⟨hd', hl'⟩ := local_derivative H hL hd hl hmap
  have h := (segment_accuracy (fun u => H (a + u)) K ht hΛ hL hδ hs cut
    (fun u hu => hb _ (hmap u hu)) hd' hl').2.2
  have same := orderedEvolution_congr_on_segment
    (fun u => Complex.I • H (a + u)) (fun u => Complex.I • F (a + u)) ht
    (fun u hu => by rw [agree _ (hmap u hu)])
  rw [same, shifted_evolution] at h
  exact h

private theorem within_segment {t : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (i : Fin r) (u : ℝ) (hu : u ∈ Set.Icc 0 (t / r)) :
    (i.val : ℝ) * t / r + u ∈ Set.Icc 0 t := by
  refine ⟨add_nonneg (by positivity) hu.1, ?_⟩
  have h : (i.val : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
  apply (add_le_add_right hu.2 _).trans
  rw [← add_div, div_le_iff₀ (by positivity : 0 < (r : ℝ))]
  linarith [mul_le_mul_of_nonneg_right h ht]

private theorem segment_count (Λ t : ℝ) :
    let r := max 1 ⌈Λ * t / Real.log 2⌉₊
    0 < r ∧ Λ * (t / r) ≤ Real.log 2 := by
  intro r
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ceil : Λ * t / Real.log 2 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨hr, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (r : ℝ)), mul_comm (Real.log 2)]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp ceil

/-- The actual time-dependent simulation in the finite LCU model of
[BerryEtAl2015Taylor]. Let `Λ` bound the operator norm and `L` bound the
derivative norm on `[0,t]`. At each sampled time supply an exact nonnegative
linear combination of unitaries. Their identities and weights may vary
between samples. Each segment requires its duration times its average
sampled coefficient mass to be at most `log 2`. A uniform coefficient mass
bound of `Λ` suffices.

The formula fixes the segment count `r`, polynomial tolerance `δ`, grid size
`M` and degree `K` before the inputs to SELECT are supplied. The output is
positive of trace one, with trace-norm error at most `ε` relative to the
time-ordered evolution of `H`. Both the polynomial error and the effect of
amplification and discard are included in the bound. -/
theorem simulation_error (H : ℝ → Matrix I I ℂ) {t Λ L ε : ℝ}
    (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (he : 0 < ε)
    (hb : ∀ u ∈ Set.Icc 0 t, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hd : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hl : ∀ u ∈ Set.Icc 0 t, ‖derivWithin H (Set.Icc 0 t) u‖ ≤ L) :
    let r := max 1 ⌈Λ * t / Real.log 2⌉₊
    let τ := t / r
    let δ := min 1 (ε / (124 * r))
    let M := ⌈(2 * Λ ^ 2 + L) * τ ^ 2 / (δ / 2)⌉₊ + 1
    let K := factorialTaylorCutoff (Nat.clog 2 ⌈4 / δ⌉₊)
    let U := orderedEvolution (fun u => Complex.I • H u) 0 t
    ∀ (w : Fin r → Fin M → J → ℝ) (V : Fin r → Fin M → J → Matrix I I ℂ),
      (∀ i j l, 0 ≤ w i j l) →
      (∀ i j l, V i j l ∈ unitaryGroup I ℂ) →
      (∀ (i : Fin r) (j : Fin M),
        H (i.val * t / r + τ * j.val / M) = ∑ l, (w i j l : ℂ) • V i j l) →
      (∀ i, ((∑ j, ∑ l, w i j l) / M) * τ ≤ Real.log 2) →
      ∀ ρ : Matrix I I ℂ, ρ.PosSemidef → ρ.trace = 1 →
        let σ := simulate w V τ K ρ
        σ.PosSemidef ∧ σ.trace = 1 ∧ (σ - U * ρ * Uᴴ).traceNorm ≤ ε := by
  intro r τ δ M K U w V hw hV hH hs ρ hρ htr σ
  obtain ⟨hr, small⟩ := segment_count Λ t
  change 0 < r at hr
  have ht' : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg _)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hM : 0 < M := Nat.succ_pos _
  have budget : (r : ℝ) * (124 * δ) ≤ ε := by
    have h : δ ≤ ε / (124 * r) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < (124 : ℝ) * r)).mp h]
  -- Extend the field by its endpoint values to apply the exact evolution split.
  let F := fun u => H (Set.projIcc 0 t ht u)
  have cont : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hd.continuousOn).comp continuous_projIcc
  have herm (u) : (F u).IsHermitian := (hb _ (Set.projIcc 0 t ht u).property).1
  have agree : ∀ u ∈ Set.Icc 0 t, F u = H u := by
    intro u hu
    simp [F, Set.projIcc_of_mem ht hu]
  let a := fun i : Fin r => (i.val : ℝ) * t / r
  let P := fun i => orderedSegment (fun u => H (a i + u)) τ M K
  let B := fun i => orderedEvolution (fun u => Complex.I • F u) (a i)
    (((i.val + 1 : ℕ) : ℝ) * t / r)
  have full : U = (List.ofFn B).reverse.prod := by
    have eq := orderedEvolution_congr_on_segment
      (fun u => Complex.I • H u) (fun u => Complex.I • F u) ht
      (fun u hu => by rw [agree u hu])
    exact eq.trans (timeDependentSegmentSplit I F t r cont ht hr)
  have enc (i) : IsBlockEncoding (workspace (w i) (V i) τ K) (.inr false) (P i) 2 :=
    workspace_encoding (fun u => H (a i + u)) (w i) (V i) K ht' hM (hw i) (hV i) (hH i) (hs i)
  have unit (i) : B i ∈ unitaryGroup I ℂ := ordered_evolution_hermitian_unitary I F cont herm _ _
  have close (i) : ‖P i - B i‖ ≤ δ := by
    have last : ((i.val + 1 : ℕ) : ℝ) * t / r = a i + τ := by
      unfold a τ
      push_cast
      ring
    unfold B
    rw [last]
    exact shifted_bound H F ht' hΛ hL hδ small hb hd hl agree (within_segment ht hr i)
  obtain ⟨hp, htσ, herr⟩ := compose w V τ K P B enc unit close (min_le_left _ _) ρ hρ htr
  rw [full]
  exact ⟨hp, htσ, herr.trans budget⟩

/-- Evaluate the sampled simulation from time-dependent coefficients and
unitaries. The duration `t`, uniform coefficient mass bound `Λ`, derivative
bound `L` and tolerance `ε` determine every sampling and cutoff parameter. -/
def evolve (w : ℝ → J → ℝ) (V : ℝ → J → Matrix I I ℂ) (t Λ L ε : ℝ) :
    Matrix I I ℂ → Matrix I I ℂ :=
  let r := max 1 ⌈Λ * t / Real.log 2⌉₊
  let τ := t / r
  let δ := min 1 (ε / (124 * r))
  let M := ⌈(2 * Λ ^ 2 + L) * τ ^ 2 / (δ / 2)⌉₊ + 1
  let K := factorialTaylorCutoff (Nat.clog 2 ⌈4 / δ⌉₊)
  let sample := fun (i : Fin r) (j : Fin M) => i.val * t / r + τ * j.val / M
  simulate (fun i j => w (sample i j)) (fun i j => V (sample i j)) τ K

/-- A uniform bound on the coefficient mass of the time-dependent decomposition
supplies both the operator norm and the normalization budgets. The target
evolution and the derivative bound refer to the same field `H`. -/
theorem evolution_error (H : ℝ → Matrix I I ℂ) (w : ℝ → J → ℝ)
    (V : ℝ → J → Matrix I I ℂ) {t Λ L ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε)
    (hw : ∀ u ∈ Set.Icc 0 t, ∀ j, 0 ≤ w u j)
    (hV : ∀ u ∈ Set.Icc 0 t, ∀ j, V u j ∈ unitaryGroup I ℂ)
    (hH : ∀ u ∈ Set.Icc 0 t, H u = ∑ j, (w u j : ℂ) • V u j)
    (hs : ∀ u ∈ Set.Icc 0 t, ∑ j, w u j ≤ Λ)
    (hh : ∀ u ∈ Set.Icc 0 t, (H u).IsHermitian)
    (hd : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hl : ∀ u ∈ Set.Icc 0 t, ‖derivWithin H (Set.Icc 0 t) u‖ ≤ L)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let σ := evolve w V t Λ L ε ρ
    let U := orderedEvolution (fun u => Complex.I • H u) 0 t
    σ.PosSemidef ∧ σ.trace = 1 ∧ (σ - U * ρ * Uᴴ).traceNorm ≤ ε := by
  have bound (u) (hu : u ∈ Set.Icc 0 t) : ‖H u‖ ≤ Λ := by
    rw [hH u hu]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hs u hu))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw u hu j)]
    exact mul_le_of_le_one_right (hw u hu j) (l2_norm_unitary_le_one (hV u hu j))
  have hΛ := (norm_nonneg _).trans (bound 0 ⟨le_rfl, ht⟩)
  have hL := (norm_nonneg _).trans (hl 0 ⟨le_rfl, ht⟩)
  let r := max 1 ⌈Λ * t / Real.log 2⌉₊
  let τ := t / r
  let δ := min 1 (ε / (124 * r))
  let M := ⌈(2 * Λ ^ 2 + L) * τ ^ 2 / (δ / 2)⌉₊ + 1
  let sample := fun (i : Fin r) (j : Fin M) => i.val * t / r + τ * j.val / M
  obtain ⟨hr, small⟩ := segment_count Λ t
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg _)
  have hM : 0 < M := Nat.succ_pos _
  have mem (i j) : sample i j ∈ Set.Icc 0 t := by
    apply within_segment ht hr i
    refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) hτ
  refine simulation_error H ht hΛ hL he (fun u hu => ⟨hh u hu, bound u hu⟩) hd hl
    (fun i j => w (sample i j)) (fun i j => V (sample i j))
    (fun i j => hw _ (mem i j)) (fun i j => hV _ (mem i j))
    (fun i j => hH _ (mem i j)) (fun i => ?_) ρ hρ htr
  have avg : (∑ j, ∑ l, w (sample i j) l) / M ≤ Λ := by
    rw [div_le_iff₀ (by positivity : 0 < (M : ℝ))]
    simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hs _ (mem i j))
  exact (mul_le_mul_of_nonneg_right avg hτ).trans small

end Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedDiscard
