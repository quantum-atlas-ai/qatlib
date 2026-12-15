/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction

@[expose] public section

/-!
# Finite-dimensional history-state readout after identity padding

The readout in [AharonovEtAl2007Adiabatic], Lemma 3.10, applies to any
finite computational basis and any injective choice of clock labels. A
normalized history is equally weighted on its labels. Tracing out the
clock gives the mixture of the prefix-state densities. If the final state
has been repeated by padding, only the preceding clock times contribute
to the error. A separate preparation error contracts under partial trace.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceNorm_rankOne_eq traceNorm_weighted_sum_le)
open Qatlib.Concepts.ReferenceError.DensityToRaw (traceRight_hermitian_trace_contraction)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The normalized amplitude factor of each of the `M+1` history slices. -/
private def finiteHistoryScale (M : ℕ) : ℝ := (Real.sqrt ((M : ℝ) + 1))⁻¹

/-- Each history slice has its prefix amplitudes divided by the square root of `M+1`. -/
def finiteHistory {I C : Type} [DecidableEq C] {M : ℕ} (clock : Fin (M + 1) ↪ C)
    (states : Fin (M + 1) → Vector I) : Vector (I × C) :=
  fun p => ((Real.sqrt ((M : ℝ) + 1))⁻¹ : ℝ) •
    ∑ j : Fin (M + 1), if clock j = p.2 then states j p.1 else 0

/-- The amplitude factor squared is the uniform weight of a clock label. -/
private theorem finite_history_scale_sq (M : ℕ) :
    finiteHistoryScale M * finiteHistoryScale M = 1 / ((M : ℝ) + 1) := by
  unfold finiteHistoryScale
  rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (M : ℝ) + 1), one_div]

/-- Each occupied clock label selects its own slice. -/
private theorem finite_history_entry {I C : Type} [DecidableEq C] {M : ℕ}
    (clock : Fin (M + 1) ↪ C) (states : Fin (M + 1) → Vector I) (x : I) (t : Fin (M + 1)) :
    finiteHistory clock states (x, clock t) = (finiteHistoryScale M : ℂ) * states t x := by
  unfold finiteHistory
  rw [Finset.sum_eq_single t]
  · simp [finiteHistoryScale, Complex.real_smul]
  · intro j _ hj
    have hne : clock j ≠ clock t := fun he => hj (clock.injective he)
    simp [hne]
  · simp

/-- No amplitude is assigned to a clock configuration outside the chosen labels. -/
private theorem finite_history_off_clock {I C : Type} [DecidableEq C] {M : ℕ}
    (clock : Fin (M + 1) ↪ C) (states : Fin (M + 1) → Vector I) (x : I) (q : C)
    (hq : ¬ ∃ t, clock t = q) : finiteHistory clock states (x, q) = 0 := by
  have hne (t : Fin (M + 1)) : clock t ≠ q := fun he => hq ⟨t, he⟩
  simp [finiteHistory, hne]

/-- A sum supported on injected clock labels can be written as a sum over times. -/
private theorem sum_finite_clock_support {C R : Type} [Fintype C] [DecidableEq C]
    [AddCommMonoid R] {M : ℕ} (clock : Fin (M + 1) ↪ C) (g : C → R)
    (hzero : ∀ q, (¬ ∃ t, clock t = q) → g q = 0) :
    ∑ q, g q = ∑ t : Fin (M + 1), g (clock t) := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (fun _ _ _ _ h => clock.injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  exact hzero q (fun ⟨t, ht⟩ => hq (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩))

/-- The history of normalized finite-dimensional prefix states is normalized. -/
theorem finite_history_normalized {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    {M : ℕ} (clock : Fin (M + 1) ↪ C) (states : Fin (M + 1) → Vector I)
    (hnorm : ∀ t, IsNormalized (states t)) : IsNormalized (finiteHistory clock states) := by
  unfold IsNormalized normSq
  rw [Fintype.sum_prod_type]
  have hclock (x : I) : (∑ q : C, Complex.normSq (finiteHistory clock states (x, q))) =
      ∑ t : Fin (M + 1), Complex.normSq (finiteHistory clock states (x, clock t)) := by
    apply sum_finite_clock_support clock
    intro q hq
    rw [finite_history_off_clock clock states x q hq]
    simp
  simp_rw [hclock]
  simp only [finite_history_entry]
  rw [Finset.sum_comm]
  have hs (t : Fin (M + 1)) :
      (∑ x, Complex.normSq ((finiteHistoryScale M : ℂ) * states t x)) =
        1 / ((M : ℝ) + 1) := by
    simp only [Complex.normSq_mul, ← Finset.mul_sum]
    rw [show ∑ x, Complex.normSq (states t x) = 1 from hnorm t, mul_one,
      Complex.normSq_ofReal, finite_history_scale_sq]
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_one_div_cancel (by positivity)

/-- Discarding the clock gives the uniform mixture of the prefix-state densities. -/
theorem finite_history_partial_trace {I C : Type} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] {M : ℕ} (clock : Fin (M + 1) ↪ C)
    (states : Fin (M + 1) → Vector I) :
    partialTrace (ketDensity (finiteHistory clock states)) =
      ((1 / ((M : ℝ) + 1) : ℝ) : ℂ) • ∑ t : Fin (M + 1), ketDensity (states t) := by
  ext x y
  unfold partialTrace
  rw [sum_finite_clock_support clock]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hw : (finiteHistoryScale M : ℂ) * (finiteHistoryScale M : ℂ) =
        ((1 / ((M : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, finite_history_scale_sq]
    simp only [ketDensity, finite_history_entry, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hw]
    ring
  · intro q hq
    rw [ketDensity, finite_history_off_clock clock states x q hq, zero_mul]

open scoped ComplexOrder in
/-- The density of a finite vector is Hermitian. -/
private theorem finite_ket_density_hermitian {I : Type} [Fintype I] (u : Vector I) :
    (ketDensity u).IsHermitian := (Matrix.posSemidef_vecMulVec_self_star u).isHermitian

/-- A normalized vector has a ket density of trace norm one. -/
private theorem finite_ket_density_norm {I : Type} [Fintype I] [DecidableEq I]
    (u : Vector I) (hu : IsNormalized u) : (ketDensity u).traceNorm = 1 := by
  change (Matrix.vecMulVec u (star u)).traceNorm = 1
  rw [traceNorm_rankOne_eq]
  unfold IsNormalized normSq at hu
  rw [hu, mul_one, Real.sqrt_one]

/-- The norm of the difference of two pure-state densities is at most twice the vector distance. -/
private theorem finite_pure_trace_le_l2 {I : Type} [Fintype I] [DecidableEq I]
    (u v : Vector I) (hu : IsNormalized u) (hv : IsNormalized v) :
    (ketDensity u - ketDensity v).traceNorm ≤ 2 * l2Dist u v := by
  have hsplit : ketDensity u - ketDensity v =
      Matrix.vecMulVec (u - v) (star u) + Matrix.vecMulVec v (star (u - v)) := by
    ext x y
    simp only [Matrix.sub_apply, ketDensity, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.star_apply, star_sub]
    ring
  unfold IsNormalized normSq at hu hv
  rw [hsplit]
  apply (Matrix.traceNorm_add_le _ _).trans
  rw [traceNorm_rankOne_eq, traceNorm_rankOne_eq, hu, hv, mul_one, one_mul]
  unfold l2Dist normSq
  linarith

/-- The paper-model distance is half the singular-value trace norm on a Hermitian difference. -/
private theorem finite_state_distance_eq {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (h : (A - B).IsHermitian) :
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance A B h =
      (1 / 2 : ℝ) * (A - B).traceNorm := by
  unfold Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues h]
  congr 1
  exact (Fintype.sum_equiv (eigIdx I) _ _ (fun _ => rfl)).symm

/-- At most `L` clock labels precede the original final time. -/
private theorem finite_early_clock_count (L M : ℕ) :
    (Finset.univ.filter (fun i : Fin (M + 1) => i.val < L)).card ≤ L := by
  let S := Finset.univ.filter (fun i : Fin (M + 1) => i.val < L)
  have hsubset : S.image Fin.val ⊆ Finset.range L := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range L).card := Finset.card_le_card hsubset
    _ = L := Finset.card_range _

/-- The clock mixture of a padded history differs from the final density by at most
`2L/(M+1)` in trace norm. -/
private theorem finite_padded_mixture_bound {I C : Type} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] {L M : ℕ} (clock : Fin (M + 1) ↪ C)
    (states : Fin (M + 1) → Vector I) (final : Vector I)
    (hnorm : ∀ t, IsNormalized (states t)) (hfinal : IsNormalized final)
    (hpad : ∀ t, L ≤ t.val → states t = final) :
    (partialTrace (ketDensity (finiteHistory clock states)) - ketDensity final).traceNorm ≤
      2 * ((L : ℝ) / ((M : ℝ) + 1)) := by
  let D := ketDensity final
  let w : ℝ := 1 / ((M : ℝ) + 1)
  let E (i : Fin (M + 1)) := ketDensity (states i) - D
  have hw : 0 ≤ w := by positivity
  have hsumD : (∑ _ : Fin (M + 1), (w : ℂ) • D) = D := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, w]
    push_cast
    field_simp
  have he : partialTrace (ketDensity (finiteHistory clock states)) - D = ∑ i, (w : ℂ) • E i := by
    rw [finite_history_partial_trace, Finset.smul_sum]
    simp only [E, smul_sub, Finset.sum_sub_distrib, hsumD]
    rfl
  have hbound (i : Fin (M + 1)) : (E i).traceNorm ≤ if i.val < L then 2 else 0 := by
    by_cases hi : i.val < L
    · rw [ite_eq_left hi]
      dsimp only [E]
      rw [sub_eq_add_neg]
      apply (Matrix.traceNorm_add_le _ _).trans
      rw [Matrix.traceNorm_neg, finite_ket_density_norm _ (hnorm i), finite_ket_density_norm _ hfinal]
      norm_num
    · rw [ite_eq_right hi]
      dsimp only [E, D]
      rw [hpad i (Nat.le_of_not_gt hi), sub_self, Matrix.traceNorm_zero]
  rw [he]
  calc
    _ ≤ ∑ i, w * (E i).traceNorm := traceNorm_weighted_sum_le _ (fun _ => hw) E
    _ ≤ ∑ i : Fin (M + 1), w * (if i.val < L then 2 else 0) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) hw)
    _ = w * (2 * ((Finset.univ.filter (fun i : Fin (M + 1) => i.val < L)).card : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ)]
    _ ≤ w * (2 * (L : ℝ)) := by gcongr; exact_mod_cast finite_early_clock_count L M
    _ = _ := by simp [w, div_eq_mul_inv]; ring

/-- The Lemma 3.10 readout in an arbitrary finite basis. Preparation within vector distance
`ε/2` of the padded history gives final trace-distance error at most `ε` after one clock trace. -/
theorem finite_padded_history_readout {I C : Type} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] {L M : ℕ} (clock : Fin (M + 1) ↪ C)
    (states : Fin (M + 1) → Vector I) (final : Vector I) (u : Vector (I × C))
    (hnorm : ∀ t, IsNormalized (states t)) (hfinal : IsNormalized final) (hu : IsNormalized u)
    (hpad : ∀ t, L ≤ t.val → states t = final) (ε : ℝ)
    (hsize : 2 * ((L : ℝ) / ((M : ℝ) + 1)) ≤ ε)
    (hclose : l2Dist u (finiteHistory clock states) ≤ ε / 2) :
    StateClose (partialTrace (ketDensity u)) final ε := by
  let η := finiteHistory clock states
  let R := partialTrace (ketDensity u)
  let S := partialTrace (ketDensity η)
  let D := ketDensity final
  have hprep := finite_pure_trace_le_l2 u η hu (finite_history_normalized clock states hnorm)
  have hpad' := finite_padded_mixture_bound clock states final hnorm hfinal hpad
  have hH := (finite_ket_density_hermitian u).sub (finite_ket_density_hermitian η)
  have hcon := traceRight_hermitian_trace_contraction (ketDensity u - ketDensity η) hH
  have he : R - S = Matrix.traceRight (ketDensity u - ketDensity η) := by
    ext x y
    change (∑ q : C, ketDensity u (x,q) (y,q)) -
      (∑ q : C, ketDensity η (x,q) (y,q)) =
      ∑ q : C, (ketDensity u (x,q) (y,q) - ketDensity η (x,q) (y,q))
    rw [Finset.sum_sub_distrib]
  rw [← he] at hcon
  have hadd := Matrix.traceNorm_add_le (R - S) (S - D)
  rw [show (R - S) + (S - D) = R - D by abel] at hadd
  have hRD : (R - D).IsHermitian := (finite_ket_density_hermitian u).traceRight.sub
    (finite_ket_density_hermitian final)
  refine ⟨hRD, ?_⟩
  rw [finite_state_distance_eq]
  change (1 / 2 : ℝ) * (R - D).traceNorm ≤ ε
  change (S - D).traceNorm ≤ 2 * ((L : ℝ) / ((M : ℝ) + 1)) at hpad'
  change l2Dist u η ≤ ε / 2 at hclose
  linarith

/-- Apply the first `t` gates of a word from a fixed admissible gate family. -/
def finitePrefixState {I G : Type} [Fintype I] (U : G → Matrix I I ℂ) (gates : ℕ → G)
    (input : Vector I) : ℕ → Vector I
  | 0 => input
  | t + 1 => U (gates t) *ᵥ finitePrefixState U gates input t

/-- Keep the original gates and use the designated identity gate from the original end onward. -/
def padFiniteWord {G : Type} (identity : G) (gates : ℕ → G) (L : ℕ) : ℕ → G :=
  fun t => if t < L then gates t else identity

/-- A unitary gate word preserves the normalization of its prefix states. -/
private theorem finite_prefix_normalized {I G : Type} [Fintype I] [DecidableEq I]
    (U : G → Matrix I I ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup I ℂ)
    (gates : ℕ → G) (input : Vector I) (hin : IsNormalized input) (t : ℕ) :
    IsNormalized (finitePrefixState U gates input t) := by
  induction t with
  | zero => exact hin
  | succ t ih =>
    have h := (Matrix.mem_unitaryGroup_iff').mp (hU (gates t))
    rw [Matrix.star_eq_conjTranspose] at h
    unfold IsNormalized at ih ⊢
    rw [finitePrefixState, normSq_isometry _ h, ih]

/-- Inserting identity gates after the original end preserves every later computational state. -/
theorem finite_prefix_with_padding {I G : Type} [Fintype I] [DecidableEq I]
    (U : G → Matrix I I ℂ) (identity : G) (hid : U identity = 1)
    (gates : ℕ → G) (input : Vector I) (L t : ℕ) :
    finitePrefixState U (padFiniteWord identity gates L) input t = finitePrefixState U gates input (min t L) := by
  induction t with
  | zero =>
    rw [min_eq_left (Nat.zero_le L)]
    rfl
  | succ t ih =>
    rw [finitePrefixState, ih]
    by_cases ht : t < L
    · rw [min_eq_left ht.le, min_eq_left (by omega : t + 1 ≤ L), finitePrefixState]
      simp only [padFiniteWord, ite_eq_left ht]
    · have hL : L ≤ t := Nat.le_of_not_gt ht
      rw [min_eq_right hL, min_eq_right (by omega : L ≤ t + 1)]
      simp only [padFiniteWord, ite_eq_right ht, hid, Matrix.one_mulVec]

/-- In the range `0 < ε ≤ 2`, rounding `2L/ε` yields a clock length at least `L`. -/
theorem finite_padding_length_ge (L : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    L ≤ ⌈2 * (L : ℝ) / ε⌉₊ := by
  have hle : (L : ℝ) ≤ 2 * (L : ℝ) / ε := by
    apply (le_div_iff₀ hε).2
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg L)
  exact_mod_cast hle.trans (Nat.le_ceil (2 * (L : ℝ) / ε))

/-- The paper's premise for a fixed family of admissible gates and clock bases. The same
finite-basis computation witness carries its given locality, runtime, and pure output. -/
def FiniteHistorySimulator {I G : Type} [Fintype I] [DecidableEq I]
    (C : ℕ → Type) [∀ M, Fintype (C M)] [∀ M, DecidableEq (C M)]
    (clock : ∀ M, Fin (M + 1) ↪ C M) (U : G → Matrix I I ℂ) (input : Vector I)
    (k : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ (M : ℕ) (gates : ℕ → G) (δ : ℝ), 0 < δ →
    ∃ (A : AdiabaticComputation (I × C M)) (T : ℝ) (u : Vector (I × C M)),
      A.locality = k ∧ 0 < T ∧ T ≤ f M δ ∧ A.output = ketDensity u ∧ IsNormalized u ∧
        l2Dist u (finiteHistory (clock M) (fun t => finitePrefixState U gates input t.val)) ≤ δ

/-- Lemma 3.10 for any finite computational basis and gate family containing an identity gate.
The final simulator uses the very same computation as the one supplied for the padded word. -/
theorem finite_history_amplifies_final_simulation {I G : Type} [Fintype I] [DecidableEq I]
    (C : ℕ → Type) [∀ M, Fintype (C M)] [∀ M, DecidableEq (C M)]
    (clock : ∀ M, Fin (M + 1) ↪ C M) (U : G → Matrix I I ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup I ℂ) (identity : G) (hid : U identity = 1)
    (input : Vector I) (hin : IsNormalized input) (k : ℕ) (f : ℕ → ℝ → ℝ)
    (prepare : FiniteHistorySimulator C clock U input k f)
    (L : ℕ) (gates : ℕ → G) (ε : ℝ) (hε : 0 < ε) :
    let M := ⌈2 * (L : ℝ) / ε⌉₊
    ∃ (A : AdiabaticComputation (I × C M)) (T : ℝ),
      A.locality = k ∧ 0 < T ∧ T ≤ f M (ε / 2) ∧
        StateClose (partialTrace A.output) (finitePrefixState U gates input L) ε := by
  let M := ⌈2 * (L : ℝ) / ε⌉₊
  let padded := padFiniteWord identity gates L
  let states := fun t : Fin (M + 1) => finitePrefixState U padded input t.val
  let final := finitePrefixState U gates input L
  obtain ⟨A, T, u, hk, hT, hcost, hout, hun, hclose⟩ := prepare M padded (ε / 2) (by positivity)
  refine ⟨A, T, hk, hT, hcost, ?_⟩
  rw [hout]
  have hpad (t : Fin (M + 1)) (ht : L ≤ t.val) : states t = final := by
    dsimp only [states, final, padded]
    rw [finite_prefix_with_padding U identity hid, min_eq_right ht]
  have hsize : 2 * ((L : ℝ) / ((M : ℝ) + 1)) ≤ ε := by
    have hm : 2 * (L : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hε).mp hm
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  exact finite_padded_history_readout (clock M) states final u
    (fun t => finite_prefix_normalized U hU padded input hin t.val)
    (finite_prefix_normalized U hU gates input hin L) hun hpad ε hsize hclose

/-- Basis configurations of `n` particles with local dimension `d`. -/
abbrev QuditBasis (n d : ℕ) := Fin n → Fin d

/-- The unary clock uses the first two levels of each of `M` particles of any dimension `d ≥ 2`. -/
def quditClockLabels (d M : ℕ) (hd : 2 ≤ d) : Fin (M + 1) ↪ QuditBasis M d where
  toFun t i := if i.val < t.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
  inj' := by
    intro a b he
    apply Fin.ext
    by_contra hab
    have different (i j : Fin (M + 1)) (hij : i.val < j.val)
        (h : (fun q : Fin M => if q.val < i.val then (⟨1, by omega⟩ : Fin d) else ⟨0, by omega⟩) =
             (fun q : Fin M => if q.val < j.val then (⟨1, by omega⟩ : Fin d) else ⟨0, by omega⟩)) : False := by
      let q : Fin M := ⟨i.val, by omega⟩
      have hq := congrArg Fin.val (congrFun h q)
      simp [q, hij] at hq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact different a b hlt he
    · exact different b a hgt he.symm

/-- Lemma 3.10 with `n+M` particles of local dimension `d ≥ 2`, and `M` unary clock particles.
The input and admissible gates are those of the chosen realization on the computational particles. -/
theorem qudit_history_amplifies_final_simulation {G : Type} (n d : ℕ) (hd : 2 ≤ d)
    (U : G → Matrix (QuditBasis n d) (QuditBasis n d) ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (QuditBasis n d) ℂ) (identity : G) (hid : U identity = 1)
    (input : Vector (QuditBasis n d)) (hin : IsNormalized input) (k : ℕ) (f : ℕ → ℝ → ℝ)
    (prepare : FiniteHistorySimulator (fun m => QuditBasis m d) (fun m => quditClockLabels d m hd)
      U input k f)
    (L : ℕ) (gates : ℕ → G) (ε : ℝ) (hε : 0 < ε) :
    let M := ⌈2 * (L : ℝ) / ε⌉₊
    ∃ (A : AdiabaticComputation (QuditBasis n d × QuditBasis M d)) (T : ℝ),
      A.locality = k ∧ 0 < T ∧ T ≤ f M (ε / 2) ∧
        StateClose (partialTrace A.output) (finitePrefixState U gates input L) ε :=
  finite_history_amplifies_final_simulation (fun m => QuditBasis m d) (fun m => quditClockLabels d m hd)
    U hU identity hid input hin k f prepare L gates ε hε

end Qatlib.Papers.AdiabEquiv04.MainResults
