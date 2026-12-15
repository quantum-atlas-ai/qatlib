/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Qatlib.Papers.AdiabEquiv04.MainResults.Composition.HistoryAmplification
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Concepts.Circuit.Words.CircuitLang.WireReg
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

@[expose] public section

/-!
# Unary-clock readout of a circuit history state

For the history state of [AharonovEtAl2007Adiabatic], Eq. (1) and §3.1.3,
the clock has one equally weighted outcome for each of the (L+1) circuit
prefixes, including the empty prefix. Conditioning on a clock outcome recovers
the corresponding circuit state. Lemma 3.10 uses identity padding to obtain
the final state with small trace-distance error after discarding the clock.
The readout bound separates this padding error from the given preparation error.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.CircuitLang.WireReg (reidxUnitary reidx_apply)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceNorm_rankOne_eq traceNorm_weighted_sum_le)
open Qatlib.Concepts.ReferenceError.DensityToRaw (traceRight_hermitian_trace_contraction)
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_apply tensorGate_unitary)
open Qatlib.Papers.AdiabEquiv04.MainResults.Composition
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open scoped BigOperators

namespace Qatlib.Papers.AdiabEquiv04.MainResults

private abbrev OtherWires {n : ℕ} (g : TwoQubitGate n) :=
  {k : Fin n // k ≠ g.i ∧ k ≠ g.j}

/-- Separate the two gate wires from the other wires. -/
private def splitWires {n : ℕ} (g : TwoQubitGate n) :
    CompBasis n ≃ (Fin 2 × Fin 2) × (OtherWires g → Fin 2) where
  toFun x := ((x g.i, x g.j), fun k => x k.val)
  invFun y k :=
    if hi : k = g.i then y.1.1
    else if hj : k = g.j then y.1.2
    else y.2 ⟨k, hi, hj⟩
  left_inv x := by
    funext k
    by_cases hi : k = g.i
    · simp [hi]
    · by_cases hj : k = g.j
      · simp [hj, Ne.symm g.hij]
      · simp [hi, hj]
  right_inv y := by
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [Ne.symm g.hij]
    · funext k
      simp [k.property.1, k.property.2]

/-- The circuit's actual full-register gate is unitary. -/
theorem gate_matrix_unitary {n : ℕ} (g : TwoQubitGate n) :
    gateMatrix g ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  let e := splitWires g
  let I : Matrix (OtherWires g → Fin 2) (OtherWires g → Fin 2) ℂ := 1
  have hembed : gateMatrix g = Matrix.reindex e.symm e.symm (TensorGate g.W I) := by
    ext x y
    have hs : (e x).2 = (e y).2 ↔ ∀ k : Fin n, k ≠ g.i → k ≠ g.j → x k = y k := by
      constructor
      · intro heq k hi hj
        exact congrFun heq ⟨k, hi, hj⟩
      · intro h
        funext k
        exact h k.val k.property.1 k.property.2
    rw [reidx_apply, Equiv.symm_symm, tensorGate_apply]
    change (if ∀ k : Fin n, k ≠ g.i → k ≠ g.j → x k = y k then
      g.W (x g.i, x g.j) (y g.i, y g.j) else 0) =
        g.W (x g.i, x g.j) (y g.i, y g.j) * I (e x).2 (e y).2
    dsimp only [I]
    rw [Matrix.one_apply]
    by_cases heq : (e x).2 = (e y).2
    · rw [ite_eq_left (hs.mp heq), ite_eq_left heq, mul_one]
    · have hforall : ¬ ∀ k : Fin n, k ≠ g.i → k ≠ g.j → x k = y k :=
        fun h => heq (hs.mpr h)
      rw [ite_eq_right hforall, ite_eq_right heq, mul_zero]
  rw [hembed]
  exact reidxUnitary e.symm (tensorGate_unitary g.unitary (one_mem _))

/-- Each product of a finite prefix of the source gate sequence is unitary. -/
theorem prefix_unitary {n : ℕ} (gates : GateSeq n) (ℓ : ℕ) :
    prefixU gates ℓ ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  have fold_unitary (indices : List (Fin ℓ)) (M : Matrix (CompBasis n) (CompBasis n) ℂ)
      (hM : M ∈ Matrix.unitaryGroup (CompBasis n) ℂ) :
      indices.foldl (fun A i => gateMatrix (gates i) * A) M ∈
        Matrix.unitaryGroup (CompBasis n) ℂ := by
    induction indices generalizing M with
    | nil => exact hM
    | cons i indices ih => exact ih _ (mul_mem (gate_matrix_unitary (gates i)) hM)
  exact fold_unitary _ _ (one_mem _)

/-- A circuit prefix applied to the all-zero computational basis vector is normalized. -/
theorem prefix_state_normalized {n : ℕ} (gates : GateSeq n) (ℓ : ℕ) :
    IsNormalized (alpha gates ℓ) := by
  have h := (Matrix.mem_unitaryGroup_iff').mp (prefix_unitary gates ℓ)
  rw [Matrix.star_eq_conjTranspose] at h
  unfold IsNormalized alpha
  rw [normSq_isometry _ h]
  simp [normSq, zeroBasis]

/-- Distinct times in an (L)-qubit unary clock have distinct configurations. -/
theorem legal_clock_injective (L : ℕ) :
    Function.Injective (fun ℓ : Fin (L + 1) => legalClock L (ℓ : ℕ)) := by
  intro a b h
  apply Fin.ext
  by_contra hab
  have different (u v : Fin (L + 1)) (huv : u.val < v.val)
      (heq : legalClock L u.val = legalClock L v.val) : False := by
    let k : Fin L := ⟨u.val, by omega⟩
    have hk := congrFun heq k
    simp [legalClock, k, huv] at hk
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact different a b hlt h
  · exact different b a hgt h.symm

/-- A sum supported on legal clock configurations can be indexed by times. -/
private theorem sum_clock_support (L : ℕ) {R : Type*} [AddCommMonoid R]
    (f : ClockBasis L → R)
    (hzero : ∀ c, (¬ ∃ ℓ : Fin (L + 1), legalClock L ℓ = c) → f c = 0) :
    ∑ c, f c = ∑ ℓ : Fin (L + 1), f (legalClock L ℓ) := by
  classical
  let e : Fin (L + 1) → ClockBasis L := fun ℓ => legalClock L ℓ
  change ∑ c, f c = ∑ ℓ, f (e ℓ)
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (fun _ _ _ _ h => legal_clock_injective L h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  exact hzero c (fun ⟨ℓ, hℓ⟩ => hc (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, hℓ⟩))

/-- The computational amplitudes at a fixed clock configuration. -/
def clockSlice {n L : ℕ} (ψ : Vector (TotalBasis n L)) (c : ClockBasis L) :
    Vector (CompBasis n) := fun x => ψ (x, c)

/-- The probability of reading a specified clock configuration in a normalized pure state. -/
def clockProb {n L : ℕ} (ψ : Vector (TotalBasis n L)) (c : ClockBasis L) : ℝ :=
  normSq (clockSlice ψ c)

/-- The normalized computational vector conditioned on a clock outcome of positive probability. -/
def clockOutput {n L : ℕ} (ψ : Vector (TotalBasis n L)) (c : ClockBasis L) :
    Vector (CompBasis n) :=
  ((Real.sqrt (clockProb ψ c))⁻¹ : ℂ) • clockSlice ψ c

/-- At clock time (ℓ), the history amplitude is the corresponding circuit prefix amplitude
divided by `√(L+1)`. -/
theorem history_clock_slice {n L : ℕ} (gates : GateSeq n) (ℓ : Fin (L + 1)) :
    clockSlice (historyState (L := L) gates) (legalClock L ℓ) =
      ((Real.sqrt ((L : ℝ) + 1))⁻¹ : ℂ) • alpha gates ℓ := by
  funext x
  simp only [clockSlice, historyState, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, gamma,
    (legal_clock_injective L).eq_iff]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ ℓ)]

/-- Illegal clock configurations have zero amplitude in the circuit history state. -/
theorem history_illegal_clock_zero {n L : ℕ} (gates : GateSeq n) (c : ClockBasis L)
    (hc : ¬ ∃ ℓ : Fin (L + 1), legalClock L ℓ = c) :
    clockSlice (historyState (L := L) gates) c = 0 := by
  have hne (ℓ : Fin (L + 1)) : c ≠ legalClock L ℓ :=
    fun heq => hc ⟨ℓ, heq.symm⟩
  funext x
  simp [clockSlice, historyState, gamma, hne]

/-- Each legal unary clock configuration has probability `1 / (L+1)` in the exact history state. -/
theorem history_clock_prob {n L : ℕ} (gates : GateSeq n) (ℓ : Fin (L + 1)) :
    clockProb (historyState (L := L) gates) (legalClock L ℓ) = 1 / ((L : ℝ) + 1) := by
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hscale : Complex.normSq (((Real.sqrt ((L : ℝ) + 1))⁻¹ : ℝ) : ℂ) =
      1 / ((L : ℝ) + 1) := by
    rw [Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt hpos.le, one_div]
  have hnorm := prefix_state_normalized gates ℓ
  unfold IsNormalized normSq at hnorm
  unfold clockProb
  rw [history_clock_slice]
  simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum, hnorm,
    mul_one, ← Complex.ofReal_inv, hscale]

/-- The sum of all clock probabilities is the squared norm of the joint state. -/
private theorem sum_clock_prob {n L : ℕ} (ψ : Vector (TotalBasis n L)) :
    ∑ c : ClockBasis L, clockProb ψ c = normSq ψ := by
  simp only [clockProb, normSq, clockSlice]
  exact (Fintype.sum_prod_type_right
    (fun p : TotalBasis n L => Complex.normSq (ψ p))).symm

/-- The actual circuit history state in Eq. (1) is normalized. -/
theorem history_state_normalized {n L : ℕ} (gates : GateSeq n) :
    IsNormalized (historyState (L := L) gates) := by
  unfold IsNormalized
  rw [← sum_clock_prob, sum_clock_support L]
  · simp only [history_clock_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · intro c hc
    simp [clockProb, history_illegal_clock_zero gates c hc, normSq]

/-- Conditioning on a legal clock outcome recovers the corresponding circuit prefix state. -/
theorem history_clock_output {n L : ℕ} (gates : GateSeq n) (ℓ : Fin (L + 1)) :
    clockOutput (historyState (L := L) gates) (legalClock L ℓ) = alpha gates ℓ := by
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  have hs : Real.sqrt ((L : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  unfold clockOutput
  rw [history_clock_prob, history_clock_slice, one_div, Real.sqrt_inv]
  simp only [← Complex.ofReal_inv, inv_inv, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hs, Complex.ofReal_one, one_smul]

/-- The last clock outcome has probability `1 / (L+1)`, and its conditional output is the final
state of the source gate sequence. -/
theorem history_final_readout {n L : ℕ} (gates : GateSeq n) :
    clockProb (historyState (L := L) gates) (legalClock L L) = 1 / ((L : ℝ) + 1) ∧
      clockOutput (historyState (L := L) gates) (legalClock L L) = alpha gates L :=
  ⟨history_clock_prob gates (Fin.last L), history_clock_output gates (Fin.last L)⟩

/-- Tracing out the unary clock gives the equally weighted mixture of all (L+1)
circuit prefix density matrices. -/
theorem history_partial_trace {n L : ℕ} (gates : GateSeq n) :
    partialTrace (ketDensity (historyState (L := L) gates)) =
      ((1 / ((L : ℝ) + 1) : ℝ) : ℂ) •
        ∑ ℓ : Fin (L + 1), ketDensity (alpha gates ℓ) := by
  ext x y
  unfold partialTrace
  rw [sum_clock_support L]
  · let a : ℝ := (Real.sqrt ((L : ℝ) + 1))⁻¹
    have hpos : 0 < (L : ℝ) + 1 := by positivity
    have ha : (a : ℂ) * (a : ℂ) = ((1 / ((L : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [a]
      rw [← pow_two, inv_pow, Real.sq_sqrt hpos.le, one_div]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    have hslice (z : CompBasis n) :
        historyState (L := L) gates (z, legalClock L ℓ) = (a : ℂ) * alpha gates ℓ z :=
      by simpa only [clockSlice, Pi.smul_apply, smul_eq_mul, a, Complex.ofReal_inv]
        using congrFun (history_clock_slice gates ℓ) z
    simp only [ketDensity, hslice, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← ha]
    ring
  · intro c hc
    have hz : historyState (L := L) gates (x, c) = 0 :=
      congrFun (history_illegal_clock_zero gates c hc) x
    simp [ketDensity, hz]

/-- Keep the first `L` gates and use an identity on the indicated two wires thereafter. -/
def padGates {n : ℕ} (gates : GateSeq n) (L : ℕ) : GateSeq n :=
  fun t => if t < L then gates t else { gates t with W := 1, unitary := one_mem _ }

/-- A two-wire identity lifts to the full-register identity. -/
private theorem padded_gate_matrix {n : ℕ} (gates : GateSeq n) (L t : ℕ) (ht : L ≤ t) :
    gateMatrix (padGates gates L t) = 1 := by
  ext x y
  simp only [padGates, ite_eq_right (not_lt.mpr ht), gateMatrix, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [ite_eq_right hxy]
    split
    next hother =>
      rw [ite_eq_right]
      rintro ⟨hi, hj⟩
      apply hxy
      funext k
      by_cases hki : k = (gates t).i
      · simpa only [hki] using hi
      · by_cases hkj : k = (gates t).j
        · simpa only [hkj] using hj
        · exact hother k hki hkj
    next => rfl

/-- The next gate left-multiplies the existing circuit prefix. -/
theorem prefix_succ {n : ℕ} (gates : GateSeq n) (t : ℕ) :
    prefixU gates (t + 1) = gateMatrix (gates t) * prefixU gates t := by
  change ((List.finRange (t + 1)).flatMap (fun i => [i.val])).foldl
      (fun M i => gateMatrix (gates i) * M) 1 =
    gateMatrix (gates t) * ((List.finRange t).flatMap (fun i => [i.val])).foldl
      (fun M i => gateMatrix (gates i) * M) 1
  simp only [← List.map_eq_flatMap, List.finRange_succ_last, List.map_append,
    List.foldl_append, List.foldl_map, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, Fin.val_castSucc, Fin.val_last]

/-- Identity-padded prefixes agree with the original prefixes, capped at the source length. -/
theorem padded_prefix_state {n : ℕ} (gates : GateSeq n) (L t : ℕ) :
    alpha (padGates gates L) t = alpha gates (min t L) := by
  suffices hprefix : prefixU (padGates gates L) t = prefixU gates (min t L) by
    simp only [alpha, hprefix]
  induction t with
  | zero =>
    rw [min_eq_left (Nat.zero_le L)]
    rfl
  | succ t ih =>
    rw [prefix_succ, ih]
    by_cases ht : t < L
    · rw [min_eq_left ht.le, min_eq_left (by omega : t + 1 ≤ L), prefix_succ]
      simp only [padGates, ite_eq_left ht]
    · have hL : L ≤ t := Nat.le_of_not_gt ht
      rw [padded_gate_matrix gates L t hL, min_eq_right hL,
        min_eq_right (by omega : L ≤ t + 1), one_mul]

open scoped ComplexOrder in
/-- A ket density matrix is a rank-one Hermitian matrix. -/
private theorem ket_density_hermitian {I : Type} [Fintype I] (u : I → ℂ) :
    (ketDensity u).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star u).isHermitian

/-- A normalized ket density has trace norm one. -/
private theorem norm_ket_density {I : Type} [Fintype I] [DecidableEq I]
    (u : I → ℂ) (hu : IsNormalized u) : (ketDensity u).traceNorm = 1 := by
  change (Matrix.vecMulVec u (star u)).traceNorm = 1
  rw [traceNorm_rankOne_eq]
  unfold IsNormalized normSq at hu
  rw [hu, mul_one, Real.sqrt_one]

/-- The trace norm of the difference of two normalized pure states is bounded by twice
their Euclidean distance. -/
private theorem pure_trace_le_l2 {I : Type} [Fintype I] [DecidableEq I]
    (u v : I → ℂ) (hu : IsNormalized u) (hv : IsNormalized v) :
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

/-- The trace distance defined by the source model agrees with half the matrix trace norm. -/
private theorem state_distance_eq {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (h : (A - B).IsHermitian) :
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance A B h =
      (1 / 2 : ℝ) * (A - B).traceNorm := by
  unfold Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues h]
  congr 1
  exact (Fintype.sum_equiv (eigIdx I) _ _ (fun _ => rfl)).symm

/-- At most `L` clock times precede the end of the source gate sequence. -/
private theorem early_clock_count_le (L M : ℕ) :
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

/-- Tracing out the clock from an exact history with identity padding gives a state within
`L / (M+1)` in trace distance of the final state, for source length `L` and history length `M`. -/
theorem padded_history_trace_error {n L M : ℕ} (gates : GateSeq n) :
    StateClose (partialTrace (ketDensity (historyState (L := M) (padGates gates L))))
      (alpha gates L) ((L : ℝ) / ((M : ℝ) + 1)) := by
  let η := historyState (L := M) (padGates gates L)
  let ρ := ketDensity (alpha gates L)
  let w : ℝ := 1 / ((M : ℝ) + 1)
  let E (i : Fin (M + 1)) := ketDensity (alpha (padGates gates L) i) - ρ
  have hpos : 0 < (M : ℝ) + 1 := by positivity
  have hw : 0 ≤ w := by positivity
  have htrace : partialTrace (ketDensity η) - ρ = ∑ i, (w : ℂ) • E i := by
    have hsum : (∑ _ : Fin (M + 1), (w : ℂ) • ρ) = ρ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, w]
      push_cast
      field_simp
    dsimp only [η, E]
    rw [history_partial_trace, Finset.smul_sum]
    simp only [smul_sub, Finset.sum_sub_distrib, hsum]
    rfl
  have hbound (i : Fin (M + 1)) : (E i).traceNorm ≤ if i.val < L then 2 else 0 := by
    by_cases hi : i.val < L
    · rw [ite_eq_left hi]
      dsimp only [E]
      rw [sub_eq_add_neg]
      apply (Matrix.traceNorm_add_le _ _).trans
      rw [Matrix.traceNorm_neg, norm_ket_density _ (prefix_state_normalized _ _),
        norm_ket_density _ (prefix_state_normalized _ _)]
      norm_num
    · rw [ite_eq_right hi]
      dsimp only [E, ρ]
      rw [padded_prefix_state, min_eq_right (Nat.le_of_not_gt hi), sub_self, Matrix.traceNorm_zero]
  have hsum : (∑ i : Fin (M + 1), w * (E i).traceNorm) ≤ w * (2 * (L : ℝ)) := by
    calc
      _ ≤ ∑ i : Fin (M + 1), w * (if i.val < L then 2 else 0) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) hw)
      _ = w * (2 * ((Finset.univ.filter (fun i : Fin (M + 1) => i.val < L)).card : ℝ)) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ)]
      _ ≤ w * (2 * (L : ℝ)) := by gcongr; exact_mod_cast early_clock_count_le L M
  have hHerm : (partialTrace (ketDensity η) - ρ).IsHermitian :=
    (ket_density_hermitian η).traceRight.sub (ket_density_hermitian (alpha gates L))
  refine ⟨hHerm, ?_⟩
  rw [state_distance_eq, htrace]
  have hnorm := (traceNorm_weighted_sum_le (fun _ : Fin (M + 1) => w) (fun _ => hw) E).trans hsum
  linarith [show w * (2 * (L : ℝ)) = 2 * ((L : ℝ) / ((M : ℝ) + 1)) by simp [w, div_eq_mul_inv]; ring]

/-- The rounded source padding length gives a trace-distance contribution at most `ε / 2`. -/
theorem padded_history_trace_half {n L : ℕ} (gates : GateSeq n) (ε : ℝ) (hε : 0 < ε) :
    StateClose
      (partialTrace (ketDensity (historyState (L := ⌈2 * (L : ℝ) / ε⌉₊) (padGates gates L))))
      (alpha gates L) (ε / 2) := by
  let M := ⌈2 * (L : ℝ) / ε⌉₊
  obtain ⟨hH, hdist⟩ := padded_history_trace_error (M := M) gates (L := L)
  refine ⟨hH, hdist.trans ?_⟩
  have hceil : 2 * (L : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hmul := (div_le_iff₀ hε).mp hceil
  have hpos : 0 < (M : ℝ) + 1 := by positivity
  apply (div_le_iff₀ hpos).2
  nlinarith

/-- An output close to the padded history in trace distance retains the final-state
accuracy after discarding the clock. -/
theorem padded_density_readout {n L : ℕ} (gates : GateSeq n) (ε : ℝ) (hε : 0 < ε)
    (output : Matrix (TotalBasis n ⌈2 * (L : ℝ) / ε⌉₊)
      (TotalBasis n ⌈2 * (L : ℝ) / ε⌉₊) ℂ)
    (houtput : output.IsHermitian)
    (hclose : StateClose output
      (historyState (L := ⌈2 * (L : ℝ) / ε⌉₊) (padGates gates L)) (ε / 2)) :
    StateClose (partialTrace output) (alpha gates L) ε := by
  let M := ⌈2 * (L : ℝ) / ε⌉₊
  let η := historyState (L := M) (padGates gates L)
  let R := partialTrace output
  let S := partialTrace (ketDensity η)
  let D := ketDensity (alpha gates L)
  obtain ⟨_, hpad⟩ := padded_history_trace_half gates (L := L) ε hε
  obtain ⟨hH, hprep⟩ := hclose
  rw [state_distance_eq] at hpad
  rw [state_distance_eq] at hprep
  have hRD : (R - D).IsHermitian :=
    houtput.traceRight.sub (ket_density_hermitian (alpha gates L))
  have hsub : R - S = Matrix.traceRight (output - ketDensity η) := by
    ext x y
    change (∑ c : ClockBasis M, output (x,c) (y,c)) -
      (∑ c : ClockBasis M, ketDensity η (x,c) (y,c)) =
      ∑ c : ClockBasis M, (output (x,c) (y,c) - ketDensity η (x,c) (y,c))
    rw [Finset.sum_sub_distrib]
  have hcon := traceRight_hermitian_trace_contraction (output - ketDensity η) hH
  rw [← hsub] at hcon
  have hadd := Matrix.traceNorm_add_le (R - S) (S - D)
  rw [show (R - S) + (S - D) = R - D by abel] at hadd
  refine ⟨hRD, ?_⟩
  rw [state_distance_eq]
  change (1 / 2 : ℝ) * (S - D).traceNorm ≤ ε / 2 at hpad
  change (1 / 2 : ℝ) * (output - ketDensity η).traceNorm ≤ ε / 2 at hprep
  linarith

/-- Lemma 3.10 of [AharonovEtAl2007Adiabatic], readout step. A normalized output
within Euclidean distance `ε / 2` of the padded history has computational output
within trace distance `ε` of the final circuit state after discarding the clock. -/
theorem padded_prepared_state_readout {n L : ℕ} (gates : GateSeq n) (ε : ℝ) (hε : 0 < ε)
    (u : Vector (TotalBasis n ⌈2 * (L : ℝ) / ε⌉₊))
    (hu : IsNormalized u)
    (hclose : l2Dist u (historyState (L := ⌈2 * (L : ℝ) / ε⌉₊) (padGates gates L)) ≤ ε / 2) :
    StateClose (partialTrace (ketDensity u)) (alpha gates L) ε := by
  apply padded_density_readout gates ε hε (ketDensity u) (ket_density_hermitian u)
  let η := historyState (L := ⌈2 * (L : ℝ) / ε⌉₊) (padGates gates L)
  refine ⟨(ket_density_hermitian u).sub (ket_density_hermitian η), ?_⟩
  rw [state_distance_eq]
  have hnorm := pure_trace_le_l2 u η hu (history_state_normalized _)
  change l2Dist u η ≤ ε / 2 at hclose
  linarith

/-- A history simulator gives the final-state simulator of Lemma 3.10 by applying
it to the identity-padded circuit at precision `ε / 2`. The same run has the simulator's
locality and running time at the rounded padded length. -/
theorem history_amplifies_final_simulation : lemma_3_10_amplificationStatement := by
  intro k f hsim n L gates ε hε
  let M := ⌈2 * (L : ℝ) / ε⌉₊
  obtain ⟨A, T, hloc, hT, htime, hclose⟩ := hsim n M (padGates gates L) (ε / 2) (by positivity)
  exact ⟨A, T, hloc, hT, htime, padded_density_readout gates ε hε A.output
    A.output_density.1 hclose⟩

/-- Lemma 3.10 of [AharonovEtAl2007Adiabatic] with its pure-state Euclidean
hypothesis. The final simulation uses the same run returned for the padded circuit. -/
theorem pure_history_amplifies_final_simulation (k : ℕ) (f : ℕ → ℝ → ℝ)
    (prepare : ∀ (n L : ℕ) (gates : GateSeq n) (δ : ℝ), 0 < δ →
      ∃ (A : AdiabaticComputation (TotalBasis n L)) (T : ℝ) (u : Vector (TotalBasis n L)),
        A.locality = k ∧ 0 < T ∧ T ≤ f L δ ∧ A.output = ketDensity u ∧ IsNormalized u ∧
          l2Dist u (historyState (L := L) gates) ≤ δ) : SimulatesFinalState k f := by
  intro n L gates ε hε
  let M := ⌈2 * (L : ℝ) / ε⌉₊
  obtain ⟨A, T, u, hloc, hT, htime, hout, hu, hclose⟩ :=
    prepare n M (padGates gates L) (ε / 2) (by positivity)
  refine ⟨A, T, hloc, hT, htime, ?_⟩
  rw [hout]
  exact padded_prepared_state_readout gates ε hε u hu hclose

end Qatlib.Papers.AdiabEquiv04.MainResults
