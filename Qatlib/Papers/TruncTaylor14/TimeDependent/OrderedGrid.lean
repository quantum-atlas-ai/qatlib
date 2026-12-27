/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.TimeDependent.Equation28Simu

@[expose] public section

/-!
# All time tuples in a discrete Dyson expansion

Equation (28) of [BerryEtAl2015Taylor] samples each time independently with
replacement. At order `k` there are `M^k` tuples. Sorting puts the most recent
sample on the left. Two identical samples contribute two matrix factors.
The factor `1/k!` applies to the entire sum, including terms with repeated times.

On tuples with distinct labels the factorial cancels the multiplicity of each
ordered sublist in `equation28Segment`. The remaining tuples contribute a bounded
correction even when `k > M`.

## Main statements

* `sortedTimes_spec` proves that sorting preserves every occurrence.
* `segment_sub_strict` identifies the correction exactly.
* `segment_error` gives an operator norm error against time-ordered evolution.
* `segment_accuracy` chooses a mesh from a bound on the derivative on the segment.
* `segment_unitary_sum` expands each sampled Hamiltonian and computes the exact
  coefficient sum of the resulting words.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], p. 4, Eqs. (26)–(28).
-/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.CoherentSim.TimeDependent
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered

namespace Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedGrid

variable {M k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- The indices of the sampled factors, with the latest times on the left. -/
def sortedTimes (x : Fin k → Fin M) : List (Fin M) :=
  (List.ofFn x).insertionSort (· ≥ ·)

/-- Time ordering permutes the `k` input slots into nonincreasing order. -/
theorem sortedTimes_spec (x : Fin k → Fin M) :
    (sortedTimes x).Perm (List.ofFn x) ∧ (sortedTimes x).Pairwise (· ≥ ·) :=
  ⟨List.perm_insertionSort _ _, List.pairwise_insertionSort _ _⟩

/-- The degree-`K` approximation in Eq. (28) of [BerryEtAl2015Taylor].
Here `τ` is the duration of one segment. A shifted segment uses `fun u => H (a + u)`. -/
def orderedSegment (H : ℝ → Matrix I I ℂ) (τ : ℝ) (M K : ℕ) : Matrix I I ℂ :=
  ∑ k ∈ Finset.range (K + 1),
    ((-Complex.I * τ) ^ k / ((M : ℂ) ^ k * k.factorial)) •
      ∑ x : Fin k → Fin M, ((sortedTimes x).map fun j => H (τ * j.val / M)).prod

private theorem latest_first (M : ℕ) :
    (List.finRange M).reverse.Pairwise (· ≥ ·) :=
  List.Pairwise.reverse ((List.pairwise_lt_finRange M).imp fun h => h.le)

private theorem sublist_iff (x : Fin k → Fin M) :
    sortedTimes x ∈ (List.finRange M).reverse.sublistsLen k ↔ Function.Injective x := by
  obtain ⟨perm, sorted⟩ := sortedTimes_spec x
  have hn : (List.finRange M).reverse.Nodup := (List.nodup_reverse.mpr (List.nodup_finRange M))
  rw [List.mem_sublistsLen, perm.length_eq, List.length_ofFn, eq_self_iff_true, and_true]
  rw [← List.nodup_ofFn, ← perm.nodup_iff]
  refine ⟨fun h => hn.sublist h, fun h => ?_⟩
  exact List.sublist_of_subperm_of_pairwise (h.subperm (by intro j _; simp))
    sorted (latest_first M)

-- Each strictly ordered row has exactly one preimage per permutation of its positions.
private theorem fiber_card (l : List (Fin M))
    (hl : l ∈ (List.finRange M).reverse.sublistsLen k) :
    ((Finset.univ.filter Function.Injective).filter
      fun x : Fin k → Fin M => sortedTimes x = l).card = k.factorial := by
  have row := (List.mem_sublistsLen.mp hl).1
  have len := (List.mem_sublistsLen.mp hl).2
  subst k
  have nodup : l.Nodup := (List.nodup_reverse.mpr (List.nodup_finRange M)).sublist row
  have inj := List.nodup_iff_injective_get.mp nodup
  have count : (Finset.univ : Finset (Equiv.Perm (Fin l.length))).card = l.length.factorial :=
    by simp [Fintype.card_perm]
  rw [← count]
  symm
  refine Finset.card_bij (fun σ _ => l.get ∘ σ) ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      inj.comp σ.injective⟩, ?_⟩
    obtain ⟨perm, sorted⟩ := sortedTimes_spec (l.get ∘ σ)
    have perm' := perm.trans (σ.ofFn_comp_perm l.get)
    rw [List.ofFn_get] at perm'
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => le_antisymm h' h)
      sorted ((latest_first M).sublist row) perm'
  · intro σ _ τ _ h
    exact Equiv.ext fun i => inj (congrFun h i)
  · intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    have sur (i) : ∃ j, l.get j = x i := by
      have mem := (sortedTimes_spec x).1.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [he] at mem
      exact List.mem_iff_get.mp mem
    choose f hf using sur
    have hf' : Function.Injective f := by
      intro i j hij
      exact (Finset.mem_filter.mp hx).2 ((hf i).symm.trans (hij ▸ hf j))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf'),
      Finset.mem_univ _, funext hf⟩

private theorem sublists_map {α β : Type} (f : α → β) (l : List α) (n : ℕ) :
    (l.map f).sublistsLen n = (l.sublistsLen n).map (List.map f) := by
  induction l generalizing n with
  | nil => cases n <;> simp
  | cons x xs ih =>
    cases n
    · simp
    · rw [List.map_cons, List.sublistsLen_succ_cons, List.sublistsLen_succ_cons,
        List.map_append, ih, ih, List.map_map, List.map_map]
      rfl

private theorem distinct_sum {R : Type} [Semiring R] (A : Fin M → R) (k : ℕ) :
    (∑ x : Fin k → Fin M with Function.Injective x, ((sortedTimes x).map A).prod) =
      k.factorial • (((List.finRange M).reverse.map A).sublistsLen k |>.map List.prod).sum := by
  let rows := (List.finRange M).reverse.sublistsLen k
  have hn : rows.Nodup :=
    List.nodup_sublistsLen k (List.nodup_reverse.mpr (List.nodup_finRange M))
  have hm : ∀ x ∈ (Finset.univ : Finset (Fin k → Fin M)).filter Function.Injective,
      sortedTimes x ∈ rows.toFinset := fun x hx =>
    List.mem_toFinset.mpr ((sublist_iff x).mpr (Finset.mem_filter.mp hx).2)
  rw [← Finset.sum_fiberwise_of_maps_to hm, sublists_map, List.map_map,
    ← List.sum_toFinset _ hn, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [← fiber_card l (List.mem_toFinset.mp hl), ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; rfl

private theorem scaled_prod (c : ℂ) (A : Fin M → Matrix I I ℂ) (l : List (Fin M)) :
    (l.map fun j => c • A j).prod = c ^ l.length • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
      List.length_cons, pow_succ', Matrix.smul_mul, Matrix.mul_smul, mul_smul]

private def increment (H : ℝ → Matrix I I ℂ) (τ : ℝ) (M : ℕ) (j : Fin M) :=
  -((τ / (M : ℝ) : ℝ) : ℂ) • (Complex.I • H (τ * j.val / M))

private theorem factor (H : ℝ → Matrix I I ℂ) (τ : ℝ) (S : Finset (Fin k → Fin M)) :
    ((-Complex.I * τ) ^ k / ((M : ℂ) ^ k * k.factorial)) •
        (∑ x ∈ S, ((sortedTimes x).map fun j => H (τ * j.val / M)).prod) =
      (k.factorial : ℂ)⁻¹ • ∑ x ∈ S, ((sortedTimes x).map (increment H τ M)).prod := by
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : increment H τ M = fun j : Fin M =>
      (-Complex.I * τ / M) • H (τ * j.val / M) := by
    funext j
    rw [increment, smul_smul, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 1
    ring
  rw [hs, scaled_prod, (sortedTimes_spec x).1.length_eq, List.length_ofFn, ← mul_smul]
  congr 1
  rw [div_pow]
  ring

/-- The new summands relative to `equation28Segment` are precisely the tuples
that visit some time more than once. The equality holds for arbitrary sampled
matrices and includes orders `k > M`. -/
theorem segment_sub_strict (H : ℝ → Matrix I I ℂ) (τ : ℝ) (M K : ℕ) :
    orderedSegment H τ M K - equation28Segment H τ M K =
      ∑ k ∈ Finset.range (K + 1),
        ((-Complex.I * τ) ^ k / ((M : ℂ) ^ k * k.factorial)) •
          ∑ x : Fin k → Fin M with ¬ Function.Injective x,
            ((sortedTimes x).map fun j => H (τ * j.val / M)).prod := by
  have grid : gridIncrements H τ M = (List.finRange M).reverse.map (increment H τ M) := by
    rw [gridIncrements, List.ofFn_eq_map, List.map_reverse]
    rfl
  rw [orderedSegment, equation28Segment, grid, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [factor, factor, ← Finset.sum_filter_add_sum_filter_not _ Function.Injective,
    distinct_sum, smul_add, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀, add_sub_cancel_left]
  exact_mod_cast (Nat.factorial_pos k).ne'

-- A pair of slots agrees with frequency 1/M. Use the union bound in a form
-- that also applies at order zero or on a one-point grid.
private theorem repeated_count (M k : ℕ) :
    M * (Finset.univ.filter fun x : Fin k → Fin M => ¬ Function.Injective x).card ≤
      k.choose 2 * M ^ k := by
  have distinct : (Finset.univ.filter fun x : Fin k → Fin M => Function.Injective x).card =
      M.descFactorial k := by
    have h := distinct_sum (fun _ : Fin M => (1 : ℕ)) k
    rw [sublists_map, List.map_map] at h
    simpa [Function.comp_def, List.length_sublistsLen, Nat.descFactorial_eq_factorial_mul_choose]
      using h
  have count : M.descFactorial k +
      (Finset.univ.filter fun x : Fin k → Fin M => ¬ Function.Injective x).card = M ^ k := by
    rw [← distinct, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp
  apply Nat.le_of_add_le_add_left (a := M * M.descFactorial k)
  rw [← Nat.mul_add, count]
  clear distinct count
  induction k with
  | zero => simp
  | succ k ih =>
    have aux : M * M.descFactorial k ≤
        (M - k) * M.descFactorial k + k * M ^ k := by
      calc
        _ ≤ (M - k + k) * M.descFactorial k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [add_mul]
          gcongr
          exact Nat.descFactorial_le_pow _ _
    rw [Nat.descFactorial_succ, Nat.choose_succ_succ, Nat.choose_one_right, pow_succ']
    calc
      _ ≤ M * (M * M.descFactorial k + k.choose 2 * M ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ M * ((M - k) * M.descFactorial k + k * M ^ k + k.choose 2 * M ^ k) := by gcongr
      _ = _ := by ring

private theorem sample_mem {τ : ℝ} (ht : 0 ≤ τ) (j : Fin M) :
    τ * j.val / M ∈ Set.Icc 0 τ := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  have hj : (j.val : ℝ) ≤ M := by exact_mod_cast j.isLt.le
  exact ⟨by positivity, (div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left hj ht)⟩

private theorem repeated_layer (H : ℝ → Matrix I I ℂ) {τ Λ : ℝ} (ht : 0 ≤ τ)
    (hΛ : 0 ≤ Λ) (hM : 0 < M) (hb : ∀ u ∈ Set.Icc 0 τ, ‖H u‖ ≤ Λ) (k : ℕ) :
    ‖((-Complex.I * τ) ^ k / ((M : ℂ) ^ k * k.factorial)) •
        ∑ x : Fin k → Fin M with ¬ Function.Injective x,
          ((sortedTimes x).map fun j => H (τ * j.val / M)).prod‖ ≤
      (k.choose 2 : ℝ) * (Λ * τ) ^ k / ((k.factorial : ℝ) * M) := by
  let S := Finset.univ.filter fun x : Fin k → Fin M => ¬ Function.Injective x
  have prod (l : List (Fin M)) :
      ‖(l.map fun j => H (τ * j.val / M)).prod‖ ≤ Λ ^ l.length := by
    induction l with
    | nil => simpa using! l2_norm_one_le (I := I)
    | cons j l ih =>
      rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_mul (hb _ (sample_mem ht j)) ih (norm_nonneg _) hΛ)
  have hs : (M : ℝ) * S.card ≤ (k.choose 2 : ℝ) * M ^ k := by
    exact_mod_cast repeated_count M k
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ τ ^ k / ((M : ℝ) ^ k * k.factorial) * ∑ _x ∈ S, Λ ^ k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      simpa only [(sortedTimes_spec x).1.length_eq, List.length_ofFn] using prod (sortedTimes x)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
      rw [mul_pow]
      convert mul_le_mul_of_nonneg_right hs
        (show 0 ≤ Λ ^ k * τ ^ k by positivity) using 1 <;> ring

private theorem pair_sum (K M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ k ∈ Finset.range (K + 1), (k.choose 2 : ℝ) * a ^ k / ((k.factorial : ℝ) * M)) ≤
      a ^ 2 / (2 * M) * Real.exp a := by
  cases K with
  | zero => simp; positivity
  | succ n =>
    rw [show n.succ + 1 = 2 + n by omega, Finset.sum_range_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ha n) (by positivity))
    rw [Finset.mul_sum]
    norm_num [Finset.sum_range_succ]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [Nat.add_comm 2 j]
      have hfac : ((j + 2).factorial : ℝ) =
          ((j + 2).choose 2 : ℝ) * 2 * j.factorial := by
        have e := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ j + 2)
        rw [Nat.add_sub_cancel, show Nat.factorial 2 = 2 by rfl] at e
        exact_mod_cast e.symm
      have hpos : ((j + 2).choose 2 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ j + 2)).ne'
      rw [hfac, pow_add]
      by_cases hm : M = 0
      · simp [hm]
      · field_simp)

-- Compare against the strict grid using a continuous extension of the
-- restriction to [0, τ]. This avoids assumptions on H outside the segment.
private theorem strict_error (H : ℝ → Matrix I I ℂ) {τ Λ L : ℝ} (K : ℕ)
    (ht : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hM : 0 < M)
    (hb : ∀ u ∈ Set.Icc 0 τ, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hl : ∀ u ∈ Set.Icc 0 τ, ∀ v ∈ Set.Icc 0 τ, ‖H u - H v‖ ≤ L * |u - v|) :
    ‖equation28Segment H τ M K - orderedEvolution (fun u => Complex.I • H u) 0 τ‖ ≤
      Real.exp (Λ * τ) * ((Λ * τ) ^ (K + 1) / ((K + 1).factorial : ℝ) +
        (Λ ^ 2 + L) * τ ^ 2 / (2 * M)) := by
  have lip : LipschitzOnWith ⟨L, hL⟩ H (Set.Icc 0 τ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq]
    exact hl x hx y hy
  let F := fun u => H (Set.projIcc 0 τ ht u)
  have cont : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp lip.continuousOn).comp continuous_projIcc
  have agree : ∀ u ∈ Set.Icc 0 τ, F u = H u := by
    intro u hu
    simp [F, Set.projIcc_of_mem ht hu]
  have cmp := equation28 I F τ Λ L M K cont ht hΛ hL hM
    (fun u hu => by rw [agree u hu]; exact hb u hu)
    (fun u hu v hv => by rw [agree u hu, agree v hv]; exact hl u hu v hv)
  have inc : gridIncrements F τ M = gridIncrements H τ M := by
    unfold gridIncrements
    apply congrArg List.reverse
    apply congrArg List.ofFn
    funext j
    rw [agree _ (sample_mem ht j)]
  have evo := orderedEvolution_congr_on_segment
    (fun u => Complex.I • F u) (fun u => Complex.I • H u) ht
    (fun u hu => by rw [agree u hu])
  unfold equation28Segment at cmp ⊢
  rwa [inc, evo] at cmp

/-- The segment in Eq. (28) approximates the exact time-ordered evolution.
The first term is the Taylor truncation error. The second includes the strict
grid error and the contribution of all repeated samples. The hypotheses are
local to the segment. -/
theorem segment_error (H : ℝ → Matrix I I ℂ) {τ Λ L : ℝ} (K : ℕ)
    (ht : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hM : 0 < M)
    (hb : ∀ u ∈ Set.Icc 0 τ, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hl : ∀ u ∈ Set.Icc 0 τ, ∀ v ∈ Set.Icc 0 τ, ‖H u - H v‖ ≤ L * |u - v|) :
    ‖orderedSegment H τ M K - orderedEvolution (fun u => Complex.I • H u) 0 τ‖ ≤
      Real.exp (Λ * τ) * ((Λ * τ) ^ (K + 1) / ((K + 1).factorial : ℝ) +
        (2 * Λ ^ 2 + L) * τ ^ 2 / (2 * M)) := by
  have extra : ‖orderedSegment H τ M K - equation28Segment H τ M K‖ ≤
      (Λ * τ) ^ 2 / (2 * M) * Real.exp (Λ * τ) := by
    rw [segment_sub_strict]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ =>
      repeated_layer H ht hΛ hM (fun u hu => (hb u hu).2) k).trans (pair_sum _ _ (by positivity)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (equation28Segment H τ M K) _).trans ?_
  exact (add_le_add extra (strict_error H K ht hΛ hL hM hb hl)).trans_eq (by ring)

/-- A concrete mesh for the derivative bound `L` in [BerryEtAl2015Taylor].
On a segment with scaled duration at most `log 2`, use any degree satisfying
`4 / ε ≤ (K+1)!`. The mesh size is positive and grows at most linearly in `L`
and in `1/ε` with duration and norm bound fixed. Both differentiability and
the derivative estimate are only required within the closed segment.
The error concerns the polynomial before amplitude amplification. -/
theorem segment_accuracy (H : ℝ → Matrix I I ℂ) {τ Λ L ε : ℝ} (K : ℕ)
    (ht : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (he : 0 < ε)
    (hs : Λ * τ ≤ Real.log 2) (hK : 4 / ε ≤ ((K + 1).factorial : ℝ))
    (hb : ∀ u ∈ Set.Icc 0 τ, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hd : DifferentiableOn ℝ H (Set.Icc 0 τ))
    (hl : ∀ u ∈ Set.Icc 0 τ, ‖derivWithin H (Set.Icc 0 τ) u‖ ≤ L) :
    let m := (2 * Λ ^ 2 + L) * τ ^ 2 / (ε / 2)
    let M := ⌈m⌉₊ + 1
    0 < M ∧ (M : ℝ) < m + 2 ∧
      ‖orderedSegment H τ M K - orderedEvolution (fun u => Complex.I • H u) 0 τ‖ ≤ ε := by
  intro m M
  have hM : 0 < M := Nat.succ_pos _
  have hm : m < (M : ℝ) := by
    rw [show M = ⌈m⌉₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil m).trans_lt (lt_add_one _)
  refine ⟨hM, ?_, ?_⟩
  · rw [show M = ⌈m⌉₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ m by unfold m; positivity)]
  have lip (u) (hu : u ∈ Set.Icc 0 τ) (v) (hv : v ∈ Set.Icc 0 τ) :
      ‖H u - H v‖ ≤ L * |u - v| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_derivWithin_le hd hl (convex_Icc _ _) hv hu
  have tail : (Λ * τ) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ ε / 4 := by
    have hs' : Λ * τ ≤ 1 := hs.trans ((Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num))
    have hp := pow_le_one₀ (mul_nonneg hΛ ht) hs' (n := K + 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_iff₀ he).mp hK]
  have mesh : (2 * Λ ^ 2 + L) * τ ^ 2 / (2 * M) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold m at hm
    linarith [(div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hm]
  have exp : Real.exp (Λ * τ) ≤ 2 :=
    (Real.exp_le_exp.mpr hs).trans_eq (Real.exp_log (by norm_num))
  refine (segment_error H K ht hΛ hL hM hb lip).trans ?_
  exact (mul_le_mul exp (add_le_add tail mesh) (by positivity) (by norm_num)).trans_eq (by ring)

variable {J : Type}

/-- The time attached to the factor in position `i` after sorting the input tuple `x`. -/
def timeAt (x : Fin k → Fin M) (i : Fin k) : Fin M :=
  (sortedTimes x)[i.val]'(by rw [(sortedTimes_spec x).1.length_eq, List.length_ofFn]; exact i.isLt)

private theorem timeAt_list (x : Fin k → Fin M) : List.ofFn (timeAt x) = sortedTimes x := by
  apply List.ext_getElem
  · rw [List.length_ofFn, (sortedTimes_spec x).1.length_eq, List.length_ofFn]
  · intro i h h'
    rw [List.getElem_ofFn]
    rfl

/-- The real weight of an ordered word. The summand label `y i` is chosen
for the factor in position `i` of the ordered product. -/
def termWeight (w : Fin M → J → ℝ) (τ : ℝ) (x : Fin k → Fin M) (y : Fin k → J) : ℝ :=
  (τ / M) ^ k / k.factorial * ∏ i, w (timeAt x i) (y i)

/-- The phased word of sampled unitaries, including every repeated time slot. -/
def termOperator (V : Fin M → J → Matrix I I ℂ) (x : Fin k → Fin M) (y : Fin k → J) :
    Matrix I I ℂ :=
  (-Complex.I) ^ k • (List.ofFn fun i => V (timeAt x i) (y i)).prod

variable [Fintype J]

private theorem expand_product (A : Fin k → J → Matrix I I ℂ) :
    (List.ofFn fun i => ∑ j, A i j).prod =
      ∑ y : Fin k → J, (List.ofFn fun i => A i (y i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => A i.succ), Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => J)).sum_comp, Fintype.sum_prod_type]
    simp [Finset.mul_sum, List.ofFn_succ]

private theorem extract_product (w : Fin k → ℂ) (A : Fin k → Matrix I I ℂ) :
    (List.ofFn fun i => w i • A i).prod = (∏ i, w i) • (List.ofFn A).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i => w i.succ) (fun i => A i.succ), Matrix.smul_mul, Matrix.mul_smul, mul_smul]

private theorem tuple_expansion (H : ℝ → Matrix I I ℂ) (w : Fin M → J → ℝ)
    (V : Fin M → J → Matrix I I ℂ) (τ : ℝ)
    (hH : ∀ j : Fin M, H (τ * j.val / M) = ∑ l, (w j l : ℂ) • V j l)
    (x : Fin k → Fin M) :
    ((-Complex.I * τ) ^ k / ((M : ℂ) ^ k * k.factorial)) •
      ((sortedTimes x).map fun j => H (τ * j.val / M)).prod =
      ∑ y : Fin k → J, (termWeight w τ x y : ℂ) • termOperator V x y := by
  rw [← timeAt_list, List.map_ofFn]
  simp only [Function.comp_def, hH]
  rw [expand_product (fun i l => (w (timeAt x i) l : ℂ) • V (timeAt x i) l), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [extract_product (fun i => (w (timeAt x i) (y i) : ℂ)) (fun i => V (timeAt x i) (y i)),
    termOperator, ← mul_smul, ← mul_smul, termWeight]
  congr 1
  push_cast
  rw [mul_pow, div_pow]
  ring

private theorem level_weight (w : Fin M → J → ℝ) (τ : ℝ) (k : ℕ) :
    (∑ x : Fin k → Fin M, ∑ y : Fin k → J, termWeight w τ x y) =
      (((∑ j, ∑ l, w j l) / M) * τ) ^ k / k.factorial := by
  have rearrange (x : Fin k → Fin M) :
      ∏ i, ∑ l, w (timeAt x i) l = ∏ i, ∑ l, w (x i) l := by
    have p := (sortedTimes_spec x).1.map (fun j => ∑ l, w j l)
    rw [← timeAt_list, List.map_ofFn, List.map_ofFn] at p
    simpa only [List.prod_ofFn, Function.comp_def] using p.prod_eq
  simp only [termWeight, ← Finset.mul_sum, ← Fintype.prod_sum (fun i : Fin k =>
    w (timeAt _ i)), rearrange]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun j => ∑ l, w j l), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, div_pow, div_pow]
  ring

/-- Equation (28) as a sum of unitaries indexed by length, time tuple and
summand tuple. Both weights and unitaries may depend on the time sample.
The coefficient mass is the partial exponential at the duration times the
average mass per sample. In particular, it is at most two when this argument
is at most `log 2`. No commutation of the matrix factors is assumed. -/
theorem segment_unitary_sum (H : ℝ → Matrix I I ℂ) (w : Fin M → J → ℝ)
    (V : Fin M → J → Matrix I I ℂ) {τ : ℝ} (K : ℕ) (ht : 0 ≤ τ) (hM : 0 < M)
    (hw : ∀ j l, 0 ≤ w j l) (hV : ∀ j l, V j l ∈ Matrix.unitaryGroup I ℂ)
    (hH : ∀ j : Fin M, H (τ * j.val / M) = ∑ l, (w j l : ℂ) • V j l) :
    let z := ((∑ j, ∑ l, w j l) / M) * τ
    let s := ∑ k ∈ Finset.range (K + 1), ∑ x : Fin k → Fin M,
      ∑ y : Fin k → J, termWeight w τ x y
    (∀ k (x : Fin k → Fin M) (y : Fin k → J), 0 ≤ termWeight w τ x y ∧
      termOperator V x y ∈ Matrix.unitaryGroup I ℂ) ∧
    orderedSegment H τ M K = ∑ k ∈ Finset.range (K + 1), ∑ x : Fin k → Fin M,
      ∑ y : Fin k → J, (termWeight w τ x y : ℂ) • termOperator V x y ∧
    s = ∑ k ∈ Finset.range (K + 1), z ^ k / k.factorial ∧
    1 ≤ s ∧ s ≤ Real.exp z ∧ (z ≤ Real.log 2 → s ≤ 2) := by
  intro z s
  have hz : 0 ≤ z := mul_nonneg
    (div_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hw j l)
      (show 0 < (M : ℝ) by exact_mod_cast hM).le) ht
  have mass : s = ∑ k ∈ Finset.range (K + 1), z ^ k / k.factorial :=
    Finset.sum_congr rfl fun k _ => level_weight w τ k
  have upper : s ≤ Real.exp z := mass.trans_le (Real.sum_le_exp_of_nonneg hz _)
  refine ⟨?_, ?_, mass, ?_, upper, ?_⟩
  · intro k x y
    refine ⟨mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hw _ _), ?_⟩
    have phase : -Complex.I ∈ unitary ℂ := by constructor <;> simp
    apply Unitary.smul_mem_of_mem ((unitary ℂ).pow_mem phase k)
    apply Submonoid.list_prod_mem
    intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact hV _ _
  · unfold orderedSegment
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => tuple_expansion H w V τ hH x
  · rw [mass]
    simpa using Finset.single_le_sum (s := Finset.range (K + 1))
      (f := fun k => z ^ k / (k.factorial : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos K))
  · intro h
    exact upper.trans ((Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num)))

end Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedGrid
