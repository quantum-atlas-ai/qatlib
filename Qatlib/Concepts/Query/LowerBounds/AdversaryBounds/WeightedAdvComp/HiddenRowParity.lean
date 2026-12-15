/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvWitness
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.WeightedAdvComposition
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

@[expose] public section

/-!
# Parity of hidden colors in independent rows

Each row hides a slot and a Boolean color. The natural bit oracle marks the pair
of its slot and color. A complete bipartite adversary matrix connects row inputs
of opposite colors. Composing it with the parity witness gives the query lower
bound. The same matrix also handles a coordinate whose answer changes from its
default value on at most one slot of each color.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.AdversaryBounds.AdvWitness
open Qatlib.Concepts.AdversaryBounds.WeightedAdvComposition

namespace Qatlib.Concepts.AdversaryBounds.WeightedAdvComp.HiddenRowParity

/-- One independently hidden slot and its color. -/
abbrev Row (L : ℕ) := Fin L × Bool

/-- An input consisting of one hidden record per row. -/
abbrev Rows (k L : ℕ) := Fin k → Row L

/-- The output bit is the parity of the hidden colors. -/
def colorParity {k L : ℕ} (x : Rows k L) : Bool := advParity (fun i => (x i).2)

/-- A Boolean query tests whether the indicated row equals the addressed record. -/
def rowInput {k L : ℕ} (x : Rows k L) (a : Fin k × Row L) : Bool := decide (x a.1 = a.2)

/-- The Hermitian matrix with cross-color block `A` and adjoint reverse block. -/
private noncomputable def crossMatrix {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Row L) (Row L) ℂ :=
  fun x y => if x.2 = y.2 then 0 else if x.2 then star (A y.1 x.1) else A x.1 y.1

/-- The action on a color is multiplication of the opposite-color slice. -/
private theorem crossMatrix_action {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ)
    (v : QState (Row L)) (i : Fin L) :
    (crossMatrix A *ᵥ v) (i, false) = (A *ᵥ fun j => v (j, true)) i ∧
    (crossMatrix A *ᵥ v) (i, true) = (Aᴴ *ᵥ fun j => v (j, false)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, crossMatrix]

/-- Squared Euclidean norm is the sum of the squared norms of the two color slices. -/
private theorem row_norm_sq {L : ℕ} (v : QState (Row L)) :
    ‖toEuclidean_fromVec v‖ ^ 2 =
      ‖toEuclidean_fromVec (fun i : Fin L => v (i, false))‖ ^ 2 +
      ‖toEuclidean_fromVec (fun i : Fin L => v (i, true))‖ ^ 2 := by
  simp [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]

/-- The cross-color adjacency matrix has norm at most the norm of its off-diagonal block. -/
private theorem crossMatrix_norm_le {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ) :
    ‖crossMatrix A‖ ≤ ‖A‖ := by
  apply l2_opNorm_le_of_mulVec_le (norm_nonneg A)
  intro v
  let l : QState (Fin L) := fun i => v (i, false)
  let r : QState (Fin L) := fun i => v (i, true)
  have hfalse : (fun i : Fin L => (crossMatrix A *ᵥ v) (i, false)) = A *ᵥ r :=
    funext fun i => (crossMatrix_action A v i).1
  have htrue : (fun i : Fin L => (crossMatrix A *ᵥ v) (i, true)) = Aᴴ *ᵥ l :=
    funext fun i => (crossMatrix_action A v i).2
  have hl := l2_norm_mulVec_fromVec_le Aᴴ l
  have hr := l2_norm_mulVec_fromVec_le A r
  rw [Matrix.l2_opNorm_conjTranspose] at hl
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [row_norm_sq (crossMatrix A *ᵥ v), hfalse, htrue, mul_pow, row_norm_sq v]
  change _ ≤ ‖A‖ ^ 2 * (‖toEuclidean_fromVec l‖ ^ 2 + ‖toEuclidean_fromVec r‖ ^ 2)
  rw [mul_add, add_comm (‖A‖ ^ 2 * ‖toEuclidean_fromVec l‖ ^ 2), ← mul_pow, ← mul_pow]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hr)
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hl)

/-- Each finite matrix's operator norm is bounded by its entrywise Euclidean norm. -/
private theorem norm_le_entry_norm {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  apply l2_opNorm_le_of_mulVec_le (Real.sqrt_nonneg _)
  intro v
  have hs : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hs, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simpa only [Matrix.mulVec, dotProduct, norm_mul] using
      (norm_sum_le Finset.univ fun j => A i j * v j)
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖))

/-- The complete bipartite witness for recovering a single hidden row color. -/
noncomputable def rowGamma (L : ℕ) : Matrix (Row L) (Row L) ℂ :=
  fun x y => if x.2 ≠ y.2 then 1 else 0

/-- The row witness vanishes on same-color inputs. -/
theorem row_gamma_same_color {L : ℕ} (x y : Row L) (h : x.2 = y.2) :
    rowGamma L x y = 0 := by
  simp [rowGamma, h]

/-- The row witness is Hermitian. -/
theorem row_gamma_hermitian (L : ℕ) : (rowGamma L).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  by_cases h : x.2 = y.2
  · rw [row_gamma_same_color y x h.symm, row_gamma_same_color x y h, star_zero]
  · simp [rowGamma, h, Ne.symm h]

/-- The complete bipartite row witness has operator norm equal to the slot count. -/
theorem row_gamma_norm {L : ℕ} (hL : 0 < L) : ‖rowGamma L‖ = (L : ℝ) := by
  let A : Matrix (Fin L) (Fin L) ℂ := fun _ _ => 1
  have hA : rowGamma L = crossMatrix A := by
    ext ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp [rowGamma, crossMatrix, A]
  apply le_antisymm
  · rw [hA]
    refine (crossMatrix_norm_le A).trans ((norm_le_entry_norm A).trans ?_)
    simp [A, Real.sqrt_mul_self (Nat.cast_nonneg L)]
  · let v : QState (Row L) := fun _ => 1
    have hv : 0 < ‖toEuclidean_fromVec v‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have hh := congrArg (fun z : EuclideanSpace ℂ (Row L) => z (⟨0, hL⟩, false)) hz
      simp [v] at hh
    have he : rowGamma L *ᵥ v = (L : ℂ) • v := by
      funext ⟨i, b⟩
      rw [hA]
      cases b
      · rw [(crossMatrix_action A v i).1]
        simp [A, v, Matrix.mulVec, dotProduct]
      · have ha : Aᴴ = A := by
          ext j m
          change star (1 : ℂ) = 1
          exact star_one ℂ
        rw [(crossMatrix_action A v i).2, ha]
        simp [A, v, Matrix.mulVec, dotProduct]
    have h := l2_norm_mulVec_fromVec_le (rowGamma L) v
    rw [he, show toEuclidean_fromVec ((L : ℂ) • v) =
      (L : ℂ) • toEuclidean_fromVec v from rfl, norm_smul, Complex.norm_natCast] at h
    exact (mul_le_mul_iff_left₀ hv).mp h

/-- Keep only entries whose oracle responses are distinct. -/
noncomputable def answerFilter {X A : Type} [DecidableEq A] (M : Matrix X X ℂ)
    (answer : X → A) : Matrix X X ℂ :=
  fun x y => if answer x ≠ answer y then M x y else 0

/-- A filtered row norm is controlled by the number of exceptional slots where the answer can
differ from its default value. Use empty or singleton sets for one-bit or list queries. -/
theorem row_filtered_norm_le {L : ℕ} {A : Type} [DecidableEq A]
    (answer : Row L → A) (defaultValue : A) (left right : Finset (Fin L))
    (hleft : ∀ i ∉ left, answer (i, false) = defaultValue)
    (hright : ∀ i ∉ right, answer (i, true) = defaultValue) :
    ‖answerFilter (rowGamma L) answer‖ ≤ Real.sqrt (((left.card + right.card : ℕ) : ℝ) * L) := by
  let T : Matrix (Fin L) (Fin L) ℂ :=
    fun i j => if answer (i, false) ≠ answer (j, true) then 1 else 0
  have hT : answerFilter (rowGamma L) answer = crossMatrix T := by
    ext ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;>
      simp [answerFilter, rowGamma, crossMatrix, T, apply_ite star]
    split <;> split <;> simp_all
  rw [hT]
  refine (crossMatrix_norm_le T).trans ((norm_le_entry_norm T).trans (Real.sqrt_le_sqrt ?_))
  have hentry (i j : Fin L) : ‖T i j‖ ^ 2 ≤
      (if i ∈ left then (1 : ℝ) else 0) + (if j ∈ right then 1 else 0) := by
    by_cases hi : i ∈ left <;> by_cases hj : j ∈ right
    · by_cases ht : answer (i, false) = answer (j, true) <;> simp [T, hi, hj, ht]
    · by_cases ht : answer (i, false) = answer (j, true) <;> simp [T, hi, hj, ht]
    · by_cases ht : answer (i, false) = answer (j, true) <;> simp [T, hi, hj, ht]
    · simp [T, hi, hj, hleft i hi, hright j hj]
  calc
    _ ≤ ∑ i, ∑ j, ((if i ∈ left then (1 : ℝ) else 0) + (if j ∈ right then 1 else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by
      classical
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.cast_add]
      ring

/-- A query for one slot/color pair keeps only one star, with operator norm at most the
square root of the slot count. -/
theorem row_bit_filtered_norm_le {L : ℕ} (q : Row L) :
    ‖answerFilter (rowGamma L) (fun z => decide (z = q))‖ ≤ Real.sqrt L := by
  obtain ⟨i, b⟩ := q
  cases b
  · simpa using row_filtered_norm_le (fun z => decide (z = (i, false))) false {i} ∅
      (by intro j hj; simp_all) (by simp)
  · simpa using row_filtered_norm_le (fun z => decide (z = (i, true))) false ∅ {i}
      (by simp) (by intro j hj; simp_all)

/-- The single-address filter has exactly the norm of a star with `L` leaves. -/
theorem row_bit_filtered_norm {L : ℕ} (q : Row L) :
    ‖answerFilter (rowGamma L) (fun z => decide (z = q))‖ = Real.sqrt L := by
  apply le_antisymm (row_bit_filtered_norm_le q)
  let M := answerFilter (rowGamma L) (fun z => decide (z = q))
  have haction (z : Row L) : (M *ᵥ Ket q) z = if z.2 ≠ q.2 then 1 else 0 := by
    rw [show (M *ᵥ Ket q) z = M z q from applyGate_eq_mulVec_ket M q z]
    by_cases hc : z.2 = q.2
    · simp [M, answerFilter, rowGamma, hc]
    · have hz : z ≠ q := fun h => hc (congrArg Prod.snd h)
      simp [M, answerFilter, rowGamma, hc, hz]
  have hs : ‖toEuclidean_fromVec (M *ᵥ Ket q)‖ ^ 2 = (L : ℝ) := by
    obtain ⟨i, b⟩ := q
    cases b <;> simp [norm_toEuclidean_fromVec_sq, haction, Fintype.sum_prod_type]
  have hket : ‖toEuclidean_fromVec (Ket q)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket q)
  have h := l2_norm_mulVec_fromVec_le M (Ket q)
  rwa [hket, mul_one, ← Real.sqrt_sq (norm_nonneg (toEuclidean_fromVec (M *ᵥ Ket q))), hs] at h

/-- The row witness rescaled to operator norm one when the slot count is positive. -/
noncomputable def unitRowGamma (L : ℕ) : Matrix (Row L) (Row L) ℂ :=
  (L : ℂ)⁻¹ • rowGamma L

/-- The normalization scalar is real, so the normalized row witness stays Hermitian. -/
private theorem unit_row_gamma_hermitian (L : ℕ) : (unitRowGamma L).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  by_cases h : x.2 = y.2
  · simp [unitRowGamma, smul_eq_mul, rowGamma, h]
  · simp [unitRowGamma, smul_eq_mul, rowGamma, h, Ne.symm h]

/-- The rescaled row witness still vanishes on same-color inputs. -/
private theorem unit_row_gamma_same_color {L : ℕ} (x y : Row L) (h : x.2 = y.2) :
    unitRowGamma L x y = 0 := by
  simp [unitRowGamma, Matrix.smul_apply, row_gamma_same_color x y h]

/-- The rescaled row witness has norm one. -/
private theorem unit_row_gamma_norm {L : ℕ} (hL : 0 < L) : ‖unitRowGamma L‖ = 1 := by
  rw [unitRowGamma, norm_smul, norm_inv, Complex.norm_natCast, row_gamma_norm hL]
  exact inv_mul_cancel₀ (by exact_mod_cast hL.ne')

/-- The adversary matrix for parity of the colors, normalized to norm equal to the row count. -/
noncomputable def layerGamma (k L : ℕ) : Matrix (Rows k L) (Rows k L) ℂ :=
  weightedAdvGamma (X := fun _ : Fin k => Row L) (fun _ x => x.2) advParity
    (advCubeGamma k) (fun _ => unitRowGamma L)

/-- The composed witness is Hermitian. -/
theorem layer_gamma_hermitian {k L : ℕ} (hk : 0 < k) : (layerGamma k L).IsHermitian :=
  weightedAdvGamma_isHermitian _ _ _ _ (negative_adversary_cube_actual_parity_witness k hk).1
    (fun _ => unit_row_gamma_hermitian L)

/-- Equal output parity forces a zero entry in the composed witness. -/
theorem layer_gamma_same_output {k L : ℕ} (hk : 0 < k) (x y : Rows k L)
    (h : colorParity x = colorParity y) : layerGamma k L x y = 0 :=
  weightedAdvGamma_same_output_zero _ _ _ _
    (negative_adversary_cube_actual_parity_witness k hk).2.2.2.1 x y h

/-- The composed witness has operator norm equal to the number of independent rows. -/
theorem layer_gamma_norm {k L : ℕ} (hk : 0 < k) (hL : 0 < L) :
    ‖layerGamma k L‖ = (k : ℝ) := by
  rw [layerGamma, weightedAdvGamma_norm_eq _ _ _ _
    (negative_adversary_cube_actual_parity_witness k hk).1
    (fun _ => unit_row_gamma_hermitian L) (fun _ => unit_row_gamma_same_color),
    (negative_adversary_cube_actual_parity_witness k hk).2.1]
  simp [unit_row_gamma_norm hL]

/-- A single-coordinate Boolean filter is bounded by the maximum of the filter norms. -/
private theorem filter_norm_le_bound {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (input : X → Fin n → Bool) (M : Matrix X X ℂ) (i : Fin n) :
    ‖advFilter input M i‖ ≤ advFilterBound input M := by
  unfold advFilterBound
  have helper (l : List ℝ) (b z : ℝ) (hb : b ∈ l) : b ≤ l.foldl max z := by
    induction l generalizing z with
    | nil => simp at hb
    | cons a l ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | hb
      · have hbase (l' : List ℝ) (w : ℝ) : w ≤ l'.foldl max w := by
          induction l' generalizing w with
          | nil => rfl
          | cons c l' ih' => exact (le_max_left w c).trans (ih' _)
        exact (le_max_right z _).trans (hbase l _)
      · exact ih _ hb
  exact helper _ _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Filtering a row witness commutes with its scalar normalization. -/
private theorem answerFilter_unitRowGamma {L : ℕ} {A : Type} [DecidableEq A]
    (answer : Row L → A) :
    answerFilter (unitRowGamma L) answer = (L : ℂ)⁻¹ • answerFilter (rowGamma L) answer := by
  ext x y
  by_cases h : answer x = answer y <;> simp [answerFilter, unitRowGamma, h]

/-- When a query is localized to a row, the filtered composition uses the filtered outer cube
coordinate and the filtered inner witness for that row. -/
private theorem layer_filter_identity {k L : ℕ} {A : Type} [DecidableEq A]
    (p : Fin k) (answer : Row L → A) :
    answerFilter (layerGamma k L) (fun x => answer (x p)) =
      weightedAdvGamma (X := fun _ : Fin k => Row L) (fun _ x => x.2) advParity
        (advFilter id (advCubeGamma k) p)
        (Function.update (fun _ : Fin k => unitRowGamma L) p
          (answerFilter (unitRowGamma L) answer)) := by
  classical
  let G := fun _ : Fin k => unitRowGamma L
  let G' := Function.update G p (answerFilter (unitRowGamma L) answer)
  let K := fun i => Matrix.diagonal (fun _ : Row L => (‖G i‖ : ℂ)) + G i
  let K' := fun i => Matrix.diagonal (fun _ : Row L => (‖G' i‖ : ℂ)) + G' i
  ext x y
  let outer := advCubeGamma k (fun i => (x i).2) (fun i => (y i).2)
  have hrest : (∏ i ∈ Finset.univ.erase p, K' i (x i) (y i)) =
      ∏ i ∈ Finset.univ.erase p, K i (x i) (y i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [K', K, G', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hprod : (∏ i, K i (x i) (y i)) =
      K p (x p) (y p) * (∏ i ∈ Finset.univ.erase p, K i (x i) (y i)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm
  have hprod' : (∏ i, K' i (x i) (y i)) =
      K' p (x p) (y p) * (∏ i ∈ Finset.univ.erase p, K i (x i) (y i)) := by
    rw [← hrest]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm
  change (if answer (x p) ≠ answer (y p) then outer * (∏ i, K i (x i) (y i)) else 0) =
    (if (x p).2 ≠ (y p).2 then outer else 0) * (∏ i, K' i (x i) (y i))
  rw [hprod, hprod']
  by_cases hcolor : (x p).2 = (y p).2
  · by_cases ha : answer (x p) = answer (y p)
    · simp [ha, hcolor]
    · have hxy : x p ≠ y p := fun he => ha (congrArg answer he)
      simp [K, G, Matrix.add_apply, hxy, ha, hcolor, unit_row_gamma_same_color]
  · have hxy : x p ≠ y p := fun he => hcolor (congrArg Prod.snd he)
    by_cases ha : answer (x p) = answer (y p) <;>
      simp [K, G, K', G', Matrix.add_apply, hxy, ha, hcolor, answerFilter]

/-- For a coordinate responding to one row, the composed filter's norm is at most the
corresponding normalized row-filter norm. -/
theorem layer_filter_norm_le_row {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    {A : Type} [DecidableEq A] (p : Fin k) (answer : Row L → A) :
    ‖answerFilter (layerGamma k L) (fun x => answer (x p))‖ ≤
      ‖answerFilter (rowGamma L) answer‖ / (L : ℝ) := by
  classical
  let G' := Function.update (fun _ : Fin k => unitRowGamma L) p
    (answerFilter (unitRowGamma L) answer)
  have houter : (advFilter id (advCubeGamma k) p).IsHermitian :=
    weightedAdvFilter_isHermitian id _ (negative_adversary_cube_actual_parity_witness k hk).1 p
  have hfilter : (answerFilter (unitRowGamma L) answer).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro x y
    by_cases h : answer x = answer y
    · simp [answerFilter, h]
    · simpa [answerFilter, h, Ne.symm h] using (unit_row_gamma_hermitian L).apply x y
  have hinner (i : Fin k) : (G' i).IsHermitian := by
    by_cases hi : i = p
    · subst i
      simpa [G'] using hfilter
    · simpa [G', Function.update_of_ne hi] using unit_row_gamma_hermitian L
  have hzero (i : Fin k) (x y : Row L) (h : x.2 = y.2) : G' i x y = 0 := by
    by_cases hi : i = p
    · subst i
      simp [G', answerFilter, unit_row_gamma_same_color x y h]
    · simp [G', Function.update_of_ne hi, unit_row_gamma_same_color x y h]
  rw [layer_filter_identity, weightedAdvGamma_norm_eq _ _ _ G' houter hinner hzero]
  have hp : (∏ i, ‖G' i‖) = ‖answerFilter (unitRowGamma L) answer‖ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    simp only [G', Function.update_self]
    have hothers : (∏ i ∈ Finset.univ.erase p, ‖Function.update
        (fun _ : Fin k => unitRowGamma L) p
        (answerFilter (unitRowGamma L) answer) i‖) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [Function.update_of_ne (Finset.mem_erase.mp hi).1, unit_row_gamma_norm hL]
    rw [hothers, mul_one]
  rw [hp, answerFilter_unitRowGamma, norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv,
    mul_comm ‖answerFilter (rowGamma L) answer‖]
  calc
    _ ≤ 1 * ((L : ℝ)⁻¹ * ‖answerFilter (rowGamma L) answer‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (filter_norm_le_bound id (advCubeGamma k) p).trans_eq
        (negative_adversary_cube_actual_parity_witness k hk).2.2.1
    _ = _ := one_mul _

/-- A row-local alphabet coordinate with finitely many exceptional slots has the stated
filter norm. The alphabet is arbitrary and the exceptional responses may all differ. -/
theorem layer_filtered_norm_le {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    {A : Type} [DecidableEq A] (p : Fin k) (answer : Row L → A) (defaultValue : A)
    (left right : Finset (Fin L)) (hleft : ∀ i ∉ left, answer (i, false) = defaultValue)
    (hright : ∀ i ∉ right, answer (i, true) = defaultValue) :
    ‖answerFilter (layerGamma k L) (fun x => answer (x p))‖ ≤
      Real.sqrt (((left.card + right.card : ℕ) : ℝ) * L) / (L : ℝ) :=
  (layer_filter_norm_le_row hk hL p answer).trans
    (div_le_div_of_nonneg_right (row_filtered_norm_le answer defaultValue left right hleft hright)
      (Nat.cast_nonneg L))

/-- A coordinate that tests one slot/color record has filtered norm at most `sqrt L / L`. -/
theorem layer_bit_filtered_norm_le {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (a : Fin k × Row L) :
    ‖answerFilter (layerGamma k L) (fun x => rowInput x a)‖ ≤
      Real.sqrt L / (L : ℝ) :=
  calc
    _ ≤ ‖answerFilter (rowGamma L) (fun z : Row L => decide (z = a.2))‖ / (L : ℝ) :=
      layer_filter_norm_le_row hk hL a.1 (fun z : Row L => decide (z = a.2))
    _ ≤ _ := div_le_div_of_nonneg_right (row_bit_filtered_norm_le a.2) (Nat.cast_nonneg L)

/-- Taking a finite maximum preserves a nonnegative common upper bound on all filters. -/
private theorem filter_bound_le {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (input : X → Fin n → Bool) (M : Matrix X X ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖advFilter input M i‖ ≤ B) : advFilterBound input M ≤ B := by
  unfold advFilterBound
  have helper (l : List ℝ) (a : ℝ) (ha : a ≤ B) (hl : ∀ b ∈ l, b ≤ B) :
      l.foldl max a ≤ B := by
    induction l generalizing a with
    | nil => exact ha
    | cons b l ih =>
      apply ih _ (max_le ha (hl b List.mem_cons_self))
      exact fun c hc => hl c (List.mem_cons_of_mem b hc)
  apply helper _ _ hB
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact h i

/-- A unitary bounded-error query circuit computing parity of hidden row colors needs order
`k * sqrt L` Boolean queries, with the explicit error-dependent coefficient. The address map
can be any enumeration of the native row/slot/color addresses. -/
theorem layer_bit_query_lower_bound {k L n : ℕ} (hk : 0 < k) (hL : 0 < L)
    (address : Fin n → Fin k × Row L) (W : Type) [Fintype W] [DecidableEq W]
    (C : Circuit ((Fin n × Bool) × W)) (psi : QState ((Fin n × Bool) × W))
    (E : Finset ((Fin n × Bool) × W)) (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 2)
    (hC : IsUnitaryCircuit C) (hpsi : Normalized psi)
    (hsuccess : ∀ x : Rows k L, 1 - eps ≤ MeasureProb
      (Run (workspaceBitOracle (W := W) (fun i => rowInput x (address i))) C psi)
      (if colorParity x then E else Eᶜ)) :
    (1 - 2 * Real.sqrt (eps * (1 - eps))) * (k : ℝ) * Real.sqrt L ≤ 2 * QueryCount C := by
  let : Nonempty (Rows k L) := ⟨fun _ => (⟨0, hL⟩, false)⟩
  let input := fun (x : Rows k L) (a : Fin n) => rowInput x (address a)
  have hc := negative_adversary_actual_bounded_error_circuit_lower_bound
    (Rows k L) W n input (layerGamma k L) colorParity C psi E eps
    (layer_gamma_hermitian hk) (layer_gamma_same_output hk) hC hpsi he0 he1 hsuccess
  have hf : advFilterBound input (layerGamma k L) ≤ Real.sqrt L / (L : ℝ) :=
    filter_bound_le input _ (by positivity) (fun i => layer_bit_filtered_norm_le hk hL (address i))
  rw [layer_gamma_norm hk hL] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 2 * QueryCount C))
  have hs : Real.sqrt (L : ℝ) / (L : ℝ) * Real.sqrt L = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg L), div_self (by exact_mod_cast hL.ne')]
  have hm := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (L : ℝ))
  rwa [mul_assoc (2 * (QueryCount C : ℝ)), hs, mul_one] at hm

/-- Relabeling only the address register preserves the actual XOR bit oracle. -/
private theorem workspaceBitOracle_relabel_address {I J W : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    (e : I ≃ J) (f : I → Bool) :
    relabelGate ((e.prodCongr (Equiv.refl Bool)).prodCongr (Equiv.refl W))
        (workspaceBitOracle (W := W) f) =
      workspaceBitOracle (W := W) (f ∘ e.symm) := by
  ext ⟨⟨i, b⟩, w⟩ ⟨⟨j, c⟩, z⟩
  simp [relabelGate, workspaceBitOracle, Matrix.reindex_apply, Matrix.submatrix_apply,
    tensorGate_apply, BitOracleOn, permMatrix, BitFlip]

/-- The bounded-error lower bound applies directly to circuits whose address register is the
native product of a row, a slot and a color. The final event and query count are unchanged by
the address relabeling used to apply the finite-index adversary theorem. -/
theorem layer_native_bit_query_lower_bound {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (W : Type) [Fintype W] [DecidableEq W]
    (C : Circuit (((Fin k × Row L) × Bool) × W))
    (psi : QState (((Fin k × Row L) × Bool) × W))
    (E : Finset (((Fin k × Row L) × Bool) × W))
    (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 2)
    (hC : IsUnitaryCircuit C) (hpsi : Normalized psi)
    (hsuccess : ∀ x : Rows k L, 1 - eps ≤ MeasureProb
      (Run (workspaceBitOracle (W := W) (rowInput x)) C psi)
      (if colorParity x then E else Eᶜ)) :
    (1 - 2 * Real.sqrt (eps * (1 - eps))) * (k : ℝ) * Real.sqrt L ≤ 2 * QueryCount C := by
  classical
  let e := Fintype.equivFin (Fin k × Row L)
  let basis := (e.prodCongr (Equiv.refl Bool)).prodCongr (Equiv.refl W)
  have hcomp : (Eᶜ).map basis.toEmbedding = (E.map basis.toEmbedding)ᶜ := by
    ext b
    obtain ⟨a, rfl⟩ := basis.surjective b
    simp
  have hresources := relabelCircuit_legality_resources basis C
  have h := layer_bit_query_lower_bound hk hL e.symm W (relabelCircuit basis C)
    (relabelState basis psi) (E.map basis.toEmbedding) eps he0 he1
    (hresources.1.mpr hC) (normalized_relabelState basis hpsi) ?_
  · rwa [hresources.2.1] at h
  · intro x
    have hread := (run_relabelCircuit_readout basis
      (workspaceBitOracle (W := W) (rowInput x)) C psi (if colorParity x then E else Eᶜ)).2
    rw [show relabelGate basis (workspaceBitOracle (W := W) (rowInput x)) =
        workspaceBitOracle (W := W) (fun i => rowInput x (e.symm i)) from
      workspaceBitOracle_relabel_address e (rowInput x)] at hread
    cases hp : colorParity x
    · simp only [hp, Bool.false_eq_true, ite_false, hcomp] at hread ⊢
      rw [hread]
      simpa only [hp, Bool.false_eq_true, ite_false] using hsuccess x
    · simp only [hp, ite_true] at hread ⊢
      rw [hread]
      simpa only [hp, ite_true] using hsuccess x

/-- At error at most one third, the native bit-query count is at least
`k * sqrt L / 40`. -/
theorem layer_native_bit_query_lower_bound_one_third {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (W : Type) [Fintype W] [DecidableEq W]
    (C : Circuit (((Fin k × Row L) × Bool) × W))
    (psi : QState (((Fin k × Row L) × Bool) × W))
    (E : Finset (((Fin k × Row L) × Bool) × W))
    (hC : IsUnitaryCircuit C) (hpsi : Normalized psi)
    (hsuccess : ∀ x : Rows k L, 2 / 3 ≤ MeasureProb
      (Run (workspaceBitOracle (W := W) (rowInput x)) C psi)
      (if colorParity x then E else Eᶜ)) :
    (k : ℝ) * Real.sqrt L / 40 ≤ QueryCount C := by
  have h := layer_native_bit_query_lower_bound hk hL W C psi E (1 / 3)
    (by norm_num) (by norm_num) hC hpsi (by norm_num; exact hsuccess)
  rw [show (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 by norm_num] at h
  have hroot : Real.sqrt (2 / 9 : ℝ) ≤ 19 / 40 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hc : (1 / 20 : ℝ) ≤ 1 - 2 * Real.sqrt (2 / 9) := by linarith
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k))
    (Real.sqrt_nonneg (L : ℝ))
  nlinarith

end Qatlib.Concepts.AdversaryBounds.WeightedAdvComp.HiddenRowParity
