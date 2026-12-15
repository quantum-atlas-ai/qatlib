/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Qatlib.Concepts.Search.Walks.WalkSearch.TwoLevelLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted swap compression with a dummy coordinate

An ordering of the labels orients each off-diagonal edge. One amplitude carries the
edge phase and the other is real, so their swapped inner product has the prescribed
complex phase even for negative real edges. Positive weights and a positive weighted
row bound determine the squared moduli. An extra label in each register allows the
unused mass of each column to be filled without contributing to the swap compression.

The construction covers the weighted Gram states and lazy scaling of [Childs2010],
Eqs. (4)–(6) and (24)–(27), and the nonnegative Perron row factors in
[FarhiGoldstoneGutmann2008], Claim 8.
The weights are explicit inputs. The result gives a finite-dimensional isometry and
its compression, with no state-preparation or oracle cost assertion.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Concepts.WalkSearch.TwoLevelLower (SwapGate)

namespace Qatlib.Concepts.WalkSimulation.SwapGram

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The weighted sum of the absolute entries in a row of the Hamiltonian. -/
def weightedRow (H : Matrix ι ι ℂ) (d : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ‖H i j‖ * d j

/-- The squared modulus assigned to an original label at mixing parameter `η`. -/
def edgeMass (H : Matrix ι ι ℂ) (d : ι → ℝ) (C η : ℝ) (i j : ι) : ℝ :=
  η * (‖H i j‖ * d j) / (C * d i)

/-- The conjugated unit phase on one orientation of an edge, with unit phase on zero
entries and on the opposite orientation. -/
def edgePhase (H : Matrix ι ι ℂ) (i j : ι) : ℂ :=
  if j < i ∧ H i j ≠ 0 then conj (H i j) / (‖H i j‖ : ℂ) else 1

/-- The amplitude on an original label is the square root of its mass times its edge phase. -/
def edgeAmplitude (H : Matrix ι ι ℂ) (d : ι → ℝ) (C η : ℝ) (i j : ι) : ℂ :=
  (Real.sqrt (edgeMass H d C η i j) : ℂ) * edgePhase H i j

/-- The column indexed by `i` has first register fixed at `some i`. Its second register
has the edge amplitudes on original labels and the square root of the remaining mass
on `none`. -/
def embedding (H : Matrix ι ι ℂ) (d : ι → ℝ) (C η : ℝ) :
    Matrix (Option ι × Option ι) ι ℂ :=
  Matrix.of fun (a, b) i =>
    if a = some i then
      match b with
      | some j => edgeAmplitude H d C η i j
      | none => (Real.sqrt (1 - ∑ j, edgeMass H d C η i j) : ℂ)
    else 0

variable {H : Matrix ι ι ℂ} {d : ι → ℝ} {C η : ℝ}

omit [Fintype ι] [LinearOrder ι] in
/-- Positive weights and scale and a nonnegative mixing parameter give nonnegative edge mass. -/
theorem edgeMass_nonneg (hd : ∀ i, 0 < d i) (hC : 0 < C) (hη : 0 ≤ η) (i j : ι) :
    0 ≤ edgeMass H d C η i j :=
  div_nonneg (mul_nonneg hη (mul_nonneg (norm_nonneg _) (hd j).le))
    (mul_pos hC (hd i)).le

omit [LinearOrder ι] in
/-- The total mass on original labels is the weighted row sum times the mixing parameter,
divided by the scale and the source weight. -/
theorem sum_edgeMass (i : ι) :
    ∑ j, edgeMass H d C η i j = η * weightedRow H d i / (C * d i) := by
  simp only [edgeMass, weightedRow, Finset.sum_div, Finset.mul_sum]

omit [Fintype ι] in
/-- Every edge phase has modulus one, including at zero entries. -/
theorem norm_edgePhase (i j : ι) : ‖edgePhase H i j‖ = 1 := by
  unfold edgePhase
  split
  · rename_i h
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h.2)
  · simp

omit [Fintype ι] in
/-- The squared Euclidean modulus of each edge amplitude is its assigned mass. -/
theorem norm_edgeAmplitude_sq (hd : ∀ i, 0 < d i) (hC : 0 < C) (hη : 0 ≤ η) (i j : ι) :
    ‖edgeAmplitude H d C η i j‖ ^ 2 = edgeMass H d C η i j := by
  rw [edgeAmplitude, norm_mul, norm_edgePhase, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (edgeMass_nonneg hd hC hη i j)

omit [Fintype ι] in
/-- On nonnegative real entries the amplitude reduces to the real weighted square-root factor. -/
theorem edgeAmplitude_of_nonneg_real (i j : ι) {x : ℝ} (hx : 0 ≤ x)
    (hij : H i j = (x : ℂ)) :
    edgeAmplitude H d C η i j = (Real.sqrt (η * (x * d j) / (C * d i)) : ℂ) := by
  have hp : edgePhase H i j = 1 := by
    unfold edgePhase
    split
    · rename_i h
      have hx' : x ≠ 0 := by
        intro he
        exact h.2 (by simp [hij, he])
      rw [hij, Complex.conj_ofReal, Complex.norm_of_nonneg hx]
      exact div_self (by exact_mod_cast hx')
    · rfl
  simp only [edgeAmplitude, hp, mul_one, edgeMass, hij, Complex.norm_of_nonneg hx]

omit [Fintype ι] in
/-- In the chosen forward orientation the phase product recovers the matrix entry
after multiplication by its modulus. -/
private theorem edgePhase_mul_of_lt (hH : H.IsHermitian) {i j : ι} (hij : i < j) :
    (‖H i j‖ : ℂ) * (conj (edgePhase H i j) * edgePhase H j i) = H i j := by
  have hs : conj (H j i) = H i j := hH.apply i j
  have hn : ‖H j i‖ = ‖H i j‖ := by rw [← hs, Complex.norm_conj]
  by_cases hz : H j i = 0
  · simp [edgePhase, hz, ← hs]
  · have hnorm : (‖H j i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have he1 : edgePhase H i j = 1 := by
      unfold edgePhase
      exact ite_eq_right fun h => not_lt_of_ge hij.le h.1
    have he2 : edgePhase H j i = conj (H j i) / (‖H j i‖ : ℂ) := by
      unfold edgePhase
      exact ite_eq_left ⟨hij, hz⟩
    rw [he1, he2]
    simp only [map_one, one_mul, ← hn, hs]
    field_simp

omit [Fintype ι] in
/-- The paired phases recover each Hermitian entry from its modulus, provided the
diagonal entries are real and nonnegative. -/
private theorem edgePhase_mul (hH : H.IsHermitian) (hdiag : ∀ i, 0 ≤ (H i i).re)
    (i j : ι) :
    (‖H i j‖ : ℂ) * (conj (edgePhase H i j) * edgePhase H j i) = H i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact edgePhase_mul_of_lt hH hij
  · have hs : conj (H i i) = H i i := hH.apply i i
    have him : (H i i).im = 0 := by
      have he := congrArg Complex.im hs
      simp only [Complex.conj_im] at he
      linarith
    have hr : H i i = ((H i i).re : ℂ) := Complex.ext rfl (by simpa using him)
    have hn : ‖H i i‖ = (H i i).re :=
      (congrArg norm hr).trans (Complex.norm_of_nonneg (hdiag i))
    simpa [edgePhase, hn] using hr.symm
  · have hs : conj (H i j) = H j i := hH.apply j i
    have hn : ‖H j i‖ = ‖H i j‖ := by rw [← hs, Complex.norm_conj]
    have he := congrArg conj (edgePhase_mul_of_lt hH hji)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, hn] at he
    rw [mul_comm (conj (edgePhase H i j)) (edgePhase H j i), he, ← hs, Complex.conj_conj]

omit [Fintype ι] in
/-- The two oriented edge amplitudes have the prescribed swapped product, with
the weight ratios cancelling and the Hamiltonian scaled by `η / C`. -/
theorem conj_edgeAmplitude_mul_swap (hH : H.IsHermitian) (hdiag : ∀ i, 0 ≤ (H i i).re)
    (hd : ∀ i, 0 < d i) (hC : 0 < C) (hη : 0 ≤ η) (i j : ι) :
    conj (edgeAmplitude H d C η i j) * edgeAmplitude H d C η j i =
      ((η / C : ℝ) : ℂ) * H i j := by
  have hs : conj (H i j) = H j i := hH.apply j i
  have hn : ‖H j i‖ = ‖H i j‖ := by rw [← hs, Complex.norm_conj]
  have hprod : edgeMass H d C η i j * edgeMass H d C η j i =
      (η * ‖H i j‖ / C) ^ 2 := by
    unfold edgeMass
    rw [hn]
    field_simp [(hd i).ne', (hd j).ne', hC.ne']
  have hroot : Real.sqrt (edgeMass H d C η i j) * Real.sqrt (edgeMass H d C η j i) =
      η * ‖H i j‖ / C := by
    rw [← Real.sqrt_mul (edgeMass_nonneg hd hC hη i j), hprod,
      Real.sqrt_sq (div_nonneg (mul_nonneg hη (norm_nonneg _)) hC.le)]
  simp only [edgeAmplitude, map_mul, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (edgeMass H d C η i j) * Real.sqrt (edgeMass H d C η j i) : ℝ) : ℂ) *
          (conj (edgePhase H i j) * edgePhase H j i) := by push_cast; ring
    _ = ((η / C : ℝ) : ℂ) *
          ((‖H i j‖ : ℂ) * (conj (edgePhase H i j) * edgePhase H j i)) := by
        rw [hroot]; push_cast; ring
    _ = _ := by rw [edgePhase_mul hH hdiag]

omit [LinearOrder ι] in
/-- The weighted row bound leaves a nonnegative dummy deficit for every column at
every mixing parameter in the unit interval. -/
theorem sum_edgeMass_le_one (hd : ∀ i, 0 < d i) (hC : 0 < C)
    (hrow : ∀ i, weightedRow H d i ≤ C * d i) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (i : ι) :
    ∑ j, edgeMass H d C η i j ≤ 1 := by
  rw [sum_edgeMass, div_le_iff₀ (mul_pos hC (hd i)), one_mul]
  exact (mul_le_mul_of_nonneg_left (hrow i) hη).trans
    (mul_le_of_le_one_left (mul_pos hC (hd i)).le hη₁)

/-- For a supplied positive Perron vector, each original-label row has Euclidean
mass squared `η`. At `η = 1` the dummy deficit is zero. -/
theorem sum_norm_edgeAmplitude_sq_of_perron (hd : ∀ i, 0 < d i) (hC : 0 < C)
    (hperron : ∀ i, weightedRow H d i = C * d i) (hη : 0 ≤ η) (i : ι) :
    ∑ j, ‖edgeAmplitude H d C η i j‖ ^ 2 = η := by
  simp only [norm_edgeAmplitude_sq hd hC hη]
  rw [sum_edgeMass, hperron i, mul_div_cancel_right₀ _ (mul_pos hC (hd i)).ne']

/-- The embedded columns are orthonormal. Different columns have disjoint first-register
support, and the dummy amplitude fills the unused mass of each column. -/
theorem embedding_isometry (hd : ∀ i, 0 < d i) (hC : 0 < C)
    (hrow : ∀ i, weightedRow H d i ≤ C * d i) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    (embedding H d C η)ᴴ * embedding H d C η = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    simp only [reduceIte]
    rw [Finset.sum_eq_single (some i)]
    · simp only [Matrix.conjTranspose_apply, ← starRingEnd_apply, embedding, Matrix.of_apply,
        ite_true,
        Fintype.sum_option, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sq_sqrt (sub_nonneg.mpr (sum_edgeMass_le_one hd hC hrow hη hη₁ i))]
      simp only [norm_edgeAmplitude_sq hd hC hη, ← Complex.ofReal_sum,
        ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
    · intro a _ ha
      simp [embedding, ha]
    · simp
  · simp only [hij, reduceIte]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a = some i
    · have hb : a ≠ some j := by simpa [ha] using hij
      simp [embedding, hb]
    · simp [embedding, ha]

/-- Left multiplication by the register swap exchanges the row coordinates of
a rectangular matrix. -/
private theorem swap_mul_apply (M : Matrix (Option ι × Option ι) ι ℂ)
    (p : Option ι × Option ι) (j : ι) :
    (SwapGate * M : Matrix (Option ι × Option ι) ι ℂ) p j = M p.swap j :=
  congrFun (Qatlib.Concepts.WalkSearch.TwoLevelLower.applyGate_swapGate (fun q => M q j)) p

/-- Compression of the full register swap gives `(η / C) • H`. In particular `η = 1`
gives the normalized Hamiltonian, and the dummy coordinate contributes zero. -/
theorem embedding_swap_compression (hH : H.IsHermitian) (hdiag : ∀ i, 0 ≤ (H i i).re)
    (hd : ∀ i, 0 < d i) (hC : 0 < C) (hη : 0 ≤ η) :
    (embedding H d C η)ᴴ * SwapGate * embedding H d C η =
      ((η / C : ℝ) : ℂ) • H := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, swap_mul_apply]
  rw [Finset.sum_eq_single (some i)]
  · rw [Finset.sum_eq_single (some j)]
    · simpa [embedding] using conj_edgeAmplitude_mul_swap hH hdiag hd hC hη i j
    · intro b _ hb
      simp [embedding, hb]
    · simp
  · intro a _ ha
    simp [embedding, ha]
  · simp

/-- The compression is a contraction in the operator norm induced by the Euclidean
norm. One bound applies to the whole space, including all coherent superpositions. -/
theorem norm_scaled_hamiltonian_le_one [Nonempty ι] (hH : H.IsHermitian)
    (hdiag : ∀ i, 0 ≤ (H i i).re) (hd : ∀ i, 0 < d i) (hC : 0 < C)
    (hrow : ∀ i, weightedRow H d i ≤ C * d i) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    ‖((η / C : ℝ) : ℂ) • H‖ ≤ 1 := by
  let T := embedding H d C η
  let S : Matrix (Option ι × Option ι) (Option ι × Option ι) ℂ := SwapGate
  have hT : ‖T‖ = 1 := by
    have hs := l2_opNorm_conjTranspose_mul_self T
    rw [show Tᴴ * T = 1 from embedding_isometry hd hC hrow hη hη₁, norm_one] at hs
    exact (mul_self_inj_of_nonneg (norm_nonneg T) zero_le_one).mp (by simpa using hs.symm)
  have hS : ‖S‖ = 1 :=
    CStarRing.norm_of_mem_unitary Qatlib.Concepts.WalkSearch.TwoLevelLower.swapGate_unitary
  rw [← embedding_swap_compression hH hdiag hd hC hη]
  change ‖Tᴴ * S * T‖ ≤ 1
  calc
    _ ≤ ‖Tᴴ * S‖ * ‖T‖ := l2_opNorm_mul _ _
    _ ≤ (‖Tᴴ‖ * ‖S‖) * ‖T‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg T)
    _ = 1 := by rw [l2_opNorm_conjTranspose, hT, hS, mul_one, mul_one]

end Qatlib.Concepts.WalkSimulation.SwapGram
