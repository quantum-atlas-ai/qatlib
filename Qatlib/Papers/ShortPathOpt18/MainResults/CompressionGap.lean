/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ShortPathOpt18.MainResults.SourceModel
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-!
# Compression bounds for the short path

[Hastings2018ShortPath], Lemmas 5 and 6 and Theorem 3, use the compression of
the short-path Hamiltonian to the orthogonal complement of a computational
basis vector. A variational argument transports the compression bound along
the path. Rank-one interlacing controls the spectral gap even when the
Hamiltonian couples the reference vector to its complement.

The statements use real symmetric finite matrices and the Euclidean inner
product. The overlap and running-time estimates lie outside their scope.

* [Fixed source](https://arxiv.org/abs/1802.10124v3)
-/

noncomputable section

open scoped BigOperators
open Matrix Module.End
open Qatlib.Papers.ShortPathOpt18.MainResults

namespace Qatlib.Papers.ShortPathOpt18.MainResults

/-- A lower bound on the quadratic form of the compression to vectors with
zero amplitude at the reference configuration. -/
def ComplementLowerBound {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ)
    (ref : ι) (L : ℝ) : Prop :=
  ∀ x : ι → ℝ, x ref = 0 → L * (x ⬝ᵥ x) ≤ x ⬝ᵥ H.mulVec x

/-- The squared Euclidean length of a nonzero amplitude vector is positive. -/
private theorem dot_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [show x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 by simpa [dotProduct, pow_two] using h.symm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hx))

/-- Symmetry of the bilinear form of a real Hermitian matrix. -/
private theorem form_symm {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (x y : ι → ℝ) : x ⬝ᵥ H.mulVec y = y ⬝ᵥ H.mulVec x := by
  have ht : H.transpose = H := by simpa using hH.eq
  simpa only [ht] using dotProduct_transpose_mulVec H x y

/-- The bottom of the Rayleigh quotient is attained by a nonzero eigenvector. -/
private theorem exists_bottom_eigenpair {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ E g, IsEigenpair H g E ∧ ∀ x : ι → ℝ, E * (x ⬝ᵥ x) ≤ x ⬝ᵥ H.mulVec x := by
  classical
  let T := H.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let C := hT.toSelfAdjoint.val
  let E := ⨅ x : {x : EuclideanSpace ℝ ι // x ≠ 0}, C.rayleighQuotient x
  have he : HasEigenvalue T E := hT.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨g, hg⟩ := he.exists_hasEigenvector
  obtain ⟨hge, hgn⟩ := hasEigenvector_iff.mp hg
  refine ⟨E, g.ofLp, ⟨by simpa using hgn, ?_⟩, ?_⟩
  · exact congrArg WithLp.ofLp (mem_eigenspace_iff.mp hge)
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv : v ≠ 0 := by simpa [v] using hx
    have hb : BddBelow (Set.range fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
        C.rayleighQuotient x) :=
      ⟨-‖C‖, fun _ ⟨u, hu⟩ => hu ▸ (abs_le.mp (C.rayleighQuotient_le_norm u)).1⟩
    have hle : E ≤ C.rayleighQuotient v := ciInf_le hb ⟨v, hv⟩
    have hquotient : C.rayleighQuotient v = (x ⬝ᵥ H.mulVec x) / (x ⬝ᵥ x) := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
      change (x ⬝ᵥ H.mulVec x) / (∑ i, x i ^ 2) = _
      simp [dotProduct, pow_two]
    exact (le_div_iff₀ (dot_self_pos hx)).mp (hle.trans_eq hquotient)

/-- Rank-one compression gap bound from [Hastings2018ShortPath], Lemma 6.
If the compression is bounded below above the reference diagonal entry, a
ground eigenvector has energy at most that entry and every nonzero eigenvector
orthogonal to it has energy at least the compression lower bound. -/
theorem gap_of_complement_lower_bound {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (ref : ι) {L : ℝ}
    (hL : ComplementLowerBound H ref L) (hstrict : H ref ref < L) :
    ∃ E g, IsEigenpair H g E ∧ E ≤ H ref ref ∧
      (∀ v F, IsEigenpair H v F → g ⬝ᵥ v = 0 → L ≤ F) ∧
      HasSpectralGap H E (L - H ref ref) := by
  classical
  let : Nonempty ι := ⟨ref⟩
  obtain ⟨E, g, hg, hmin⟩ := exists_bottom_eigenpair hH
  have hgpos := dot_self_pos hg.1
  have hE : E ≤ H ref ref := by
    simpa [single_dotProduct, mulVec_single_one] using hmin (Pi.single ref 1)
  have hgq : g ⬝ᵥ H.mulVec g = E * (g ⬝ᵥ g) := by
    simp only [hg.2, dotProduct_smul, smul_eq_mul]
  have hgref : g ref ≠ 0 := by
    intro hz
    have hb := hL g hz
    rw [hgq] at hb
    exact (not_lt_of_ge ((mul_le_mul_iff_left₀ hgpos).mp hb)) (hE.trans_lt hstrict)
  have hground : IsGroundEnergy H E := by
    refine ⟨⟨g, hg⟩, fun v F hv => (mul_le_mul_iff_left₀ (dot_self_pos hv.1)).mp ?_⟩
    simpa only [hv.2, dotProduct_smul, smul_eq_mul] using hmin v
  have horth : ∀ v F, IsEigenpair H v F → g ⬝ᵥ v = 0 → L ≤ F := by
    intro v F hv hgv
    by_contra! hF
    have hvpos := dot_self_pos hv.1
    have hvg : v ⬝ᵥ g = 0 := (dotProduct_comm _ _).trans hgv
    let w := g ref • v - v ref • g
    have hwref : w ref = 0 := by simp [w, mul_comm]
    have hw := hL w hwref
    simp only [w, mulVec_sub, mulVec_smul, hv.2, hg.2, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hgv, hvg, smul_eq_mul, mul_zero, sub_zero,
      zero_sub] at hw
    have hvlt : 0 < g ref ^ 2 * ((L - F) * (v ⬝ᵥ v)) :=
      mul_pos (sq_pos_of_ne_zero hgref) (mul_pos (sub_pos.mpr hF) hvpos)
    have hgge : 0 ≤ v ref ^ 2 * ((L - E) * (g ⬝ᵥ g)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hE.trans hstrict.le)) hgpos.le)
    nlinarith only [hvlt, hgge, hw]
  refine ⟨E, g, hg, hE, horth, hground, ?_⟩
  intro v F hv hEF
  have hs := form_symm hH g v
  rw [hg.2, hv.2, dotProduct_smul, dotProduct_smul, dotProduct_comm v g] at hs
  change F * (g ⬝ᵥ v) = E * (g ⬝ᵥ v) at hs
  have hz : g ⬝ᵥ v = 0 := by
    by_contra hn
    exact hEF.ne (mul_right_cancel₀ hn hs.symm)
  linarith [horth v F hv hz]

/-- Entrywise absolute values preserve the squared Euclidean length. -/
private theorem abs_dot_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = x ⬝ᵥ x := by
  simp [dotProduct, ← sq, sq_abs]

/-- Quadratic form of a diagonal matrix minus a scalar multiple of a driver. -/
private theorem path_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (energy : ι → ℝ) (A : Matrix ι ι ℝ) (s : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (diagonal energy - s • A).mulVec x =
      (∑ i, energy i * x i ^ 2) - s * ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  congr 1
  · simp only [dotProduct, mulVec_diagonal, pow_two]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A compression lower bound at the later point of a path with an entrywise
nonnegative driver also holds at every earlier nonnegative path parameter.
This proves the variational monotonicity used in [Hastings2018ShortPath], Lemma 5. -/
theorem complement_lower_bound_of_later {ι : Type*} [Fintype ι] [DecidableEq ι]
    (energy : ι → ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (ref : ι) {s t L : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hL : ComplementLowerBound (diagonal energy - t • A) ref L) :
    ComplementLowerBound (diagonal energy - s • A) ref L := by
  intro x hx
  have h := hL (fun i => |x i|) (by simp [hx])
  rw [abs_dot_self, path_form] at h
  rw [path_form]
  simp only [sq_abs] at h
  have hsum : (∑ i, ∑ j, A i j * (x i * x j)) ≤
      ∑ i, ∑ j, A i j * (|x i| * |x j|) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) (hA i j)
  have habs : 0 ≤ ∑ i, ∑ j, A i j * (|x i| * |x j|) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hA i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hsum hs, mul_le_mul_of_nonneg_right hst habs]

/-- Powers of the hypercube adjacency matrix have nonnegative entries. -/
private theorem xMatrix_pow_nonneg (N K : ℕ) (i j : Config N) :
    0 ≤ (xMatrix N ^ K) i j := by
  induction K generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ K ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (ih i a) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)

/-- Hypercube adjacency is symmetric because every single-spin flip is an involution. -/
private theorem xMatrix_hermitian (N : ℕ) : (xMatrix N).IsHermitian := by
  ext i j
  change (∑ k : Fin N, if i = bitFlip k j then (1 : ℝ) else 0) =
    ∑ k : Fin N, if j = bitFlip k i then (1 : ℝ) else 0
  refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  constructor <;> intro h <;> rw [h, bitFlip_involutive]

/-- A positive terminal compression margin bounds the spectral gap uniformly
along the short path. Every eigenvector orthogonal to the ground eigenvector
has energy at least the terminal compression lower bound. A margin of one half
gives [Hastings2018ShortPath], Theorem 3(1), independently of the moment bound
used for the overlap conclusion. -/
theorem short_path_gap_of_terminal_compression {N : ℕ} (energy : Config N → ℝ) (ref : Config N)
    {B δ : ℝ} (hB : 0 ≤ B) (K : ℕ) (hδ : 0 < δ)
    (hL : ComplementLowerBound (hsMatrix energy B K 1) ref (energy ref + δ)) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ E, E ≤ energy ref ∧
      HasSpectralGap (hsMatrix energy B K s) E δ ∧
      ∃ g, IsEigenpair (hsMatrix energy B K s) g E ∧
        ∀ v F, IsEigenpair (hsMatrix energy B K s) v F → g ⬝ᵥ v = 0 →
          energy ref + δ ≤ F := by
  intro s hs
  let A := (B * ((N : ℝ) ^ K)⁻¹) • xMatrix N ^ K
  have hA : ∀ i j, 0 ≤ A i j := fun i j =>
    mul_nonneg (mul_nonneg hB (by positivity)) (xMatrix_pow_nonneg N K i j)
  have hpath (t : ℝ) : hsMatrix energy B K t = diagonal energy - t • A := by
    simp [hsMatrix, hzMatrix, A, smul_smul, mul_assoc]
  have hHs : (hsMatrix energy B K s).IsHermitian := by
    rw [hpath]
    exact (isHermitian_diagonal _).sub
      ((((xMatrix_hermitian N).pow K).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _))
  have hcomp : ComplementLowerBound (hsMatrix energy B K s) ref (energy ref + δ) := by
    rw [hpath] at hL ⊢
    exact complement_lower_bound_of_later energy hA ref hs.1 hs.2 hL
  have hdiag : (hsMatrix energy B K s) ref ref ≤ energy ref := by
    rw [hpath]
    simpa using mul_nonneg hs.1 (hA ref ref)
  obtain ⟨E, g, hg, hE, horth, hgap⟩ :=
    gap_of_complement_lower_bound hHs ref hcomp (by linarith)
  exact ⟨E, hE.trans hdiag, ⟨hgap.1, fun v F hv hEF =>
    by linarith [hgap.2 v F hv hEF]⟩, g, hg, horth⟩

end Qatlib.Papers.ShortPathOpt18.MainResults
