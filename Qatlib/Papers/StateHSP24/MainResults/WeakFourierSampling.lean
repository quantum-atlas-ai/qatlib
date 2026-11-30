/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weak Fourier sampling of state orbits

For a finite group acting unitarily on an input state, the probability of a Fourier label
is the sum of the squared Hilbert space norms of its coefficient vectors. We derive the
character formula, its coset form for a subgroup fixing the input, and the pointwise
exponential approximation to the ideal HSP weight under an overlap gap. Tensor copies
are represented by their amplitudes in the product basis. The results concern the
state-level analysis in [BoulandGiurgicaTironWright2024], Facts 3.2 and 3.3, of the
[StateHSP paper](https://arxiv.org/abs/2410.12706v1), without gate or depth counts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.StateHSP24.MainResults

open scoped BigOperators ComplexConjugate InnerProductSpace
open Complex

variable {G E ι : Type*} [Group G] [Fintype G]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [Fintype ι] [DecidableEq ι]

/-- The amplitudes of a tensor power in the product basis of the copies. -/
def tensorCopies {I : Type*} (t : ℕ) (v : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (Fin t → I) :=
  WithLp.toLp 2 fun x => ∏ k, v (x k)

/-- The Hilbert space overlap of two tensor powers is the power of the one-copy overlap. -/
theorem tensor_copies_inner {I : Type*} [Fintype I] (t : ℕ)
    (u v : EuclideanSpace ℂ I) :
    ⟪tensorCopies t u, tensorCopies t v⟫_ℂ = ⟪u, v⟫_ℂ ^ t := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensorCopies,
    map_prod, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _ : Fin t, ∑ i : I, v i * conj (u i) :=
      (Fintype.prod_sum (fun (_ : Fin t) (i : I) => v i * conj (u i))).symm
    _ = _ := by simp

/-- Trace of the label representation in its standard orthonormal basis. -/
def labelCharacter (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι))
    (g : G) : ℂ :=
  ∑ j, ⟪EuclideanSpace.single j (1 : ℂ), ρ g (EuclideanSpace.single j 1)⟫_ℂ

/-- The squared norm of the Fourier block with matrix indices ranging over the label basis.
The Fourier transform and uniform group preparation give the coefficient `d/|G|²`.
When the representation is an irreducible Fourier label, this is its Born probability. -/
def weakFourierProbability (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι))
    (v : G → E) : ℝ :=
  (Fintype.card ι : ℝ) / (Fintype.card G : ℝ)^2 *
    ∑ j, ∑ i, ‖∑ g, (ρ g (EuclideanSpace.single j 1) i) • v g‖^2

omit [Fintype G] in
/-- Moving both arguments of an orbit overlap by the same unitary preserves the overlap. -/
private theorem orbit_inner (R : G →* (E ≃ₗᵢ[ℂ] E)) (v : E) (x y : G) :
    ⟪R x v, R y v⟫_ℂ = ⟪v, R (x⁻¹ * y) v⟫_ℂ := by
  have h : R x * R (x⁻¹ * y) = R y := by rw [← map_mul]; simp
  calc
    _ = ⟪R x v, (R x * R (x⁻¹ * y)) v⟫_ℂ := by rw [h]
    _ = _ := (R x).inner_map_map v _

/-- The Hilbert space norm of a Fourier block reduces to a character average whenever
the orbit Gram matrix depends only on the relative group element. -/
theorem weak_fourier_probability_eq
    (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι))
    (v : G → E) (a : G → ℂ) (hv : ∀ x y, ⟪v x, v y⟫_ℂ = a (x⁻¹ * y)) :
    weakFourierProbability ρ v =
      (Fintype.card ι : ℝ) / (Fintype.card G : ℝ) *
        (∑ g, labelCharacter ρ g * a g).re := by
  have hsum (x : G) (f : G → ℂ) : (∑ y, f (x⁻¹ * y)) = ∑ g, f g :=
    Equiv.sum_comp (Equiv.mulLeft x⁻¹) f
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold weakFourierProbability
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hv]
  let term (j i : ι) (x y : G) : ℂ :=
    conj (ρ x (EuclideanSpace.single j 1) i) * (ρ y (EuclideanSpace.single j 1) i * a (x⁻¹ * y))
  have h :
      (∑ j, ∑ i, ∑ x, ∑ y, term j i x y) =
        (Fintype.card G : ℂ) * ∑ g, labelCharacter ρ g * a g := by
    calc
      _ = ∑ p : ι × ι, ∑ q : G × G, term p.1 p.2 q.1 q.2 := by
        simp [Fintype.sum_prod_type]
      _ = ∑ q : G × G, ∑ p : ι × ι, term p.1 p.2 q.1 q.2 := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ j, ∑ i, term j i x y := by simp [Fintype.sum_prod_type]
      _ = ∑ x, ∑ y, labelCharacter ρ (x⁻¹ * y) * a (x⁻¹ * y) := by
        congr 1
        funext x
        congr 1
        funext y
        simp_rw [term, ← mul_assoc, mul_comm (conj _), ← Finset.sum_mul]
        change (∑ j, ⟪ρ x (EuclideanSpace.single j 1), ρ y (EuclideanSpace.single j 1)⟫_ℂ) *
          a (x⁻¹ * y) = _
        simp_rw [orbit_inner, labelCharacter]
      _ = _ := by
        simp_rw [hsum _ (fun g => labelCharacter ρ g * a g)]
        simp [nsmul_eq_mul]
  change (Fintype.card ι : ℝ) / (Fintype.card G : ℝ)^2 *
      (∑ j, ∑ i, (∑ x, ∑ y, term j i x y).re) = _
  simp_rw [← Complex.re_sum]
  rw [h, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  field_simp [hcard]

/-- For a unitary orbit with subgroup invariance, the weak Fourier label probability is
the sum of the character times the overlap over left cosets and subgroup elements. -/
theorem weak_fourier_probability_cosets
    (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι))
    (R : G →* (E ≃ₗᵢ[ℂ] E)) (ψ : E) (H : Subgroup G) [Fintype H]
    [Fintype (G ⧸ H)] (rep : G ⧸ H → G)
    (hreps : ∀ c, (rep c : G ⧸ H) = c)
    (hfix : ∀ h : H, R h ψ = ψ) :
    weakFourierProbability ρ (fun g => R g ψ) =
      (Fintype.card ι : ℝ) / (Fintype.card G : ℝ) *
        (∑ c, ∑ h : H, labelCharacter ρ (rep c * h) * ⟪ψ, R (rep c) ψ⟫_ℂ).re := by
  rw [weak_fourier_probability_eq ρ _ (fun g => ⟪ψ, R g ψ⟫_ℂ) (orbit_inner R ψ)]
  have hquot (p : (G ⧸ H) × H) : ((rep p.1 * (p.2 : G) : G) : G ⧸ H) = p.1 := by
    calc
      _ = (rep p.1 : G ⧸ H) := QuotientGroup.eq.mpr (by simp)
      _ = _ := hreps p.1
  let e : (G ⧸ H) × H ≃ G :=
    Equiv.ofBijective (fun p => rep p.1 * p.2) ⟨by
      rintro ⟨c, h⟩ ⟨c', h'⟩ hp
      have hc := (hquot (c, h)).symm.trans
        ((congrArg (fun g : G => (g : G ⧸ H)) hp).trans (hquot (c', h')))
      change c = c' at hc
      subst c'
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hp)),
      fun g => by
        refine ⟨((g : G ⧸ H), ⟨(rep (g : G ⧸ H))⁻¹ * g, ?_⟩), by simp⟩
        exact QuotientGroup.eq.mp (hreps _)⟩
  have he := Equiv.sum_comp e (fun g => labelCharacter ρ g * ⟪ψ, R g ψ⟫_ℂ)
  have he_apply (c : G ⧸ H) (h : H) : e (c, h) = rep c * h := rfl
  rw [← he, Fintype.sum_prod_type]
  simp only [he_apply, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hfix]

omit [Fintype G] in
/-- A unitary character has modulus at most the dimension of its representation. -/
theorem norm_label_character_le
    (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) (g : G) :
    ‖labelCharacter ρ g‖ ≤ (Fintype.card ι : ℝ) := by
  unfold labelCharacter
  calc
    _ ≤ ∑ j, ‖⟪EuclideanSpace.single j (1 : ℂ), ρ g (EuclideanSpace.single j 1)⟫_ℂ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa [PiLp.norm_single] using norm_inner_le_norm (𝕜 := ℂ)
        (EuclideanSpace.single j (1 : ℂ))
        (ρ g (EuclideanSpace.single j 1))
    _ = _ := by simp

/-- For a unitary orbit with overlap at most `1 - ε` away from the fixed subgroup,
the `t`-copy Fourier probability differs from the ideal HSP character
weight by at most `d² exp(-εt)`, with constant one for all groups, labels and copy counts. -/
theorem weak_fourier_tensor_error_le
    (ρ : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι))
    {I : Type*} [Fintype I]
    (R : G →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I))
    (ψ : EuclideanSpace ℂ I) (hψ : ‖ψ‖ = 1) (H : Subgroup G)
    [DecidablePred (· ∈ H)] (hfix : ∀ h : H, R h ψ = ψ)
    (ε : ℝ) (hε : ε ≤ 1) (hgap : ∀ g ∉ H, ‖⟪ψ, R g ψ⟫_ℂ‖ ≤ 1 - ε) (t : ℕ) :
    |weakFourierProbability ρ (fun g => tensorCopies t (R g ψ)) -
      (Fintype.card ι : ℝ) / (Fintype.card G : ℝ) *
        (∑ g, if g ∈ H then labelCharacter ρ g else 0).re| ≤
      (Fintype.card ι : ℝ)^2 * Real.exp (-ε * t) := by
  have gram (x y : G) :
      ⟪tensorCopies t (R x ψ), tensorCopies t (R y ψ)⟫_ℂ =
        ⟪ψ, R (x⁻¹ * y) ψ⟫_ℂ ^ t := by
    rw [tensor_copies_inner, orbit_inner]
  rw [weak_fourier_probability_eq ρ _ (fun g => ⟪ψ, R g ψ⟫_ℂ ^ t) gram, ← mul_sub, ← sub_re]
  let term (g : G) : ℂ := labelCharacter ρ g * ⟪ψ, R g ψ⟫_ℂ ^ t -
    (if g ∈ H then labelCharacter ρ g else 0)
  have hterm (g : G) : ‖term g‖ ≤ (Fintype.card ι : ℝ) * Real.exp (-ε * t) := by
    by_cases hg : g ∈ H
    · have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ]
        norm_num
      have hfg : R g ψ = ψ := hfix ⟨g, hg⟩
      simp only [term, ite_eq_left hg, hfg, hinner, one_pow, mul_one, sub_self, norm_zero]
      positivity
    · have hp : (1 - ε) ^ t ≤ Real.exp (-ε * t) := by
        rw [mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hε) (Real.one_sub_le_exp_neg ε) _
      simp only [term, ite_eq_right hg, sub_zero, norm_mul, norm_pow]
      exact mul_le_mul (norm_label_character_le ρ g)
        ((pow_le_pow_left₀ (norm_nonneg _) (hgap g hg) t).trans hp)
        (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card ι : ℝ) / (Fintype.card G : ℝ) * ∑ g, ‖term g‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ (Fintype.card ι : ℝ) / (Fintype.card G : ℝ) *
        ∑ _ : G, (Fintype.card ι : ℝ) * Real.exp (-ε * t) := by
      gcongr with g
      exact hterm g
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]

end Qatlib.Papers.StateHSP24.MainResults
