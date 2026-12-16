/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MultiDimWalk22.MainResults.Model
public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.UnitaryEigenbasis
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral witness bounds for two reflections

[JefferyZur2022], Lemmas 3.3–3.7, bound the mass of a state in a small
eigenphase window of a product of two orthogonal reflections. We use an
orthonormal eigenbasis of the actual product and define the window by an
orthogonal projection in the complex Hilbert space. The spectral bounds
are inputs to the phase estimation analysis of Theorem 3.8.

[Fixed preprint](https://arxiv.org/abs/2208.13492v4)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open Finset
open Qatlib.Papers.MultiDimWalk22.MainResults

namespace Qatlib.Papers.MultiDimWalk22

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι]

/-- The walk operator that reflects first about `B`, then about `A`. -/
def reflectionWalk (A B : Submodule ℂ E) : E ≃ₗᵢ[ℂ] E :=
  B.reflection.trans A.reflection

/-- An orthonormal eigenbasis of the two-reflection walk, with phases in radians
and absolute phases at most π. Repeated phases can occur. -/
structure WalkEigenbasis (A B : Submodule ℂ E) (ι : Type*) [Fintype ι] where
  /-- Orthonormal coordinates for the entire walk space. -/
  basis : OrthonormalBasis ι ℂ E
  /-- Eigenphases in radians. -/
  phase : ι → ℝ
  phase_le_pi : ∀ i, |phase i| ≤ Real.pi
  eigen : ∀ i, reflectionWalk A B (basis i) = Complex.exp (Complex.I * phase i) • basis i

namespace WalkEigenbasis

variable {A B : Submodule ℂ E}

/-- Every two-reflection walk admits an orthonormal basis with principal eigenphases. -/
theorem exists_eigenbasis (A B : Submodule ℂ E) :
    Nonempty (WalkEigenbasis A B (Fin (Module.finrank ℂ E))) := by
  obtain ⟨b, μ, hμ, hn⟩ :=
    Qatlib.Papers.QWalkSearch02.MainResults.exists_orthonormalBasis_eigenvector
      _ E (reflectionWalk A B) rfl
  refine ⟨⟨b, fun i => Complex.arg (μ i), fun i => Complex.abs_arg_le_pi _, fun i => ?_⟩⟩
  have he : Complex.exp (Complex.I * (μ i).arg) = μ i := by
    simpa [hn i, mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I (μ i)
  rw [he]
  exact hμ i

/-- The spectral subspace with absolute eigenphase at most the cutoff. -/
def phaseWindow (S : WalkEigenbasis A B ι) (Θ : ℝ) : Submodule ℂ E where
  carrier := {x | ∀ i, Θ < |S.phase i| → S.basis.repr x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    change S.basis.repr (x + y) i = 0
    rw [map_add, PiLp.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change S.basis.repr (c • x) i = 0
    rw [map_smul, PiLp.smul_apply, hx i hi, smul_zero]

/-- Projecting onto a phase window keeps precisely the coordinates in that window. -/
private theorem repr_phaseWindow (S : WalkEigenbasis A B ι) (Θ : ℝ) (x : E) (i : ι) :
    S.basis.repr ((S.phaseWindow Θ).starProjection x) i =
      if |S.phase i| ≤ Θ then S.basis.repr x i else 0 := by
  classical
  let y := S.basis.repr.symm (WithLp.toLp 2
    (fun j : ι => if |S.phase j| ≤ Θ then S.basis.repr x j else 0))
  have hy (j : ι) : S.basis.repr y j =
      if |S.phase j| ≤ Θ then S.basis.repr x j else 0 := by simp [y, PiLp.toLp_apply]
  have hmem : y ∈ S.phaseWindow Θ := by
    intro j hj
    change S.basis.repr y j = 0
    simp [hy, hj.not_ge]
  have horth (z : E) (hz : z ∈ S.phaseWindow Θ) : ⟪x - y, z⟫_ℂ = 0 := by
    rw [← S.basis.repr.inner_map_map, PiLp.inner_apply, map_sub]
    apply Finset.sum_eq_zero
    intro j _
    change ⟪S.basis.repr x j - S.basis.repr y j, S.basis.repr z j⟫_ℂ = 0
    rw [hy]
    split_ifs with hj
    · simp
    · rw [hz j (lt_of_not_ge hj), inner_zero_right]
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth, hy]

/-- The walk multiplies each orthonormal coordinate by its eigenvalue. -/
private theorem repr_walk (S : WalkEigenbasis A B ι) (x : E) (i : ι) :
    S.basis.repr (reflectionWalk A B x) i =
      Complex.exp (Complex.I * S.phase i) * S.basis.repr x i := by
  classical
  conv_lhs => rw [← S.basis.sum_repr x]
  simp only [map_sum, map_smul, S.eigen, smul_smul, S.basis.repr_self]
  change EuclideanSpace.projₗ (𝕜 := ℂ) i _ = _
  rw [map_sum]
  simp only [PiLp.projₗ_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- Parseval's identity in the orthonormal walk coordinates. -/
private theorem norm_sq_eq_sum (S : WalkEigenbasis A B ι) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ‖S.basis.repr x i‖ ^ 2 := by
  rw [← S.basis.repr.norm_map x, PiLp.norm_sq_eq_of_L2]

/-- A principal phase has chord length at least twice the absolute phase divided by π. -/
private theorem chord_lower {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 * |θ| / Real.pi ≤ ‖Complex.exp (Complex.I * θ) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num), Real.abs_sin_eq_sin_abs_of_abs_le_pi
    (show |θ / 2| ≤ Real.pi by rw [abs_div]; norm_num; linarith [Real.pi_pos])]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs := Real.mul_le_sin (show 0 ≤ |θ| / 2 by positivity)
    (show |θ| / 2 ≤ Real.pi / 2 by linarith)
  calc
    2 * |θ| / Real.pi = 2 * (2 / Real.pi * (|θ| / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

/-- The effective spectral gap estimate for a vector in `A`: its component
orthogonal to `B` has small mass in the walk's low-phase window. -/
theorem effective_spectral_gap (S : WalkEigenbasis A B ι) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    {v : E} (hv : v ∈ A) :
    ‖(S.phaseWindow Θ).starProjection (v - B.starProjection v)‖ ≤ Θ / 2 * ‖v‖ := by
  have hcoord (i : ι) :
      2 * ‖S.basis.repr (v - B.starProjection v) i‖ =
        ‖Complex.exp (Complex.I * S.phase i) - 1‖ * ‖S.basis.repr v i‖ := by
    let z := Complex.exp (Complex.I * S.phase i)
    have hv' : reflectionWalk A B (B.reflection v) = v := by
      change A.reflection (B.reflection (B.reflection v)) = v
      rw [B.reflection_reflection, A.reflection_mem_subspace_eq_self hv]
    have he := S.repr_walk (B.reflection v) i
    rw [hv', Submodule.reflection_apply] at he
    simp only [two_smul, map_sub, map_add, PiLp.sub_apply, PiLp.add_apply] at he
    change S.basis.repr v i = z * (S.basis.repr (B.starProjection v) i +
      S.basis.repr (B.starProjection v) i - S.basis.repr v i) at he
    have hid : (z - 1) * S.basis.repr v i =
        z * (2 * (S.basis.repr v i - S.basis.repr (B.starProjection v) i)) := by
      linear_combination -he
    simpa [z, map_sub, PiLp.sub_apply, norm_mul, Complex.norm_exp_I_mul_ofReal] using
      (congrArg norm hid).symm
  have hpoint (i : ι) : ‖S.basis.repr
      ((S.phaseWindow Θ).starProjection (v - B.starProjection v)) i‖ ≤
        Θ / 2 * ‖S.basis.repr v i‖ := by
    rw [S.repr_phaseWindow]
    split_ifs with hi
    · have hz := (Real.norm_exp_I_mul_ofReal_sub_one_le (x := S.phase i)).trans
        (by simpa [Real.norm_eq_abs] using hi)
      have hm := mul_le_mul_of_nonneg_right hz (norm_nonneg (S.basis.repr v i))
      linarith [hcoord i]
    · simp only [norm_zero]
      positivity
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
  rw [S.norm_sq_eq_sum, mul_pow, S.norm_sq_eq_sum v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint i) 2

/-- [JefferyZur2022], Lemma 3.4. The negative witness bounds the low-phase
projection for the actual walk; the effective gap follows from its eigenbasis. -/
theorem negative_witness_phase_bound (P : PhaseEstParams E) (S : WalkEigenbasis P.A P.B ι)
    {δ Θ : ℝ} (hδ : 0 ≤ δ) (hΘ : 0 < Θ) (hπ : Θ < Real.pi)
    {wA wB : E} (hw : IsNegativeWitness E P δ wA wB) :
    ‖(S.phaseWindow Θ).starProjection P.psi0‖ ≤ Θ / 2 * ‖wA‖ + 2 * Real.sqrt δ := by
  let M : EffectiveGapModel E P :=
    { Λ := fun t => (S.phaseWindow t).starProjection
      contract := fun t => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simpa using (S.phaseWindow t).norm_starProjection_apply_le x
      spectral_gap := fun t ht _ v hv => by
        have h := S.effective_spectral_gap ht.le hv
        simpa using h }
  exact lemma3_4_negative_analysis E P M δ Θ hδ hΘ hπ wA wB hw

/-- [JefferyZur2022], Lemma 3.6. A vector with small projections onto both
reflection subspaces has small squared norm outside the low-phase window. -/
theorem effectively_zero_phase (S : WalkEigenbasis A B ι) {δ Θ : ℝ}
    (hδ : 0 ≤ δ) (hΘ : 0 < Θ) (x : E)
    (hA : ‖A.starProjection x‖ ^ 2 ≤ δ * ‖x‖ ^ 2)
    (hB : ‖B.starProjection x‖ ^ 2 ≤ δ * ‖x‖ ^ 2) :
    ‖x - (S.phaseWindow Θ).starProjection x‖ ^ 2 ≤
      4 * Real.pi ^ 2 * δ * ‖x‖ ^ 2 / Θ ^ 2 := by
  have hres : reflectionWalk A B x - x =
      (2 : ℂ) • A.reflection (B.starProjection x) - (2 : ℂ) • A.starProjection x := by
    change A.reflection (B.reflection x) - x = _
    simp only [Submodule.reflection_apply, two_smul, map_sub, map_add]
    abel
  have hsize : ‖reflectionWalk A B x - x‖ ≤ 4 * (Real.sqrt δ * ‖x‖) := by
    have hn (y : E) (hy : ‖y‖ ^ 2 ≤ δ * ‖x‖ ^ 2) : ‖y‖ ≤ Real.sqrt δ * ‖x‖ := by
      refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
      rwa [mul_pow, Real.sq_sqrt hδ]
    calc
      _ ≤ ‖(2 : ℂ) • A.reflection (B.starProjection x)‖ + ‖(2 : ℂ) • A.starProjection x‖ :=
        hres ▸ norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_smul, Complex.norm_ofNat, LinearIsometryEquiv.norm_map]
        linarith [hn _ hA, hn _ hB]
  have hpoint (i : ι) :
      (2 * Θ / Real.pi) * ‖S.basis.repr (x - (S.phaseWindow Θ).starProjection x) i‖ ≤
        ‖S.basis.repr (reflectionWalk A B x - x) i‖ := by
    simp only [map_sub, PiLp.sub_apply, S.repr_phaseWindow, S.repr_walk]
    split_ifs with hi
    · simp
    · rw [sub_zero, ← sub_one_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ 2 * |S.phase i| / Real.pi := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (lt_of_not_ge hi).le (by norm_num)) Real.pi_pos.le
        _ ≤ _ := chord_lower (S.phase_le_pi i)
  have hsum : (2 * Θ / Real.pi) ^ 2 * ‖x - (S.phaseWindow Θ).starProjection x‖ ^ 2 ≤
      ‖reflectionWalk A B x - x‖ ^ 2 := by
    rw [S.norm_sq_eq_sum, S.norm_sq_eq_sum (reflectionWalk A B x - x), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hpoint i) 2
  have hh := pow_le_pow_left₀ (norm_nonneg _) hsize 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hδ] at hh
  apply (le_div_iff₀ (sq_pos_of_pos hΘ)).2
  have hf := mul_le_mul_of_nonneg_right (hsum.trans hh) (sq_nonneg Real.pi)
  field_simp at hf
  nlinarith

/-- [JefferyZur2022], Lemma 3.7. A positive witness gives a lower bound on the
low-phase norm of the initial state in terms of its normalized witness overlap. -/
theorem positive_witness_phase_bound (P : PhaseEstParams E) (S : WalkEigenbasis P.A P.B ι)
    {δ Θ : ℝ} (hδ : 0 ≤ δ) (hΘ : 0 < Θ) {w : E} (hw : IsPositiveWitness E P δ w) :
    ‖inner ℂ P.psi0 w‖ / ‖w‖ - 2 * Real.sqrt δ * Real.pi / Θ ≤
      ‖(S.phaseWindow Θ).starProjection P.psi0‖ := by
  obtain ⟨hne, hA, hB⟩ := hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr fun h => hne (by simp [h])
  let L := (S.phaseWindow Θ).starProjection
  have htail : ‖w - L w‖ ≤ (2 * Real.sqrt δ * Real.pi / Θ) * ‖w‖ := by
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
    calc
      _ ≤ 4 * Real.pi ^ 2 * δ * ‖w‖ ^ 2 / Θ ^ 2 :=
        S.effectively_zero_phase hδ hΘ w hA hB
      _ = _ := by rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hsmall : ‖inner ℂ P.psi0 (w - L w)‖ ≤ ‖w - L w‖ := by
    simpa [P.norm_psi0] using norm_inner_le_norm (𝕜 := ℂ) P.psi0 (w - L w)
  have hlow : ‖inner ℂ P.psi0 (L w)‖ ≤ ‖L P.psi0‖ * ‖w‖ := by
    rw [← (S.phaseWindow Θ).inner_starProjection_left_eq_right]
    exact norm_inner_le_norm _ _
  have hsplit : inner ℂ P.psi0 w =
      inner ℂ P.psi0 (L w) + inner ℂ P.psi0 (w - L w) := by
    rw [← inner_add_right]
    congr 1
    abel
  have h := (div_le_iff₀ hwpos).2 (calc
    ‖inner ℂ P.psi0 w‖
      ≤ ‖inner ℂ P.psi0 (L w)‖ + ‖inner ℂ P.psi0 (w - L w)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ (‖L P.psi0‖ + 2 * Real.sqrt δ * Real.pi / Θ) * ‖w‖ := by
      rw [add_mul]
      exact add_le_add hlow (hsmall.trans htail))
  exact sub_le_iff_le_add.mpr h

/-- [JefferyZur2022], Theorem 3.8, equation (6). The squared norm of the zero
Fourier component of the controlled powers is the eigenphase-weighted sum of
squared geometric averages. For a unit input this norm squared is the
zero-outcome probability of phase estimation. -/
theorem phase_estimation_zero_probability (S : WalkEigenbasis A B ι) {T : ℕ} (_hT : 0 < T)
    (x : E) :
    ‖(T : ℂ)⁻¹ • ∑ t ∈ range T, ((reflectionWalk A B : E →ₗ[ℂ] E) ^ t) x‖ ^ 2 =
      ∑ i, ‖(T : ℂ)⁻¹ * ∑ t ∈ range T, Complex.exp (Complex.I * S.phase i) ^ t‖ ^ 2 *
        ‖S.basis.repr x i‖ ^ 2 := by
  classical
  have hpow (i : ι) (t : ℕ) : S.basis.repr (((reflectionWalk A B : E →ₗ[ℂ] E) ^ t) x) i =
      Complex.exp (Complex.I * S.phase i) ^ t * S.basis.repr x i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply]
      change S.basis.repr (reflectionWalk A B (((reflectionWalk A B : E →ₗ[ℂ] E) ^ t) x)) i = _
      rw [S.repr_walk, ih, pow_succ', mul_assoc]
  rw [S.norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, map_sum]
  change ‖(T : ℂ)⁻¹ * EuclideanSpace.projₗ (𝕜 := ℂ) i (∑ t ∈ range T, _)‖ ^ 2 = _
  rw [map_sum]
  simp only [PiLp.projₗ_apply, hpow, ← Finset.sum_mul, ← mul_assoc, norm_mul, mul_pow]

end WalkEigenbasis
end Qatlib.Papers.MultiDimWalk22
