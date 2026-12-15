/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.ExponentialStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The finite dark space of the actual dissipative evolution

The phase obstruction and the real-part argument follow the original
`TrotterDissipation.DarkState` and `TrotterDissipation.Stability` proofs.
The reduction from the finite kernel intersection uses only public dependencies.
-/

public section

set_option autoImplicit false

namespace Qatlib.Concepts.DissipativeODE.DarkStability

open Matrix NormedSpace
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual matrix exponential acting on the Euclidean space of coordinates. -/
@[expose] noncomputable def finiteDissipativeEvolution (H L : Matrix n n ℂ) (t : ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (exp (t • (Complex.I • H - L)))

/-- A real-frequency Hamiltonian eigenvector annihilated by the loss. -/
@[expose] def HasFiniteDarkMode (H L : Matrix n n ℂ) : Prop :=
  ∃ (v : n → ℂ) (ω : ℝ), v ≠ 0 ∧ H *ᵥ v = (ω : ℂ) • v ∧ L *ᵥ v = 0

/-- Uniform exponential decay with the prefactor free to exceed one. -/
@[expose] def DissipativeExponentialDecay (H L : Matrix n n ℂ) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ t : ℝ, 0 ≤ t → ‖finiteDissipativeEvolution H L t‖ ≤ C * Real.exp (-c * t)

/-- The intersection of the kernels of the observed Hamiltonian powers below the dimension. -/
def darkSpace (H L : Matrix n n ℂ) : Submodule ℂ (n → ℂ) :=
  ⨅ k : Fin (Fintype.card n), LinearMap.ker (L * H ^ (k : ℕ)).mulVecLin

/-- Membership means that the loss annihilates every Hamiltonian power below the dimension. -/
theorem mem_darkSpace_iff {H L : Matrix n n ℂ} {v : n → ℂ} :
    v ∈ darkSpace H L ↔ ∀ k < Fintype.card n, L *ᵥ (H ^ k *ᵥ v) = 0 := by
  simp only [darkSpace, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.isLt⟩

/-- Cayley–Hamilton closes the finite observations under one more Hamiltonian application. -/
theorem mulVec_mem_darkSpace {H L : Matrix n n ℂ} {v : n → ℂ}
    (hv : v ∈ darkSpace H L) : H *ᵥ v ∈ darkSpace H L := by
  let d := Fintype.card n
  have hlow := mem_darkSpace_iff.mp hv
  have hnext : L *ᵥ (H ^ d *ᵥ v) = 0 := by
    have hch := Matrix.aeval_self_charpoly H
    have hmonic : H.charpoly.coeff (Fintype.card n) = 1 := by
      simpa only [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim] using
        (Matrix.charpoly_monic H).leadingCoeff
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim,
      Finset.sum_range_succ, hmonic, one_smul] at hch
    let observe : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
      L.mulVecLin.comp ((Matrix.mulVecBilin ℂ ℂ).flip v)
    have he := congrArg observe hch
    simp only [map_add, map_sum, map_smul, map_zero] at he
    have hz : ∑ k ∈ Finset.range (Fintype.card n),
        H.charpoly.coeff k • observe (H ^ k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hzero : observe (H ^ k) = 0 := hlow k (Finset.mem_range.mp hk)
      rw [hzero, smul_zero]
    rw [hz, zero_add] at he
    exact he
  apply mem_darkSpace_iff.mpr
  intro k hk
  rw [Matrix.mulVec_mulVec v (H ^ k) H, ← pow_succ]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
  · exact hlow _ hlt
  · change L *ᵥ (H ^ k.succ *ᵥ v) = 0
    rw [heq]
    exact hnext

/-- The finite dark space is the largest Hamiltonian-invariant subspace in the loss kernel. -/
theorem darkSpace_isGreatest (H L : Matrix n n ℂ) :
    IsGreatest {S : Submodule ℂ (n → ℂ) |
      S ≤ LinearMap.ker L.mulVecLin ∧ ∀ v ∈ S, H *ᵥ v ∈ S} (darkSpace H L) := by
  refine ⟨⟨?_, fun _ hv => mulVec_mem_darkSpace hv⟩, ?_⟩
  · intro v hv
    change L *ᵥ v = 0
    by_cases hn : Nonempty n
    · let := hn
      simpa only [pow_zero, Matrix.one_mulVec] using
        mem_darkSpace_iff.mp hv 0 Fintype.card_pos
    · exact funext (fun i => False.elim (hn ⟨i⟩))
  · intro S hS v hv
    apply mem_darkSpace_iff.mpr
    have hp (k : ℕ) : H ^ k *ᵥ v ∈ S := by
      induction k with
      | zero => simpa only [pow_zero, Matrix.one_mulVec] using hv
      | succ k ih => simpa only [pow_succ', ← Matrix.mulVec_mulVec] using hS.2 _ ih
    intro k _
    exact hS.1 (hp k)

/-- A nonzero dark space is equivalent to a loss-free real-frequency eigenvector. -/
theorem darkSpace_ne_bot_iff_hasDarkState (H L : Matrix n n ℂ) (hH : H.IsHermitian) :
    darkSpace H L ≠ ⊥ ↔ HasFiniteDarkMode H L := by
  constructor
  · intro hD
    let : Nontrivial (darkSpace H L) := Submodule.nontrivial_iff_ne_bot.mpr hD
    let restrictH : Module.End ℂ (darkSpace H L) :=
      H.mulVecLin.restrict (fun _ hv => mulVec_mem_darkSpace hv)
    obtain ⟨z, hz⟩ := restrictH.exists_eigenvalue
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have hv0 : (v : n → ℂ) ≠ 0 := fun h => hv.2 (Subtype.ext h)
    have hHv : H *ᵥ (v : n → ℂ) = z • (v : n → ℂ) :=
      congrArg (fun x : darkSpace H L => (x : n → ℂ)) hv.apply_eq_smul
    have hLv : L *ᵥ (v : n → ℂ) = 0 := (darkSpace_isGreatest H L).1.1 v.property
    let w := (v : n → ℂ)
    have hq : (z * (star w ⬝ᵥ w)).im = 0 := by
      calc
        (z * (star w ⬝ᵥ w)).im = (star w ⬝ᵥ (z • w)).im := by
          rw [dotProduct_smul, smul_eq_mul]
        _ = (star w ⬝ᵥ H *ᵥ w).im := by
          rw [show H *ᵥ w = z • w from hHv]
        _ = 0 := hH.im_star_dotProduct_mulVec_self w
    have hparts : 0 < (star w ⬝ᵥ w).re ∧ (star w ⬝ᵥ w).im = 0 :=
      RCLike.pos_iff.mp ((dotProduct_star_self_pos_iff (v := w)).mpr hv0)
    rw [Complex.mul_im, hparts.2, mul_zero, zero_add] at hq
    have hz0 : z.im = 0 := (mul_eq_zero.mp hq).resolve_right hparts.1.ne'
    have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    refine ⟨v, z.re, hv0, ?_, hLv⟩
    rw [hzreal]
    exact hHv
  · rintro ⟨v, ω, hv, hHv, hLv⟩ hD
    have hp (k : ℕ) : H ^ k *ᵥ v = (ω : ℂ) ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hHv,
          smul_smul, pow_succ]
    have hmem : v ∈ darkSpace H L := mem_darkSpace_iff.mpr (by
      intro k _
      rw [hp, Matrix.mulVec_smul, hLv, smul_zero])
    exact hv ((darkSpace H L).eq_bot_iff.mp hD v hmem)

omit [DecidableEq n] in
/-- The dissipative generator has nonpositive spectral real part, and equality gives a dark mode. -/
private theorem mode_of_eigen_re_zero (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) (v : n → ℂ) (z : ℂ) (hv : v ≠ 0)
    (heig : (Complex.I • H - L) *ᵥ v = z • v) :
    z.re ≤ 0 ∧ (z.re = 0 → HasFiniteDarkMode H L) := by
  have hq := congrArg (fun w : n → ℂ => star v ⬝ᵥ w) heig
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hq
  have hs : 0 < (star v ⬝ᵥ v).re ∧ (star v ⬝ᵥ v).im = 0 :=
    RCLike.pos_iff.mp ((dotProduct_star_self_pos_iff (v := v)).mpr hv)
  have hh : (star v ⬝ᵥ H *ᵥ v).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hl : 0 ≤ (star v ⬝ᵥ L *ᵥ v).re := hL.re_dotProduct_nonneg v
  have hre := congrArg Complex.re hq
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, hh, hs.2, mul_zero, sub_zero] at hre
  have hnonpos : z.re ≤ 0 := le_of_not_gt (fun h => by
    have hprod := mul_pos h hs.1
    linarith)
  refine ⟨hnonpos, ?_⟩
  intro hz
  have hr : (star v ⬝ᵥ L *ᵥ v).re = 0 := by
    rw [hz, zero_mul] at hre
    linarith
  have hLv : L *ᵥ v = 0 :=
    hL.dotProduct_mulVec_zero_iff.mp (Complex.ext hr (hL.isHermitian.im_star_dotProduct_mulVec_self v))
  have hzI : z = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have hi : Complex.I • (H *ᵥ v) = (Complex.I * (z.im : ℂ)) • v := by
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, hLv, sub_zero, ← hzI] using heig
  have hmul := congrArg (fun w : n → ℂ => (-Complex.I) • w) hi
  refine ⟨v, z.im, hv, ?_, hLv⟩
  simpa only [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, one_smul] using hmul

/-- A trivial finite dark space forces a strictly negative real part at every generator eigenvalue. -/
theorem darkSpace_spectrum_re_neg (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) (hd : darkSpace H L = ⊥) :
    ∀ z ∈ spectrum ℂ (Complex.I • H - L), z.re < 0 := by
  intro z hz
  have hz' : z ∈ spectrum ℂ (Complex.I • H - L).toLin' := by
    simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz').exists_hasEigenvector
  have heig : (Complex.I • H - L) *ᵥ v = z • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have h := mode_of_eigen_re_zero H L hH hL v z hv.2 heig
  exact lt_of_le_of_ne h.1 (fun hz0 =>
    ((darkSpace_ne_bot_iff_hasDarkState H L hH).mpr (h.2 hz0)) hd)

/-- Transport the matrix exponential to the Euclidean operator model. -/
private theorem finiteDissipativeEvolution_eq_exp (H L : Matrix n n ℂ) (t : ℝ) :
    finiteDissipativeEvolution H L t =
      exp ((t : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Complex.I • H - L)) := by
  let φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hφ : Continuous φ :=
    φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  change φ (exp (t • (Complex.I • H - L))) = _
  have hmap : φ (exp (t • (Complex.I • H - L))) =
      exp (φ (t • (Complex.I • H - L))) :=
    map_exp_of_mem_ball (𝕂 := ℂ) φ hφ (t • (Complex.I • H - L)) (by
      rw [expSeries_radius_eq_top]
      exact edist_lt_top _ _)
  rw [hmap]
  congr 1
  rw [← IsScalarTower.algebraMap_smul ℂ t (Complex.I • H - L), map_smul]
  rfl

/-- An eigenvector of a bounded operator stays an eigenvector under exponentiation. -/
private theorem exp_apply_of_eigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x : E) (z : ℂ) (hx : A x = z • x) :
    exp A x = Complex.exp z • x := by
  have hp (k : ℕ) : (A ^ k) x = z ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx,
        smul_smul, pow_succ]
  let ev := ContinuousLinearMap.apply ℂ E x
  have hA := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL ev
  have hz := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const x
  have hA' : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹ * z ^ k) • x) (exp A x) := by
    simpa only [ev, ContinuousLinearMap.apply_apply, _root_.smul_apply,
      hp, smul_smul] using hA
  have hz' : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹ * z ^ k) • x)
      (Complex.exp z • x) := by
    simpa only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using hz
  exact hA'.unique hz'

/-- A real-frequency dark eigenvector prevents the actual evolution norm from dropping below one. -/
theorem one_le_norm_finiteDissipativeEvolution_of_darkMode (H L : Matrix n n ℂ)
    (h : HasFiniteDarkMode H L) (t : ℝ) : 1 ≤ ‖finiteDissipativeEvolution H L t‖ := by
  obtain ⟨v, ω, hv, hHv, hLv⟩ := h
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun hz => hv (congrArg WithLp.ofLp hz)
  have heig : (Complex.I • H - L) *ᵥ v = (Complex.I * (ω : ℂ)) • v := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hHv, hLv, sub_zero, smul_smul]
  let A := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Complex.I • H - L)
  have hAx : A x = (Complex.I * (ω : ℂ)) • x := by
    change WithLp.toLp 2 ((Complex.I • H - L) *ᵥ v) = _
    rw [heig]
    rfl
  have he : finiteDissipativeEvolution H L t x = Complex.exp ((t : ℂ) * (Complex.I * (ω : ℂ))) • x := by
    rw [finiteDissipativeEvolution_eq_exp]
    change exp ((t : ℂ) • A) x = _
    apply exp_apply_of_eigenvector
    rw [_root_.smul_apply, hAx, smul_smul]
  have hn : ‖finiteDissipativeEvolution H L t x‖ = ‖x‖ := by
    rw [he, norm_smul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hbound := (finiteDissipativeEvolution H L t).le_opNorm x
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hn] at hbound
  exact (le_of_mul_le_mul_right (by simpa only [one_mul] using hbound) hpos)

/-- The actual Euclidean evolution decays uniformly exactly when the finite dark space is zero. -/
theorem exponentiallyStable_iff_darkSpace_eq_bot (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) :
    DissipativeExponentialDecay H L ↔ darkSpace H L = ⊥ := by
  classical
  constructor
  · rintro ⟨C, c, hC, hc, hdecay⟩
    by_contra hd
    have hmode := (darkSpace_ne_bot_iff_hasDarkState H L hH).mp hd
    have hC0 : 0 ≤ C := le_trans zero_le_one hC
    have h := (one_le_norm_finiteDissipativeEvolution_of_darkMode H L hmode (C / c)).trans
      (hdecay (C / c) (div_nonneg hC0 hc.le))
    have ht : -c * (C / c) = -C := by field_simp [hc.ne']
    rw [ht, Real.exp_neg, ← div_eq_mul_inv] at h
    have hexp : C < Real.exp C := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp C)
    exact (not_lt_of_ge h) ((div_lt_one (Real.exp_pos C)).mpr hexp)
  · intro hd
    by_cases hne : Nonempty n
    · let := hne
      let φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      let A := φ (Complex.I • H - L)
      have hspec : spectrum ℂ A = spectrum ℂ (Complex.I • H - L) :=
        AlgEquiv.spectrum_eq φ.toAlgEquiv _
      have hneg : ∀ z ∈ spectrum ℂ A, z.re < 0 := by
        rw [hspec]
        exact darkSpace_spectrum_re_neg H L hH hL hd
      obtain ⟨C, c, hC, hc, hbound⟩ :=
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.exponential_stability_of_negative_spectrum A hneg
      refine ⟨C, c, hC, hc, ?_⟩
      intro t ht
      rw [finiteDissipativeEvolution_eq_exp]
      exact hbound t ht
    · let : IsEmpty n := not_nonempty_iff.mp hne
      refine ⟨1, 1, le_rfl, by norm_num, ?_⟩
      intro t _
      have hz : finiteDissipativeEvolution H L t = 0 := Subsingleton.elim _ _
      rw [hz, norm_zero]
      positivity

end Qatlib.Concepts.DissipativeODE.DarkStability
