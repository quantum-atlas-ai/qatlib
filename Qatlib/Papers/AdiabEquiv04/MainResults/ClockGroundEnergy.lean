/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.ReactionMech16.MainResults.Source.Lemma3SmallestEigenvalueStability
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Smooth ground spectral data on the gapped clock path

For [AharonovEtAl2007Adiabatic], Lemma 3.5, a positive gap on the reduced
clock path isolates the smallest eigenvalue. Its factor in the characteristic
determinant is simple. The real implicit function theorem and Weyl
continuity identify the local smooth branch with the actual smallest
eigenvalue. Normalizing the adjugate by its trace then gives the same
rank-one ground projection at every parameter where the gap is positive.
Both quantities are smooth at these parameters, including the endpoints
of the interpolation interval.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology BigOperators ContDiff
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.ReactionMech16.MainResults.Source (lemma3_smallest_eigenvalue_stability)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A continuous real root of a smooth equation is smooth at a point where the
derivative with respect to the root is nonzero. -/
private theorem continuous_root_contDiffAt
    (F : ℝ × ℝ → ℝ) (e : ℝ → ℝ) (s d : ℝ)
    (hF : ContDiffAt ℝ ∞ F (s, e s)) (he : ContinuousAt e s)
    (hroot : ∀ t, F (t, e t) = 0)
    (hd : HasDerivAt (fun y => F (s, y)) d (e s)) (hnd : d ≠ 0) :
    ContDiffAt ℝ ∞ e s := by
  have hpos : (∞ : ℕ∞ω) ≠ 0 := by simp
  let R := ContinuousLinearMap.inr ℝ ℝ ℝ
  let I := ContinuousLinearMap.id ℝ ℝ
  have hline : HasFDerivAt (fun y : ℝ => (s, y)) R (e s) :=
    (hasFDerivAt_const s (e s)).prodMk (hasFDerivAt_id (e s))
  have hcomp := (hF.differentiableAt hpos).hasFDerivAt.comp (e s) hline
  have hslope : HasFDerivAt (fun y : ℝ => F (s, y)) (d • I) (e s) := by
    convert hd.hasFDerivAt using 1
    ext
    simp [I, smul_eq_mul, mul_comm]
  have hpartial : fderiv ℝ F (s, e s) ∘L R = d • I := hcomp.unique hslope
  have hinv : (fderiv ℝ F (s, e s) ∘L R).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • I)
    · ext
      simp [I, hnd]
    · ext
      simp [I, hnd]
  have hgraph : Tendsto (fun t => (t, e t)) (𝓝 s) (𝓝 (s, e s)) :=
    tendsto_id.prodMk_nhds he
  have heq : e =ᶠ[𝓝 s] hF.implicitFunction hpos hinv := by
    filter_upwards [hgraph.eventually (hF.eventually_apply_eq_iff_implicitFunction hpos hinv)]
      with t ht
    symm
    apply ht.mp
    rw [hroot, hroot]
  exact (hF.contDiffAt_implicitFunction hpos hinv).congr_of_eventuallyEq heq

/-- The determinant is smooth at a point if every entry of the matrix family is. -/
private theorem smooth_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E → Matrix (Fin n) (Fin n) ℂ) (s : E)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) s) :
    ContDiffAt ℝ ∞ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun j _ => h (σ j) j)

/-- The smallest eigenvalue of a smooth Hermitian matrix path is smooth at
any point with a positive gap to the second-lowest eigenvalue. -/
theorem ground_energy_contDiffAt_of_gap {n : ℕ} (H : ℝ → Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s : ℝ)
    (hH : ContDiffAt ℝ ∞ (fun t => (H t).mat) s)
    (hgap : 0 < spectralGap (H s) h2) :
    ContDiffAt ℝ ∞ (fun t => groundEnergy (H t) (by omega)) s := by
  classical
  let e := fun t => groundEnergy (H t) (by omega)
  let A := fun x : ℝ × ℝ => Matrix.scalar (Fin n) (x.2 : ℂ) - (H x.1).mat
  let F : ℝ × ℝ → ℝ := fun x => (A x).det.re
  have hbound (t : ℝ) : |e t - e s| ≤ ‖(H t).mat - (H s).mat‖ := by
    have hn : 0 < n := by simpa using (show 0 < Fintype.card (Fin n) by omega)
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (lemma3_smallest_eigenvalue_stability (H t).mat (H s).mat (H t).herm (H s).herm).2.2
  have he : ContinuousAt e s := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := (Metric.continuousAt_iff.mp hH.continuousAt) ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq]
    exact (hbound t).trans_lt (by simpa only [dist_eq_norm] using hsmall ht)
  have hentry (i j : Fin n) : ContDiffAt ℝ ∞ (fun x => A x i j) (s, e s) := by
    let eval := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have hHij : ContDiffAt ℝ ∞ (fun t => (H t).mat i j) s :=
      eval.contDiff.contDiffAt.comp s hH
    have hHfst : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (H x.1).mat i j) (s, e s) :=
      hHij.fun_comp (s, e s) contDiffAt_fst
    have hscalar : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (Matrix.scalar (Fin n) (x.2 : ℂ)) i j)
        (s, e s) := by
      by_cases hij : i = j
      · have hcast : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (x.2 : ℂ)) (s, e s) :=
          Complex.ofRealCLM.contDiff.contDiffAt.fun_comp (s, e s) contDiffAt_snd
        simpa [Matrix.scalar_apply, Matrix.diagonal_apply, hij] using hcast
      · simp [Matrix.scalar_apply, hij, contDiffAt_const]
    exact hscalar.sub hHfst
  have hF : ContDiffAt ℝ ∞ F (s, e s) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (smooth_det A _ hentry)
  have hfactor (t y : ℝ) : F (t, y) = ∏ j : Fin n, (y - (H t).herm.eigenvalues j) := by
    change (Matrix.scalar (Fin n) (y : ℂ) - (H t).mat).det.re = _
    rw [← Matrix.eval_charpoly, (H t).herm.charpoly_eq, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : (∏ j : Fin n, ((y : ℂ) - ((H t).herm.eigenvalues j : ℂ))) =
        Complex.ofReal (∏ j : Fin n, (y - (H t).herm.eigenvalues j)) := by
      rw [Complex.ofReal_prod]
      simp only [Complex.ofReal_sub]
    change (∏ j : Fin n, ((y : ℂ) - ((H t).herm.eigenvalues j : ℂ))).re = _
    rw [hcast, Complex.ofReal_re]
  have hroot (t : ℝ) : F (t, e t) = 0 := by
    obtain ⟨j, hval⟩ := exists_eigenvalues_eq_groundEnergy (H t) (by omega)
    rw [hfactor]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr hval.symm)
  let low : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by omega⟩
  let j₀ : Fin n := (eigIdx (Fin n)).symm low
  have hlow : (H s).herm.eigenvalues j₀ = e s := by
    change (H s).herm.eigenvalues ((eigIdx (Fin n)).symm low) = _
    rw [eigenvalues_eq_eigenvalues₀, Equiv.apply_symm_apply]
    rfl
  let g : ℝ → ℝ := fun y => ∏ j ∈ Finset.univ.erase j₀, (y - (H s).herm.eigenvalues j)
  have hsplit (y : ℝ) : F (s, y) = (y - e s) * g y := by
    rw [hfactor, ← Finset.mul_prod_erase Finset.univ (fun j => y - (H s).herm.eigenvalues j)
      (Finset.mem_univ j₀), hlow]
  have hgne : g (e s) ≠ 0 := by
    dsimp only [g]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjne := (Finset.mem_erase.mp hj).1
    have hidx : eigIdx (Fin n) j ≠ low := fun h =>
      hjne ((eigIdx (Fin n)).injective (h.trans (Equiv.apply_symm_apply _ _).symm))
    have hsecond := secondLowestEnergy_le_eigenvalues (H s) h2 j hidx
    have hstrict : e s < secondLowestEnergy (H s) h2 := sub_pos.mp hgap
    exact ne_of_lt (sub_neg.mpr (hstrict.trans_le hsecond))
  have hg : DifferentiableAt ℝ g (e s) := by
    dsimp only [g]
    fun_prop
  have hd : HasDerivAt (fun y => F (s, y)) (g (e s)) (e s) := by
    simp_rw [hsplit]
    simpa using ((hasDerivAt_id (e s)).sub_const (e s)).fun_mul hg.hasDerivAt
  exact continuous_root_contDiffAt F e s (g (e s)) hF he hroot hd hgne

/-- The reduced history-clock matrix is a smooth affine function on the real line. -/
private theorem reduced_clock_path_contDiff (L : ℕ) :
    ContDiff ℝ ∞ (fun t : ℝ => (HS0 L t).mat) := by
  have hAffine : (fun t : ℝ => (HS0 L t).mat) =
      fun t => S0Init L + t • (S0Final L - S0Init L) := by
    funext u
    ext i j
    simp [HS0, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, Matrix.smul_apply,
      Complex.real_smul]
    ring
  rw [hAffine]
  fun_prop

/-- On the actual affine clock path, the ground energy is smooth at each
parameter where its spectral gap is positive. -/
theorem reduced_clock_ground_energy_contDiffAt (L : ℕ) (s : ℝ)
    (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (hgap : 0 < spectralGap (HS0 L s) h2) :
    ContDiffAt ℝ ∞ (fun t => groundEnergy (HS0 L t) (by omega)) s :=
  ground_energy_contDiffAt_of_gap (HS0 L) h2 s (reduced_clock_path_contDiff L).contDiffAt hgap

/-- The adjugate of the ground-energy shifted Hamiltonian, normalized by
its trace. At a simple ground eigenvalue it is the ground spectral projection. -/
def adjugateGroundProjection {n : ℕ} (H : Hamiltonian (Fin n))
    (h : 0 < Fintype.card (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  let A := Matrix.scalar (Fin n) (groundEnergy H h : ℂ) - H.mat
  A.adjugate.trace⁻¹ • A.adjugate

/-- A unitary change of basis commutes with taking the adjugate, including
for a singular matrix. -/
private theorem adjugate_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U A).adjugate =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U A.adjugate := by
  let V : unitaryGroup (Fin n) ℂ := star U
  let Uₘ : Matrix (Fin n) (Fin n) ℂ := U
  let Vₘ : Matrix (Fin n) (Fin n) ℂ := V
  have hUV : Uₘ * Vₘ = 1 := Unitary.coe_mul_star_self U
  have hVU : Vₘ * Uₘ = 1 := Unitary.coe_star_mul_self U
  have hU : Uₘ.adjugate = Uₘ.det • Vₘ := by
    calc
      Uₘ.adjugate = Vₘ * (Uₘ * Uₘ.adjugate) := by rw [← Matrix.mul_assoc, hVU, one_mul]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have hV : Vₘ.adjugate = Vₘ.det • Uₘ := by
    calc
      Vₘ.adjugate = Uₘ * (Vₘ * Vₘ.adjugate) := by rw [← Matrix.mul_assoc, hUV, one_mul]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have hdet : Vₘ.det * Uₘ.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
  change (Uₘ * A * Vₘ).adjugate = Uₘ * A.adjugate * Vₘ
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hV, hU,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet, one_smul,
    Matrix.mul_assoc]

/-- For a positive ground gap, the adjugate formula has a nonzero
denominator. Its value is a Hermitian rank-one projection onto the
ground eigenspace. -/
theorem adjugate_ground_projection_spec {n : ℕ} (H : Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (hgap : 0 < spectralGap H h2) :
    let e := groundEnergy H (by omega)
    let P := adjugateGroundProjection H (by omega)
    (Matrix.scalar (Fin n) (e : ℂ) - H.mat).adjugate.trace ≠ 0 ∧
      P * P = P ∧ Pᴴ = P ∧ P.rank = 1 ∧
      H.mat * P = (e : ℂ) • P ∧ P * H.mat = (e : ℂ) • P := by
  classical
  dsimp only
  let energy := groundEnergy H (by omega)
  let low : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, by omega⟩
  let j₀ : Fin n := (eigIdx (Fin n)).symm low
  have hlow : H.herm.eigenvalues j₀ = energy := by
    change H.herm.eigenvalues ((eigIdx (Fin n)).symm low) = _
    rw [eigenvalues_eq_eigenvalues₀, Equiv.apply_symm_apply]
    rfl
  let A := Matrix.scalar (Fin n) (energy : ℂ) - H.mat
  let U := H.herm.eigenvectorUnitary
  let Uadj : unitaryGroup (Fin n) ℂ := star U
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let ev : Fin n → ℂ := fun j => H.herm.eigenvalues j
  let d : Fin n → ℂ := fun j => (energy : ℂ) - ev j
  let p : Fin n → ℂ := fun j => if j = j₀ then 1 else 0
  let P₀ := Matrix.diagonal p
  let c := ∏ j ∈ Finset.univ.erase j₀, d j
  have hd0 : d j₀ = 0 := by simp [d, ev, hlow]
  have hcn : c ≠ 0 := by
    dsimp only [c]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjne := (Finset.mem_erase.mp hj).1
    have hidx : eigIdx (Fin n) j ≠ low := fun h =>
      hjne ((eigIdx (Fin n)).injective (h.trans (Equiv.apply_symm_apply _ _).symm))
    have hsecond := secondLowestEnergy_le_eigenvalues H h2 j hidx
    have he : energy < H.herm.eigenvalues j := (sub_pos.mp hgap).trans_le hsecond
    change (energy : ℂ) - (H.herm.eigenvalues j : ℂ) ≠ 0
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (ne_of_lt (sub_neg.mpr he))
  have hH : H.mat = Φ (Matrix.diagonal ev) := H.herm.spectral_theorem
  have hD : Matrix.diagonal d = (energy : ℂ) • 1 - Matrix.diagonal ev := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
  have hA : A = Φ (Matrix.diagonal d) := by
    rw [hD, map_sub, map_smul, map_one, ← hH]
    change Matrix.scalar (Fin n) (energy : ℂ) - H.mat = _
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hAdjDiag : (Matrix.diagonal d).adjugate = c • P₀ := by
    rw [Matrix.adjugate_diagonal]
    change Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, d j) = c • Matrix.diagonal p
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    by_cases hi : i = j₀
    · subst i
      simp [c, p]
    · have hz : ∏ j ∈ Finset.univ.erase i, d j = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩) hd0
      rw [hz]
      simp [p, hi]
  have hAdj : A.adjugate = c • Φ P₀ := by
    rw [hA, adjugate_unitary_conj, hAdjDiag, map_smul]
  have hTraceP : (Φ P₀).trace = 1 := by
    change ((U : Matrix (Fin n) (Fin n) ℂ) * P₀ * (Uadj : Matrix (Fin n) (Fin n) ℂ)).trace = 1
    rw [Matrix.trace_mul_cycle, show (Uadj : Matrix (Fin n) (Fin n) ℂ) * U = 1 from
      Unitary.coe_star_mul_self U, one_mul]
    change (Matrix.diagonal p).trace = 1
    rw [Matrix.trace_diagonal, Finset.sum_eq_single j₀]
    · simp [p]
    · intro i _ hi
      simp [p, hi]
    · simp
  have hTrace : A.adjugate.trace = c := by
    rw [hAdj, Matrix.trace_smul, hTraceP, smul_eq_mul, mul_one]
  have hP : adjugateGroundProjection H (by omega) = Φ P₀ := by
    change A.adjugate.trace⁻¹ • A.adjugate = _
    rw [hTrace, hAdj, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  have hIdem : P₀ * P₀ = P₀ := by
    change Matrix.diagonal p * Matrix.diagonal p = Matrix.diagonal p
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = j₀ <;> simp [p, hi]
  have hHerm : star P₀ = P₀ := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = j₀ <;> simp [P₀, p, hi]
    · simp [P₀, hij, Ne.symm hij]
  have hRank : (Φ P₀).rank = 1 := by
    change ((U : Matrix (Fin n) (Fin n) ℂ) * P₀ * (Uadj : Matrix (Fin n) (Fin n) ℂ)).rank = 1
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit Uadj),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit U)]
    change (Matrix.diagonal p).rank = 1
    rw [Matrix.rank_diagonal]
    let : Unique {i : Fin n // p i ≠ 0} :=
      { default := ⟨j₀, by simp [p]⟩
        uniq := fun i => by
          apply Subtype.ext
          by_contra hi
          exact i.property (ite_eq_right hi) }
    exact Fintype.card_unique
  have hHP₀ : Matrix.diagonal ev * P₀ = (energy : ℂ) • P₀ := by
    change Matrix.diagonal ev * Matrix.diagonal p = (energy : ℂ) • Matrix.diagonal p
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    by_cases hi : i = j₀ <;> simp [ev, p, hi, hlow]
  have hHP : H.mat * Φ P₀ = (energy : ℂ) • Φ P₀ := by
    have hh := congrArg Φ hHP₀
    rw [map_mul, map_smul, ← hH] at hh
    exact hh
  have hPH : Φ P₀ * H.mat = (energy : ℂ) • Φ P₀ := by
    have hh := congrArg Φ (Matrix.commute_diagonal p ev).eq
    rw [map_mul, map_mul, ← hH] at hh
    exact hh.trans hHP
  have ht : A.adjugate.trace ≠ 0 := hTrace ▸ hcn
  rw [hP]
  refine ⟨ht, ?_, ?_, hRank, hHP, hPH⟩
  · rw [← map_mul, hIdem]
  · rw [← Matrix.star_eq_conjTranspose, ← map_star, hHerm]

/-- The rank-one ground projector has a smooth representative at every
point with a positive gap and a smooth Hamiltonian. -/
theorem ground_projection_contDiffAt_of_gap {n : ℕ} (H : ℝ → Hamiltonian (Fin n))
    (h2 : 2 ≤ Fintype.card (Fin n)) (s : ℝ)
    (hH : ContDiffAt ℝ ∞ (fun t => (H t).mat) s)
    (hgap : 0 < spectralGap (H s) h2) :
    ContDiffAt ℝ ∞ (fun t => adjugateGroundProjection (H t) (by omega)) s := by
  let e := fun t : ℝ => groundEnergy (H t) (by omega)
  let A := fun t : ℝ => Matrix.scalar (Fin n) (e t : ℂ) - (H t).mat
  have he : ContDiffAt ℝ ∞ e s := ground_energy_contDiffAt_of_gap H h2 s hH hgap
  have heC : ContDiffAt ℝ ∞ (fun t => (e t : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s he
  have hA : ContDiffAt ℝ ∞ A s := by
    have hAeq : A = fun t => (e t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (H t).mat := by
      funext t
      rw [Matrix.smul_one_eq_diagonal]
      rfl
    rw [hAeq]
    exact (heC.smul contDiffAt_const).sub hH
  have hAEntry (i j : Fin n) : ContDiffAt ℝ ∞ (fun t => A t i j) s :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.contDiffAt.comp s hA
  have hAdjEntry (i j : Fin n) : ContDiffAt ℝ ∞ (fun t => (A t).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    apply smooth_det
    intro r c
    let v : Fin n → ℂ := Pi.single i 1
    change ContDiffAt ℝ ∞ (fun t => (A t).updateRow j v r c) s
    by_cases hr : r = j
    · subst r
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne hr] using hAEntry r c
  have hAdj : ContDiffAt ℝ ∞ (fun t => (A t).adjugate) s := by
    have hsum : (fun t : ℝ => (A t).adjugate) =
        fun t => ∑ i, ∑ j, (A t).adjugate i j • Matrix.single i j 1 := by
      funext t
      simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      exact Matrix.matrix_eq_sum_single _
    rw [hsum]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hAdjEntry i j).smul contDiffAt_const
  have hTrace : ContDiffAt ℝ ∞ (fun t => (A t).adjugate.trace) s := by
    change ContDiffAt ℝ ∞ (fun t => ∑ i, (A t).adjugate i i) s
    exact ContDiffAt.sum fun i _ => hAdjEntry i i
  have hTraceNe : (A s).adjugate.trace ≠ 0 := (adjugate_ground_projection_spec (H s) h2 hgap).1
  exact (hTrace.inv hTraceNe).smul hAdj

/-- A single projector family is smooth at every gapped point of the
affine clock interpolation and gives the canonical ground projection there. -/
theorem reduced_clock_ground_projection_along_interval (L : ℕ)
    (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < spectralGap (HS0 L s) h2) :
    let P : ℝ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
      fun s => adjugateGroundProjection (HS0 L s) (by omega)
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ P s ∧
      P s * P s = P s ∧ (P s)ᴴ = P s ∧ (P s).rank = 1 ∧
      (HS0 L s).mat * P s = P s * (HS0 L s).mat := by
  intro P s hs
  have h := adjugate_ground_projection_spec (HS0 L s) h2 (hgap s hs)
  exact ⟨ground_projection_contDiffAt_of_gap (HS0 L) h2 s
      (reduced_clock_path_contDiff L).contDiffAt (hgap s hs),
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans h.2.2.2.2.2.symm⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
