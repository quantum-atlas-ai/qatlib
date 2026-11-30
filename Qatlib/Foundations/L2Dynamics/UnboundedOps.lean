/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Position and momentum on the real line

Multiplication by a real coordinate uses its maximal `L²` domain. Bounded
resolvents at `±i` establish self-adjointness. The unitary Fourier transform
transports the position realization to a momentum operator, which restricts
to `-i/2` times the derivative on Schwartz wavefunctions.
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.L2Dynamics.UnboundedOps

open MeasureTheory
open scoped FourierTransform InnerProductSpace LineDeriv

/-- Complex wavefunctions on the real line with Lebesgue measure. -/
abbrev Wave := Lp ℂ 2 (volume : Measure ℝ)

/-- A linear operator with an explicit subspace of admissible wavefunctions. -/
abbrev WaveOperator := Wave →ₗ.[ℂ] Wave

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A densely defined symmetric operator with both imaginary resolvents onto is self-adjoint. -/
private theorem selfAdjoint_of_resolvents (A : WaveOperator) (hD : Dense (A.domain : Set Wave))
    (hS : A.IsFormalAdjoint A)
    (hplus : ∀ f : Wave, ∃ x : A.domain, A x + Complex.I • (x : Wave) = f)
    (hminus : ∀ f : Wave, ∃ x : A.domain, A x + (-Complex.I) • (x : Wave) = f) :
    IsSelfAdjoint A := by
  have hext : A ≤ A.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hD hS
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ hext
  constructor
  · intro v hv
    let y : A.adjoint.domain := ⟨v, hv⟩
    obtain ⟨x, hx⟩ := hplus (A.adjoint y + Complex.I • v)
    let u := v - (x : Wave)
    have hw : A.adjoint y - A x = (-Complex.I) • u := by
      calc
        _ = (A.adjoint y + Complex.I • v) - (A x + Complex.I • (x : Wave)) +
            (Complex.I • (x : Wave) - Complex.I • v) := by abel
        _ = _ := by
          simp only [hx, sub_self, zero_add, u, neg_smul, smul_sub]
          abel
    have horth (z : A.domain) : ⟪u, A z + (-Complex.I) • (z : Wave)⟫ = 0 := by
      have hp : ⟪u, A z⟫ = ⟪A.adjoint y - A x, (z : Wave)⟫ := by
        simp only [u, inner_sub_left, A.adjoint_isFormalAdjoint hD y z, hS x z, y]
      rw [inner_add_right, inner_smul_right, hp, hw, inner_smul_left]
      simp
    obtain ⟨z, hz⟩ := hminus u
    have hzero : ⟪u, u⟫ = 0 := hz ▸ horth z
    have hu : u = 0 := inner_self_eq_zero.mp hzero
    rw [show v = (x : Wave) from sub_eq_zero.mp hu]
    exact x.property
  · intro y x h
    apply A.adjoint_apply_eq hD y
    intro z
    rw [h, hS]

/-- The domain of multiplication by `c x` consists of wavefunctions with a square-integrable product. -/
def coordinateDomain (c : ℝ) : Submodule ℂ Wave where
  carrier := {f | MemLp (fun x : ℝ => ((c * x : ℝ) : ℂ) * f x) 2 volume}
  zero_mem' := by
    apply MemLp.zero.ae_eq
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x hx
    change 0 = ((c * x : ℝ) : ℂ) * (0 : Wave) x
    rw [hx, Pi.zero_apply, mul_zero]
  add_mem' := by
    intro f g hf hg
    apply (hf.add hg).ae_eq
    filter_upwards [Lp.coeFn_add f g] with x hx
    change ((c * x : ℝ) : ℂ) * f x + ((c * x : ℝ) : ℂ) * g x =
      ((c * x : ℝ) : ℂ) * (f + g) x
    rw [hx, Pi.add_apply, mul_add]
  smul_mem' := by
    intro z f hf
    apply (hf.const_smul z).ae_eq
    filter_upwards [Lp.coeFn_smul z f] with x hx
    change z * (((c * x : ℝ) : ℂ) * f x) = ((c * x : ℝ) : ℂ) * (z • f) x
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Multiplication by the scaled coordinate on its maximal domain. -/
def coordinateOperator (c : ℝ) : WaveOperator where
  domain := coordinateDomain c
  toFun :=
    { toFun := fun f => MemLp.toLp _ f.property
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (f + g).property, MemLp.coeFn_toLp f.property,
          MemLp.coeFn_toLp g.property, Lp.coeFn_add (f : Wave) g,
          Lp.coeFn_add (MemLp.toLp _ f.property) (MemLp.toLp _ g.property)] with x hfg hf hg hsum hout
        rw [hfg, hout, Pi.add_apply, hf, hg]
        change ((c * x : ℝ) : ℂ) * ((f : Wave) + (g : Wave)) x = _
        rw [hsum, Pi.add_apply, mul_add]
      map_smul' := by
        intro z f
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (z • f).property, MemLp.coeFn_toLp f.property,
          Lp.coeFn_smul z (f : Wave), Lp.coeFn_smul z (MemLp.toLp _ f.property)] with x hzf hf hsm hout
        rw [hzf, hout, Pi.smul_apply, hf]
        change ((c * x : ℝ) : ℂ) * (z • (f : Wave)) x = _
        rw [hsm, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }

/-- The maximal multiplication operator agrees almost everywhere with pointwise multiplication. -/
theorem coordinateOperator_ae (c : ℝ) (f : (coordinateOperator c).domain) :
    ⇑(coordinateOperator c f) =ᵐ[volume] fun x => ((c * x : ℝ) : ℂ) * (f : Wave) x :=
  MemLp.coeFn_toLp f.property

/-- Schwartz wavefunctions in the complex Hilbert space. -/
def embedSchwartz : SchwartzMap ℝ ℂ →ₗ[ℂ] Wave :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap

/-- Schwartz wavefunctions are dense in the Hilbert space. -/
theorem dense_embedSchwartz : DenseRange embedSchwartz :=
  SchwartzMap.denseRange_toLpCLM (p := 2) (μ := (volume : Measure ℝ)) (by norm_num)

/-- The maximal coordinate domain contains all Schwartz wavefunctions. -/
theorem embedSchwartz_mem_coordinate (c : ℝ) (f : SchwartzMap ℝ ℂ) :
    embedSchwartz f ∈ (coordinateOperator c).domain := by
  let weight := fun x : ℝ => ((c * x : ℝ) : ℂ)
  have ht : weight.HasTemperateGrowth := by
    have he : weight = ⇑((c : ℂ) • Complex.ofRealCLM) := by
      funext x
      simp [weight, smul_eq_mul]
    rw [he]
    exact ((c : ℂ) • Complex.ofRealCLM).hasTemperateGrowth
  apply ((SchwartzMap.smulLeftCLM ℂ weight f).memLp 2 (volume : Measure ℝ)).ae_eq
  filter_upwards [f.coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  change weight x * f x = weight x * (f.toLp 2 volume) x
  rw [hx]

/-- The maximal coordinate domain is dense. -/
theorem coordinate_dense (c : ℝ) : Dense ((coordinateOperator c).domain : Set Wave) :=
  dense_embedSchwartz.mono (by rintro _ ⟨f, rfl⟩; exact embedSchwartz_mem_coordinate c f)

/-- Real coordinate multiplication is symmetric on its maximal domain. -/
theorem coordinate_symmetric (c : ℝ) :
    (coordinateOperator c).IsFormalAdjoint (coordinateOperator c) := by
  intro f g
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coordinateOperator_ae c f, coordinateOperator_ae c g] with x hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_left_comm, mul_assoc]

/-- The imaginary resolvent of the coordinate operator is onto. -/
private theorem coordinate_resolvent (c s : ℝ) (hs : s ^ 2 = 1) (f : Wave) :
    ∃ u : (coordinateOperator c).domain,
      coordinateOperator c u + ((s : ℂ) * Complex.I) • (u : Wave) = f := by
  let z := fun x : ℝ => ((c * x : ℝ) : ℂ) + (s : ℂ) * Complex.I
  let g := fun x => f x / z x
  have hn (x : ℝ) : ‖z x‖ ^ 2 = (c * x) ^ 2 + 1 := by
    rw [Complex.sq_norm]
    simp [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, ← pow_two, hs]
  have hge (x : ℝ) : 1 ≤ ‖z x‖ := by
    nlinarith [hn x, norm_nonneg (z x), sq_nonneg (c * x)]
  have hne (x : ℝ) : z x ≠ 0 := by
    intro hx
    have hx' := hge x
    rw [hx, norm_zero] at hx'
    linarith
  have hz : Continuous z := by
    dsimp [z]
    fun_prop
  have hm : AEStronglyMeasurable g volume := by
    have he : g = (fun x => f x) * (fun x => (z x)⁻¹) := by
      funext x
      exact div_eq_mul_inv _ _
    rw [he]
    exact (Lp.aestronglyMeasurable f).mul ((hz.inv₀ hne).aestronglyMeasurable)
  have hg : MemLp g 2 volume := (Lp.memLp f).of_le_mul (c := 1) hm (Filter.Eventually.of_forall fun x => by
    simp only [g, norm_div, one_mul]
    exact div_le_self (norm_nonneg _) (hge x))
  have hweight : MemLp (fun x : ℝ => ((c * x : ℝ) : ℂ) * g x) 2 volume := by
    apply (Lp.memLp f).of_le_mul (c := 1)
    · exact (show Continuous (fun x : ℝ => ((c * x : ℝ) : ℂ)) by fun_prop).aestronglyMeasurable.mul hm
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show g x = f x / z x from rfl,
        norm_div, ← mul_div_assoc, one_mul, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hge x))]
      have habs : |c * x| ≤ ‖z x‖ := by
        apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        rw [sq_abs, hn]
        linarith
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right habs (norm_nonneg (f x))
  let u := hg.toLp g
  have hu : ⇑u =ᵐ[volume] g := hg.coeFn_toLp
  let v : (coordinateOperator c).domain := ⟨u, hweight.ae_eq
    (hu.mono fun x hx => by simp only [hx])⟩
  refine ⟨v, Lp.ext ?_⟩
  filter_upwards [coordinateOperator_ae c v, hu, Lp.coeFn_smul ((s : ℂ) * Complex.I) u,
    Lp.coeFn_add (coordinateOperator c v) (((s : ℂ) * Complex.I) • u)] with x ha hx hs' hadd
  rw [hadd, Pi.add_apply, ha, hs', Pi.smul_apply, smul_eq_mul]
  change ((c * x : ℝ) : ℂ) * u x + (s : ℂ) * Complex.I * u x = f x
  rw [hx, ← add_mul]
  change z x * (f x / z x) = f x
  exact mul_div_cancel₀ _ (hne x)

/-- The maximal position operator is self-adjoint. -/
theorem coordinate_selfAdjoint (c : ℝ) : IsSelfAdjoint (coordinateOperator c) := by
  apply selfAdjoint_of_resolvents _ (coordinate_dense c) (coordinate_symmetric c)
  · intro f
    simpa using coordinate_resolvent c 1 (by norm_num) f
  · intro f
    simpa using coordinate_resolvent c (-1) (by norm_num) f

/-- Pull a partially defined operator back by a unitary map, including its domain. -/
def transport (U : Wave ≃ₗᵢ[ℂ] Wave) (A : WaveOperator) : WaveOperator where
  domain := A.domain.comap U.toLinearEquiv.toLinearMap
  toFun := U.symm.toLinearEquiv.toLinearMap.comp (A.toFun.comp
    (LinearMap.codRestrict A.domain
      (U.toLinearEquiv.toLinearMap.comp (A.domain.comap U.toLinearEquiv.toLinearMap).subtype)
      fun x => x.property))

/-- Pullback transports inhomogeneous and homogeneous equations with the same domain condition. -/
theorem transport_eq_iff (U : Wave ≃ₗᵢ[ℂ] Wave) (A : WaveOperator)
    (x : (transport U A).domain) (y : Wave) :
    transport U A x = y ↔ A ⟨U (x : Wave), x.property⟩ = U y := by
  change U.symm (A ⟨U (x : Wave), x.property⟩) = y ↔ _
  rw [LinearIsometryEquiv.symm_apply_eq]

/-- A unitary pullback preserves surjectivity of a shifted operator. -/
private theorem transport_resolvent (U : Wave ≃ₗᵢ[ℂ] Wave) (A : WaveOperator) (z : ℂ)
    (h : ∀ f : Wave, ∃ x : A.domain, A x + z • (x : Wave) = f) (f : Wave) :
    ∃ x : (transport U A).domain, transport U A x + z • (x : Wave) = f := by
  obtain ⟨x, hx⟩ := h (U f)
  let y : (transport U A).domain := ⟨U.symm (x : Wave), by
    change U (U.symm (x : Wave)) ∈ A.domain
    simp⟩
  have he : (⟨U (y : Wave), y.property⟩ : A.domain) = x := by
    apply Subtype.ext
    exact U.apply_symm_apply _
  refine ⟨y, U.injective ?_⟩
  rw [map_add, map_smul]
  change U (U.symm (A ⟨U (y : Wave), y.property⟩)) + z • U (U.symm (x : Wave)) = U f
  simpa only [he, LinearIsometryEquiv.apply_symm_apply] using hx

/-- A unitary pullback preserves the symmetric dense-domain realization and the imaginary
resolvents of real coordinate multiplication. -/
private theorem transport_coordinate_selfAdjoint (U : Wave ≃ₗᵢ[ℂ] Wave) (c : ℝ) :
    IsSelfAdjoint (transport U (coordinateOperator c)) := by
  apply selfAdjoint_of_resolvents
  · change Dense (U ⁻¹' ((coordinateOperator c).domain : Set Wave))
    exact U.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr (coordinate_dense c)
  · intro x y
    let x' : (coordinateOperator c).domain := ⟨U (x : Wave), x.property⟩
    let y' : (coordinateOperator c).domain := ⟨U (y : Wave), y.property⟩
    change ⟪U.symm (coordinateOperator c x'), (y : Wave)⟫ =
      ⟪(x : Wave), U.symm (coordinateOperator c y')⟫
    calc
      _ = ⟪coordinateOperator c x', (y' : Wave)⟫ := by
        rw [← U.inner_map_map, U.apply_symm_apply]
      _ = ⟪(x' : Wave), coordinateOperator c y'⟫ := coordinate_symmetric c x' y'
      _ = _ := by
        rw [← U.inner_map_map (x : Wave), U.apply_symm_apply]
  · apply transport_resolvent
    intro f
    simpa using coordinate_resolvent c 1 (by norm_num) f
  · apply transport_resolvent
    intro f
    simpa using coordinate_resolvent c (-1) (by norm_num) f

/-- The Plancherel extension of the Schwartz Fourier transform. -/
def fourierWave : Wave ≃ₗᵢ[ℂ] Wave :=
  (FourierTransform.fourierEquiv ℂ (SchwartzMap ℝ ℂ)).extendOfIsometry
    embedSchwartz embedSchwartz dense_embedSchwartz dense_embedSchwartz
    SchwartzMap.norm_fourier_toL2_eq

/-- On a Schwartz wavefunction, the unitary extension is the usual Fourier transform. -/
theorem fourierWave_embed (f : SchwartzMap ℝ ℂ) :
    fourierWave (embedSchwartz f) = embedSchwartz (𝓕 f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- Momentum with convention `-i/2` times the weak derivative, on its Fourier domain. -/
def momentum : WaveOperator := transport fourierWave (coordinateOperator Real.pi)

/-- The momentum domain is exactly the square-integrability condition on the Fourier derivative. -/
theorem momentum_domain_iff (f : Wave) :
    f ∈ momentum.domain ↔ MemLp (fun x : ℝ => ((Real.pi * x : ℝ) : ℂ) * fourierWave f x) 2 volume :=
  Iff.rfl

/-- The maximal momentum realization is self-adjoint. -/
theorem momentum_selfAdjoint : IsSelfAdjoint momentum :=
  transport_coordinate_selfAdjoint fourierWave Real.pi

/-- The homogeneous momentum equation transports to Fourier-side multiplication by `π x`. -/
theorem momentum_homogeneous (f : momentum.domain) :
    momentum f = 0 ↔ coordinateOperator Real.pi ⟨fourierWave (f : Wave), f.property⟩ = 0 := by
  unfold momentum
  simpa only [map_zero] using transport_eq_iff fourierWave (coordinateOperator Real.pi) f 0

/-- A Schwartz function belongs to the momentum domain. -/
theorem embedSchwartz_mem_momentum (f : SchwartzMap ℝ ℂ) :
    embedSchwartz f ∈ momentum.domain := by
  change fourierWave (embedSchwartz f) ∈ (coordinateOperator Real.pi).domain
  rw [fourierWave_embed]
  exact embedSchwartz_mem_coordinate Real.pi (𝓕 f)

/-- Under Fourier transport the momentum operator restricts to `-i/2` times the
classical derivative of a Schwartz wavefunction. -/
theorem momentum_schwartz (f : SchwartzMap ℝ ℂ) :
    momentum ⟨embedSchwartz f, embedSchwartz_mem_momentum f⟩ =
      embedSchwartz ((-Complex.I / 2) • SchwartzMap.derivCLM ℂ ℂ f) := by
  apply (transport_eq_iff fourierWave (coordinateOperator Real.pi) _ _).mpr
  let scaledDerivative := (-Complex.I / 2) • SchwartzMap.derivCLM ℂ ℂ f
  rw [fourierWave_embed scaledDerivative]
  have hline : (∂_{(1 : ℝ)} f) = SchwartzMap.derivCLM ℂ ℂ f := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.derivCLM_apply,
      fderiv_apply_one_eq_deriv]
  have hfd := SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ)
  rw [hline] at hfd
  have hscale : (-Complex.I / 2) * (2 * (Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) := by
    calc
      _ = -(Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  have hF : (𝓕 scaledDerivative) = (Real.pi : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => inner ℝ x (1 : ℝ)) (𝓕 f) := by
    simp only [scaledDerivative, FourierTransform.fourier_smul, hfd, smul_smul, hscale]
  let v : (coordinateOperator Real.pi).domain :=
    ⟨fourierWave (embedSchwartz f), embedSchwartz_mem_momentum f⟩
  change coordinateOperator Real.pi v = embedSchwartz (𝓕 scaledDerivative)
  have hvt : ⇑(v : Wave) =ᵐ[volume] (𝓕 f : SchwartzMap ℝ ℂ) := by
    change ⇑(fourierWave (embedSchwartz f)) =ᵐ[volume] _
    rw [fourierWave_embed]
    exact (𝓕 f).coeFn_toLp 2 (volume : Measure ℝ)
  apply Lp.ext
  filter_upwards [coordinateOperator_ae Real.pi v, hvt,
    (𝓕 scaledDerivative).coeFn_toLp 2 (volume : Measure ℝ)] with x hx hfx hgx
  change coordinateOperator Real.pi v x = ((𝓕 scaledDerivative).toLp 2 volume) x
  rw [hx, hfx, hgx, hF]
  have hgrowth : (fun x : ℝ => inner ℝ x (1 : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgrowth]
  simp [Complex.ofReal_mul, smul_eq_mul, mul_assoc]

end Qatlib.Foundations.L2Dynamics.UnboundedOps
