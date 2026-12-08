/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfoilLift19.LiftForce.DynamicContour
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Time-integrated stress on a fixed wall

For [Musser2019Superfoil], p. 154502-3, Eq. (5), the outer contour flux
and the wall stress enter the shell balance with opposite orientations.
We integrate the Gross–Pitaevskii momentum law on four rectangular strips
outside a fixed rectangular obstacle. The wave is assumed smooth up to the
wall, with an ambient smooth representative so traces and derivatives use
the same field. The equation is imposed on the fluid strips. This geometric
wall model gives the momentum-storage term that is absent in steady flow.

See [the published article](https://doi.org/10.1103/PhysRevLett.123.154502).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfoilLift19.LiftForce

open Qatlib.Papers.SuperfoilLift19.LiftForce
open Filter MeasureTheory Set
open scoped Topology

/-- Momentum in the four fluid strips between two axis-aligned rectangles.
Each integral uses planar volume. The common strip edges have zero area. -/
def wallShellMomentum (hbar : ℝ) (ψ : GPESpacetime → ℂ) (k : Fin 2)
    (a c d b : ℝ × ℝ) (t : ℝ) : ℝ :=
  gpeRectangleMomentum hbar ψ k a (b.1, c.2) t +
  gpeRectangleMomentum hbar ψ k (a.1, d.2) b t +
  gpeRectangleMomentum hbar ψ k (a.1, c.2) (c.1, d.2) t +
  gpeRectangleMomentum hbar ψ k (d.1, c.2) (b.1, d.2) t

/-- The signed time integral of the outward stress on a fixed rectangle. -/
def fixedStressImpulse (mass gint hbar : ℝ) (ψ : GPESpacetime → ℂ) (k : Fin 2)
    (a b : ℝ × ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, rectangleForce
    (fun x j l => gpeWaveStress mass gint hbar ψ j l (t, x)) k a b

/-- Compactness of the fixed edges gives continuity of the flux in time. -/
private theorem continuous_rectangle_force {T : GPESpacetime → Fin 2 → Fin 2 → ℝ}
    (k : Fin 2) (hT : ∀ j, Continuous (fun p => T p j k)) (a b : ℝ × ℝ)
    (hab : a ≤ b) :
    Continuous (fun t => rectangleForce (fun x j l => T (t, x) j l) k a b) := by
  have hedge {u v : ℝ} (huv : u ≤ v) (p : ℝ → ℝ × ℝ) (hp : Continuous p) (j : Fin 2) :
      Continuous (fun t => ∫ x in u..v, T (t, p x) j k) := by
    simp only [intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc.symm]
    exact continuous_parametric_integral_of_continuous (f := fun t x => T (t, p x) j k)
      ((hT j).comp (continuous_fst.prodMk (hp.comp continuous_snd)))
      (isCompact_Icc : IsCompact (Icc u v))
  unfold rectangleForce
  exact (((hedge hab.1 _ (continuous_id.prodMk continuous_const) 1).sub
    (hedge hab.1 _ (continuous_id.prodMk continuous_const) 1)).add
    (hedge hab.2 _ (continuous_const.prodMk continuous_id) 0)).sub
    (hedge hab.2 _ (continuous_const.prodMk continuous_id) 0)

/-- The signed fluxes of the strips cancel on their shared edges. -/
private theorem rectangle_force_four_strips {T : ℝ × ℝ → Fin 2 → Fin 2 → ℝ}
    (k : Fin 2) (hT : ∀ j, Continuous (fun x => T x j k))
    {a c d b : ℝ × ℝ} :
    rectangleForce T k a (b.1, c.2) +
      rectangleForce T k (a.1, d.2) b +
      rectangleForce T k (a.1, c.2) (c.1, d.2) +
      rectangleForce T k (d.1, c.2) (b.1, d.2) =
      rectangleForce T k a b - rectangleForce T k c d := by
  have hv (x u v w : ℝ) :
      (∫ y in u..v, T (x, y) 0 k) + (∫ y in v..w, T (x, y) 0 k) =
        ∫ y in u..w, T (x, y) 0 k :=
    intervalIntegral.integral_add_adjacent_intervals
      (((hT 0).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable u v)
      (((hT 0).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable v w)
  have hh (y u v w : ℝ) :
      (∫ x in u..v, T (x, y) 1 k) + (∫ x in v..w, T (x, y) 1 k) =
        ∫ x in u..w, T (x, y) 1 k :=
    intervalIntegral.integral_add_adjacent_intervals
      (((hT 1).comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable u v)
      (((hT 1).comp (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable v w)
  unfold rectangleForce
  linarith only [hv a.1 a.2 c.2 d.2, hv a.1 a.2 d.2 b.2,
    hv b.1 a.2 c.2 d.2, hv b.1 a.2 d.2 b.2,
    hh c.2 a.1 c.1 d.1, hh c.2 a.1 d.1 b.1, hh d.2 a.1 c.1 d.1, hh d.2 a.1 d.1 b.1]

/-- The wall impulse equals the shell momentum change plus the outer
stress impulse. The same outward convention is used on both rectangles;
the normal of the fluid shell at its inner boundary is therefore reversed.
The force-free wave equation is only used on the four fluid strips. -/
theorem fixed_wall_impulse_eq_momentum_add_outer (mass gint hbar : ℝ)
    {ψ : GPESpacetime → ℂ} (hψ : ContDiff ℝ 3 ψ) {U : Set GPESpacetime}
    (hU : IsOpen U)
    (hEq : ∀ p ∈ U, GrossPitaevskiiAt mass gint hbar (fun _ => 0) ψ p)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (k : Fin 2)
    {a c d b : ℝ × ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hbot : Icc t₀ t₁ ×ˢ Icc a (b.1, c.2) ⊆ U)
    (htop : Icc t₀ t₁ ×ˢ Icc (a.1, d.2) b ⊆ U)
    (hleft : Icc t₀ t₁ ×ˢ Icc (a.1, c.2) (c.1, d.2) ⊆ U)
    (hright : Icc t₀ t₁ ×ˢ Icc (d.1, c.2) (b.1, d.2) ⊆ U) :
    fixedStressImpulse mass gint hbar ψ k c d t₀ t₁ =
      wallShellMomentum hbar ψ k a c d b t₁ -
      wallShellMomentum hbar ψ k a c d b t₀ +
      fixedStressImpulse mass gint hbar ψ k a b t₀ t₁ := by
  let T (p : GPESpacetime) (j l : Fin 2) := gpeWaveStress mass gint hbar ψ j l p
  have hT j : Continuous (fun p => T p j k) :=
    (contDiff_gpeWaveStress mass gint hbar j k hψ).continuous
  let L (p q : ℝ × ℝ) (t : ℝ) := rectangleForce (fun x j l => T (t, x) j l) k p q
  have hint (p q : ℝ × ℝ) (hpq : p ≤ q) :
      IntervalIntegrable (L p q) volume t₀ t₁ :=
    (continuous_rectangle_force k hT p q hpq).intervalIntegrable _ _
  have hbal (p q : ℝ × ℝ) (hpq : p ≤ q) (hbox : Icc t₀ t₁ ×ˢ Icc p q ⊆ U) :
      gpeRectangleMomentum hbar ψ k p q t₁ - gpeRectangleMomentum hbar ψ k p q t₀ +
      (∫ t in t₀..t₁, L p q t) = 0 := by
    simpa [L, T, gpePartial] using
      gpe_rectangle_impulse_balance mass gint hbar contDiff_const hψ hU hEq ht hpq hbox k
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have h₁ : a ≤ (b.1, c.2) := ⟨hab.1, hac.2⟩
  have h₂ : (a.1, d.2) ≤ b := ⟨hab.1, hdb.2⟩
  have h₃ : (a.1, c.2) ≤ (c.1, d.2) := ⟨hac.1, hcd.2⟩
  have h₄ : (d.1, c.2) ≤ (b.1, d.2) := ⟨hdb.1, hcd.2⟩
  have hsum : (∫ t in t₀..t₁,
      L a (b.1, c.2) t + L (a.1, d.2) b t +
      L (a.1, c.2) (c.1, d.2) t + L (d.1, c.2) (b.1, d.2) t) =
      ∫ t in t₀..t₁, L a b t - L c d t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact rectangle_force_four_strips k
      (fun j => (hT j).comp (continuous_const.prodMk continuous_id))
  rw [intervalIntegral.integral_sub (hint _ _ hab) (hint _ _ hcd),
    intervalIntegral.integral_add (((hint _ _ h₁).add (hint _ _ h₂)).add (hint _ _ h₃)) (hint _ _ h₄),
    intervalIntegral.integral_add ((hint _ _ h₁).add (hint _ _ h₂)) (hint _ _ h₃),
    intervalIntegral.integral_add (hint _ _ h₁) (hint _ _ h₂)] at hsum
  change (∫ t in t₀..t₁, L c d t) =
    wallShellMomentum hbar ψ k a c d b t₁ - wallShellMomentum hbar ψ k a c d b t₀ +
    (∫ t in t₀..t₁, L a b t)
  unfold wallShellMomentum
  linarith only [hsum, hbal _ _ h₁ hbot, hbal _ _ h₂ htop, hbal _ _ h₃ hleft, hbal _ _ h₄ hright]

/-- A uniform error for a signed edge difference scaled by edge length
also bounds the error in its integrated flux. -/
private theorem opposite_edge_error {R lead err : ℝ} (hR : 0 < R)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (-R) R, |(2 * R) * (f s - g s) - lead| ≤ err) :
    |((∫ s in -R..R, f s) - ∫ s in -R..R, g s) - lead| ≤ err := by
  have hlen : 0 < 2 * R := by positivity
  have hrange : -R ≤ R := by linarith
  let e (s : ℝ) := (2 * R) * (f s - g s) - lead
  have hdiff : Continuous (fun s => f s - g s) := hf.sub hg
  have hscaled : IntervalIntegrable (fun s => (2 * R) * (f s - g s)) volume (-R) R :=
    (hdiff.const_mul _).intervalIntegrable _ _
  have hlead : IntervalIntegrable (fun _ : ℝ => lead) volume (-R) R :=
    continuous_const.intervalIntegrable _ _
  have heq : (∫ s in -R..R, e s) =
      (2 * R) * (((∫ s in -R..R, f s) - ∫ s in -R..R, g s) - lead) := by
    unfold e
    rw [intervalIntegral.integral_sub hscaled hlead,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := e) (a := -R) (b := R) (C := err) (fun s hs => by
      rw [Real.norm_eq_abs]
      exact h s (Ioc_subset_Icc_self (uIoc_of_le hrange ▸ hs)))
  rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos hlen,
    abs_of_nonneg (sub_nonneg.mpr hrange)] at hbound
  have he : R - -R = 2 * R := by ring
  rw [he, mul_comm err] at hbound
  exact (mul_le_mul_iff_right₀ hlen).mp hbound

/-- If the two pairs of signed opposite-edge stresses have uniform leading
coefficients after multiplication by edge length, their time-integrated
sum is the limiting outer impulse. This allows a nonzero flux even when
the difference across each edge pair decays as the reciprocal of radius. -/
theorem tendsto_fixed_stress_impulse_of_opposite_edges (mass gint hbar : ℝ)
    {ψ : GPESpacetime → ℂ} (hψ : ContDiff ℝ 3 ψ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (k : Fin 2)
    {farX farY err : ℝ → ℝ} (hX : Continuous farX) (hY : Continuous farY)
    (herr : Tendsto err atTop (𝓝 0))
    (hedges : ∀ᶠ R in atTop, 0 < R ∧ ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-R) R,
      |(2 * R) * (gpeWaveStress mass gint hbar ψ 0 k (t, R, s) -
        gpeWaveStress mass gint hbar ψ 0 k (t, -R, s)) - farX t| ≤ err R ∧
      |(2 * R) * (gpeWaveStress mass gint hbar ψ 1 k (t, s, R) -
        gpeWaveStress mass gint hbar ψ 1 k (t, s, -R)) - farY t| ≤ err R) :
    Tendsto (fun R => fixedStressImpulse mass gint hbar ψ k (-R, -R) (R, R) t₀ t₁)
      atTop (𝓝 (∫ t in t₀..t₁, farX t + farY t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun R => (err R + err R) * |t₁ - t₀|)
    (Eventually.of_forall fun R => norm_nonneg _) ?_ ?_
  · filter_upwards [hedges] with R hR
    rcases hR with ⟨hR, he⟩
    let T (p : GPESpacetime) (j l : Fin 2) := gpeWaveStress mass gint hbar ψ j l p
    let L (t : ℝ) := rectangleForce (fun x j l => T (t, x) j l) k (-R, -R) (R, R)
    have hT j : Continuous (fun p => T p j k) :=
      (contDiff_gpeWaveStress mass gint hbar j k hψ).continuous
    have hRR : -R ≤ R := by linarith
    have hL : Continuous L := continuous_rectangle_force k hT _ _ ⟨hRR, hRR⟩
    have hfar : Continuous (fun t => farX t + farY t) := hX.add hY
    change ‖(∫ t in t₀..t₁, L t) - ∫ t in t₀..t₁, farX t + farY t‖ ≤
      (err R + err R) * |t₁ - t₀|
    rw [← intervalIntegral.integral_sub (hL.intervalIntegrable _ _)
      (hfar.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    have htt : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self (uIoc_of_le ht ▸ ht')
    have hx := opposite_edge_error hR
      ((hT 0).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      ((hT 0).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (fun s hs => (he t htt s hs).1)
    have hy := opposite_edge_error hR
      ((hT 1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((hT 1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun s hs => (he t htt s hs).2)
    change |L t - (farX t + farY t)| ≤ _
    unfold L rectangleForce
    have habs := (abs_add_le _ _).trans (add_le_add hy hx)
    convert habs using 1
    congr 1
    simp only [Function.comp_apply, id_eq]
    ring
  · simpa only [zero_add, zero_mul] using (herr.add herr).mul_const |t₁ - t₀|

/-- Taking the far-field limit in the shell balance leaves the fixed wall
impulse equal to the limiting fluid momentum change plus the integrated
leading stress flux at infinity. The input limits are the storage and
stress limits, respectively, which can be established independently. -/
theorem fixed_wall_impulse_at_infinity (mass gint hbar : ℝ) (ψ : GPESpacetime → ℂ)
    (k : Fin 2) (c d : ℝ × ℝ) (t₀ t₁ ΔP farImpulse : ℝ)
    (hbalance : ∀ᶠ R in atTop,
      fixedStressImpulse mass gint hbar ψ k c d t₀ t₁ =
        wallShellMomentum hbar ψ k (-R, -R) c d (R, R) t₁ -
        wallShellMomentum hbar ψ k (-R, -R) c d (R, R) t₀ +
        fixedStressImpulse mass gint hbar ψ k (-R, -R) (R, R) t₀ t₁)
    (hmomentum : Tendsto (fun R =>
      wallShellMomentum hbar ψ k (-R, -R) c d (R, R) t₁ -
      wallShellMomentum hbar ψ k (-R, -R) c d (R, R) t₀) atTop (𝓝 ΔP))
    (hfar : Tendsto (fun R =>
      fixedStressImpulse mass gint hbar ψ k (-R, -R) (R, R) t₀ t₁) atTop (𝓝 farImpulse)) :
    fixedStressImpulse mass gint hbar ψ k c d t₀ t₁ = ΔP + farImpulse :=
  tendsto_nhds_unique tendsto_const_nhds ((hmomentum.add hfar).congr'
    (hbalance.mono fun _ h => h.symm))

end Qatlib.Papers.SuperfoilLift19.LiftForce
