/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometrySectorBounds
public import Qatlib.Papers.AdiabEquiv04.MainResults.LateClockGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.FiniteSecondPerturbation

@[expose] public section

/-!
# The legal-space spectral gap of the geometrical clock

[AharonovEtAl2007Adiabatic], Lemma 4.6, applies the
one-dimensional clock bound to the actual legal two-dimensional
compression. The nonzero-input blocks remain above the
zero-input ground energy by the one-dimensional anchored bound.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Insert one clock vector in the all-zero-input block of the legal gamma coordinates. -/
def zeroInputLift {n R : ℕ} (v : Vector (Fin (clockLength n R + 1))) : Vector (HistoryCoord n R) :=
  fun a => if a.2 = (fun _ : Fin n => (0 : Fin 2)) then v a.1 else 0

/-- Adding the zero input label preserves the clock-vector norm. -/
theorem zero_input_lift_norm {n R : ℕ} (v : Vector (Fin (clockLength n R + 1))) :
    normSq (zeroInputLift (n := n) (R := R) v) = normSq v := by
  classical
  rw [geometry_legal_normSq, Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
  · simp [zeroInputLift]
  · intro x _ hx
    have he : (fun u : Fin (clockLength n R + 1) => zeroInputLift (n := n) (R := R) v (u, x)) = 0 := by
      funext u
      simp [zeroInputLift, hx]
    rw [he]
    simp [normSq]
  · simp

/-- The lifted Rayleigh expression is exactly that of the unpenalized clock. -/
theorem zero_input_lift_rayleigh {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (v : Vector (Fin (clockLength n R + 1))) :
    rayleigh (geometryLegalPath h C s).mat (zeroInputLift v) = rayleigh (HS0 (clockLength n R) s).mat v := by
  classical
  rw [geometry_legal_rayleigh h hL C, Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
  · simp [zeroInputLift, geometry_sector_zero]
  · intro x _ hx
    have he : (fun u : Fin (clockLength n R + 1) => zeroInputLift (n := n) (R := R) v (u, x)) = 0 := by
      funext u
      simp [zeroInputLift, hx]
    rw [he]
    simp [rayleigh]
  · simp

/-- Rescale a Rayleigh lower bound on normalized vectors to the original vector. -/
private theorem scale_rayleigh_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : ℝ) (v : Vector ι)
    (h : IsNormalized (unitVec v) → b ≤ rayleigh M (unitVec v)) :
    b * normSq v ≤ rayleigh M v := by
  by_cases hv : v = 0
  · subst v
    simp [rayleigh, normSq]
  · rw [rayleigh_unitVec M hv, mul_comm b]
    exact mul_le_mul_of_nonneg_left (h (normSq_unitVec hv)) (normSq_nonneg_aux v)

/-- A lower bound in every input block gives a lower bound on the full legal quadratic form. -/
private theorem geometry_rayleigh_lower {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s b : ℝ) (v : Vector (HistoryCoord n R)) (hv : IsNormalized v)
    (hb : ∀ x : CompBasis n,
      b * normSq (fun t : Fin (clockLength n R + 1) => v (t, x)) ≤
        rayleigh (geometrySector (clockLength n R) x s).mat (fun t => v (t, x))) :
    b ≤ rayleigh (geometryLegalPath h C s).mat v := by
  have he := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hb x)
  rw [← Finset.mul_sum, ← geometry_legal_normSq (n := n) (R := R) v, show normSq v = 1 from hv, mul_one] at he
  rwa [geometry_legal_rayleigh h hL C]

/-- Lemma 4.6 on the actual compressed path, with an explicit stronger inverse-square bound. -/
theorem geometry_legal_energy_gap {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let hc : 0 < Fintype.card (Fin (clockLength n R + 1)) := by simp
    let hh : 0 < Fintype.card (HistoryCoord n R) := Fintype.card_pos_iff.mpr inferInstance
    groundEnergy (geometryLegalPath h C s) hh = groundEnergy (HS0 (clockLength n R) s) hc ∧
      GapAtLeast (geometryLegalPath h C s) (1 / (6 * (clockLength n R : ℝ) ^ 2)) := by
  classical
  intro hc hh
  let L := clockLength n R
  let H := geometryLegalPath h C s
  let A := HS0 L s
  let a := groundEnergy A hc
  let d := 1 / (6 * (L : ℝ) ^ 2)
  let x₀ : CompBasis n := fun _ => 0
  have htwo : 2 ≤ Fintype.card (HistoryCoord n R) := by
    change 2 ≤ Fintype.card (Fin (L + 1) × CompBasis n)
    have hn : 0 < Fintype.card (CompBasis n) := Fintype.card_pos_iff.mpr inferInstance
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (show 2 ≤ L + 1 by change 1 ≤ L at hL; omega).trans (Nat.le_mul_of_pos_right _ hn)
  have hLp : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hLp
  have hd : 0 < d := by dsimp only [d]; positivity
  have hcompare : d ≤ 1 / (4 * (L : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (L : ℝ)]
  obtain ⟨hclock, hgap⟩ := uniform_clock_gap L hL s hs hs'
  have hsecond : a + d ≤ secondLowestEnergy A hclock := by
    change d ≤ secondLowestEnergy A hclock - a at hgap
    linarith
  obtain ⟨ζ, hζ⟩ := exists_groundVec A hc
  let z := zeroInputLift (n := n) (R := R) ζ
  have hzn : IsNormalized z := (zero_input_lift_norm ζ).trans hζ.1
  have hzr : rayleigh H.mat z = a :=
    (zero_input_lift_rayleigh h hL C s ζ).trans (rayleigh_of_groundVector A hc ζ hζ)
  have hOrth (v : Vector (HistoryCoord n R)) :
      (star z) ⬝ᵥ v = (star ζ) ⬝ᵥ (fun t : Fin (L + 1) => v (t, x₀)) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x₀]
    · apply Finset.sum_congr rfl
      intro t _
      change star (if x₀ = (fun _ : Fin n => (0 : Fin 2)) then ζ t else 0) * v (t, x₀) =
        star (ζ t) * v (t, x₀)
      rw [ite_eq_left rfl]
    · intro x _ hx
      simp [z, zeroInputLift, show x ≠ (fun _ : Fin n => (0 : Fin 2)) from hx]
    · simp
  have hOther (x : CompBasis n) (hx : x ≠ x₀) (v : Vector (Fin (L + 1))) :
      (a + d) * normSq v ≤ rayleigh (geometrySector L x s).mat v := by
    apply scale_rayleigh_lower
    intro hv
    exact (add_le_add le_rfl hcompare).trans
      (geometry_sector_separation hL x hx s hs hs' hc (unitVec v) hv)
  have hAll (v : Vector (HistoryCoord n R)) (hv : IsNormalized v) :
      a ≤ rayleigh H.mat v := by
    apply geometry_rayleigh_lower h hL C s a v hv
    intro x
    by_cases hx : x = x₀
    · subst x
      rw [show geometrySector L x₀ s = A from geometry_sector_zero n L s]
      exact scale_rayleigh_lower A.mat a _ (fun hw => groundEnergy_le_rayleigh A hc _ hw)
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hd] : a ≤ a + d)
        (normSq_nonneg_aux _)).trans (hOther x hx _)
  have hAbove (v : Vector (HistoryCoord n R)) (hv : IsNormalized v)
      (hov : (star z) ⬝ᵥ v = 0) : a + d ≤ rayleigh H.mat v := by
    apply geometry_rayleigh_lower h hL C s (a + d) v hv
    intro x
    by_cases hx : x = x₀
    · subst x
      rw [show geometrySector L x₀ s = A from geometry_sector_zero n L s]
      let u : Vector (Fin (L + 1)) := fun t => v (t, x₀)
      have ho : (star ζ) ⬝ᵥ u = 0 := (hOrth v).symm.trans hov
      apply scale_rayleigh_lower
      intro hw
      have horthUnit : (star ζ) ⬝ᵥ unitVec u = 0 := by
        rw [unitVec, dotProduct_smul, ho, smul_zero]
      exact hsecond.trans
        (secondLowest_le_rayleigh_of_orth_ground A hclock ζ (unitVec u) hζ hw horthUnit)
    · exact hOther x hx _
  have hz : IsGroundVector H z := ⟨hzn, fun v hv => hzr.trans_le (hAll v hv)⟩
  have hground : groundEnergy H hh = a := (rayleigh_of_groundVector H hh z hz).symm.trans hzr
  obtain ⟨v, hv, hvo, hvr⟩ := exists_low_rayleigh_orth H htwo z
  have hnext := (hAbove v hv hvo).trans hvr
  refine ⟨hground, htwo, ?_⟩
  change d ≤ secondLowestEnergy H htwo - groundEnergy H hh
  rw [hground]
  linarith only [hnext]

/-- The inverse-cubic form stated in Lemma 4.6 follows uniformly over the full path. -/
theorem geometry_legal_gap_cubic {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    GapAtLeast (geometryLegalPath h C s) (1 / (6 * (clockLength n R : ℝ) ^ 3)) := by
  obtain ⟨hc, hg⟩ := (geometry_legal_energy_gap h hL C s hs hs').2
  have hLr : 1 ≤ (clockLength n R : ℝ) := by exact_mod_cast hL
  have hcompare : 1 / (6 * (clockLength n R : ℝ) ^ 3) ≤
      1 / (6 * (clockLength n R : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hLr (sq_nonneg (clockLength n R : ℝ))]
  exact ⟨hc, hcompare.trans hg⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
