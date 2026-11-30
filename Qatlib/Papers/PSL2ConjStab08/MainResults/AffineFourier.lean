/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Qatlib.Papers.PSL2ConjStab08.MainResults.BorelAffineSolvability
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier readout on the affine frequency orbit

In [DenneyMooreRussell2008], Section 6, the translated affine representation state
has one equal-magnitude amplitude for every nonzero frequency. The inverse additive
Fourier transform gives a probability of `1 - 1/q` at the translation and
`1/(q(q-1))` at each other outcome. This calculation starts with the stated
representation state. The projective special linear case uses smaller frequency
orbits and has its own readout formula.
-/

noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.PSL2ConjStab08.MainResults.AffineFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The inverse Fourier amplitude of the affine state with translation `b` at outcome `ℓ`.
The two normalization factors come from the ambient transform and the nonzero orbit. -/
def readout (χ : AddChar F ℂ) (b ℓ : F) : ℂ :=
  (∑ j ∈ (Finset.univ : Finset F).erase 0, χ ((b - ℓ) * j)) /
    (Real.sqrt ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) : ℂ)

omit [DecidableEq F] in
/-- Changing variables by a nonzero multiplier preserves additive-character cancellation. -/
private theorem sum_scaled_character_zero (χ : AddChar F ℂ) (hχ : χ ≠ 0)
    (d : F) (hd : d ≠ 0) : ∑ j : F, χ (d * j) = 0 := by
  let e : F ≃ F :=
    { toFun := fun x => d * x
      invFun := fun x => d⁻¹ * x
      left_inv := fun x => by simp [hd]
      right_inv := fun x => by simp [hd] }
  rw [Fintype.sum_equiv e (fun j => χ (d * j)) χ (by intro j; rfl)]
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr hχ

/-- The squared Fourier amplitudes give the affine/PGL frequencies used by the decoder in
[DenneyMooreRussell2008], Sections 5 and 6. -/
theorem readout_probability (χ : AddChar F ℂ) (hχ : χ ≠ 0)
    (hq : 2 ≤ Fintype.card F) (b ℓ : F) :
    Complex.normSq (readout χ b ℓ) =
      if ℓ = b then 1 - 1 / (Fintype.card F : ℝ)
      else 1 / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) := by
  let q : ℝ := Fintype.card F
  have hq₂ : 2 ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hq
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  unfold readout
  change Complex.normSq
    ((∑ j ∈ (Finset.univ : Finset F).erase 0, χ ((b - ℓ) * j)) /
      (Real.sqrt (q * (q - 1)) : ℂ)) = _
  rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (mul_nonneg hq₀.le hq₁.le)]
  by_cases hb : ℓ = b
  · subst ℓ
    simp only [sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Complex.normSq_natCast]
    have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    change (q - 1) * (q - 1) / (q * (q - 1)) = 1 - 1 / q
    field_simp
  · have hsum := sum_scaled_character_zero χ hχ (b - ℓ) (sub_ne_zero.mpr (Ne.symm hb))
    have ha := Finset.sum_erase_add (s := (Finset.univ : Finset F))
      (f := fun j => χ ((b - ℓ) * j)) (Finset.mem_univ (0 : F))
    rw [hsum, mul_zero, AddChar.map_zero_eq_one] at ha
    have hnonzero : (∑ j ∈ (Finset.univ : Finset F).erase 0, χ ((b - ℓ) * j)) = -1 :=
      eq_neg_of_add_eq_zero_left ha
    simp [hnonzero, hb, q]

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.PSL2ConjStab08.MainResults.BorelAffineSolvability

/-- The distribution of the affine Fourier readout admits the paper's logarithmic sample bound
for recovering the hidden translation, with outcomes indexed by any finite-field enumeration. -/
theorem readout_sample_efficient (χ : AddChar F ℂ) (hχ : χ ≠ 0)
    (m : ℕ) (hq : 3 ≤ m + 1) (e : F ≃ Fin (m + 1)) :
    ∃ law : Fin (m + 1) → FinDist (Fin (m + 1)),
      (∀ b ℓ, (law b).prob ℓ = Complex.normSq (readout χ (e.symm b) (e.symm ℓ))) ∧
      SampleEfficientIdentification law := by
  let q : ℝ := ((m + 1 : ℕ) : ℝ)
  have hc : Fintype.card F = m + 1 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hprob (b ℓ : Fin (m + 1)) :
      Complex.normSq (readout χ (e.symm b) (e.symm ℓ)) =
        if ℓ = b then 1 - 1 / q else 1 / (q * (q - 1)) := by
    have hf : 2 ≤ Fintype.card F := by omega
    simp only [readout_probability χ hχ hf, hc, e.symm.apply_eq_iff_eq, q]
  let law (b : Fin (m + 1)) : FinDist (Fin (m + 1)) :=
    { prob := fun ℓ => Complex.normSq (readout χ (e.symm b) (e.symm ℓ))
      nonneg := fun ℓ => Complex.normSq_nonneg _
      sum_one := by
        simp_rw [hprob]
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun ℓ => if ℓ = b then 1 - 1 / q else 1 / (q * (q - 1))) (Finset.mem_univ b)]
        rw [ite_eq_left rfl]
        have hs :
            (∑ ℓ ∈ Finset.univ.erase b, if ℓ = b then 1 - 1 / q else 1 / (q * (q - 1))) =
              ∑ _ℓ ∈ Finset.univ.erase b, 1 / (q * (q - 1)) := by
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          rw [ite_eq_right (Finset.ne_of_mem_erase hℓ)]
        rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        have hm : (m : ℝ) = q - 1 := by simp [q]
        rw [hm]
        have hq₀ : 0 < q := by positivity
        have hq₁ : q - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ q := by
            change (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
            exact_mod_cast hq
          linarith
        field_simp [hq₀.ne', hq₁]
        ring }
  exact ⟨law, fun _ _ => rfl, borel_hsp_efficient m hq law hprob⟩

/-- The off-target formula printed for odd phase in the projective special linear case,
together with the paper's hit probability, has total mass `3/4 - 1/(4q)`. This tests
the displayed scalar expressions as a proposed law over all `q` outcomes. -/
theorem printed_psl_odd_phase_total (q : ℝ) (hq : 1 < q) :
    (q - 1) / (2 * q) + (q - 1) * ((q + 1) / (4 * q * (q - 1))) =
      3 / 4 - 1 / (4 * q) := by
  have hq₀ : q ≠ 0 := by linarith
  have hq₁ : q - 1 ≠ 0 := by linarith
  field_simp
  ring

end Qatlib.Papers.PSL2ConjStab08.MainResults.AffineFourier
