/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DistTesting09.MainResults.Uniformity

@[expose] public section

/-!
# Integer sample sizes for the original uniformity tester

The bounds used in the proof of Lemma 2 of arXiv:0907.3920v1 allow a rounded
sample size rather than requiring that a real cube root be an integer.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.DistTesting09.MainResults.Defs
open Qatlib.Papers.DistTesting09.MainResults.Uniformity

namespace Qatlib.Papers.DistTesting09.AmpEstimation

variable {N M : ℕ}

/-- The no-big-elements bound requires only the lower cubic sample-size inequality. -/
theorem utest_no_big_rounded [NeZero N] (p : Dist N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hnu : nonuniform ε p) (hnb : noBigElements p M) :
    (3 : ℝ) / 4 ≤ probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'

  have hP := prop2_inner_lower ε p hε.le hnu
  have hPpos : 0 < inner p p :=
    lt_of_lt_of_le (div_pos (by positivity) hNpos) hP
  have hNP : 1 ≤ (N : ℝ) * inner p p := by
    have h2 := (div_le_iff₀ hNpos).mp hP
    nlinarith [h2, sq_nonneg ε]

  have hvar := variance_id_le p (1 / (2 * (M : ℝ) ^ 2)) hnb
  have hvarM : (M : ℝ) * p.variance p.prob ≤ inner p p / (2 * (M : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hvar hMpos.le
    calc (M : ℝ) * p.variance p.prob
        ≤ (M : ℝ) * ((1 / (2 * (M : ℝ) ^ 2)) * inner p p) := this
      _ = inner p p / (2 * (M : ℝ)) := by
          field_simp [hMne]

  set E : ℝ := (M : ℝ) * inner p p with hE
  set t : ℝ := (ε ^ 2 / 4) * E with ht
  have hEpos : 0 < E := mul_pos hMpos hPpos
  have htpos : 0 < t := by
    rw [ht]
    exact mul_pos (div_pos (pow_pos hε 2) (by norm_num)) hEpos
  have hcheb := sampleSum_chebyshev (M := M) p t htpos
  have ht2 : t ^ 2 = (ε ^ 4 / 16) * E ^ 2 := by
    rw [ht]; ring

  have hratio : ((M : ℝ) * p.variance p.prob) / t ^ 2 ≤ (1 : ℝ) / 4 := by
    have hsuff : inner p p / (2 * (M : ℝ)) ≤ (1 / 4) * t ^ 2 := by
      have hprod : inner p p ≤ (N : ℝ) * inner p p * inner p p := by
        have := mul_le_mul_of_nonneg_right hNP (le_of_lt hPpos)
        simpa [mul_assoc] using! this
      have hkey : 32 * inner p p ≤ 64 * (M : ℝ) * ((1 / 4) * t ^ 2) := by
        rw [ht2, hE]
        have hkey2 := mul_le_mul_of_nonneg_right hMl (sq_nonneg (inner p p))
        nlinarith only [hkey2, hprod]
      calc inner p p / (2 * (M : ℝ)) = (32 * inner p p) / (64 * (M : ℝ)) := by
            field_simp [hMne]; ring
        _ ≤ (64 * (M : ℝ) * ((1 / 4) * t ^ 2)) / (64 * (M : ℝ)) :=
            div_le_div_of_nonneg_right hkey (by linarith [hMpos])
        _ = (1 / 4) * t ^ 2 := by
            rw [div_eq_iff (mul_ne_zero (by norm_num) hMne)]
            ring
    rw [div_le_iff₀ (pow_pos htpos 2)]
    linarith [hvarM, hsuff]

  have hthr : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ E - t := by
    have hcoef : (1 + ε ^ 2 / 2) ≤ (1 - ε ^ 2 / 4) * (1 + ε ^ 2) := by
      have hε2le : ε ^ 2 ≤ 1 := by nlinarith [hε.le, hε1]
      have hkey4 : 0 ≤ ε ^ 2 * (1 - ε ^ 2) :=
        mul_nonneg (sq_nonneg ε) (by linarith)
      nlinarith [hkey4]
    have hcoefnn : 0 ≤ 1 - ε ^ 2 / 4 := by nlinarith [sq_nonneg ε, hε.le, hε1]
    have hMNonneg : (0 : ℝ) ≤ (M : ℝ) / (N : ℝ) := div_nonneg hMpos.le hNpos.le
    have h2 : (1 + ε ^ 2 / 2) * ((M : ℝ) / (N : ℝ))
        ≤ (1 - ε ^ 2 / 4) * (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef hMNonneg
    have hElb : (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)) ≤ E := by
      have h3 := mul_le_mul_of_nonneg_left hP hMpos.le
      calc (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)) = (M : ℝ) * ((1 + ε ^ 2) / (N : ℝ)) := by ring
        _ ≤ (M : ℝ) * inner p p := h3
        _ = E := hE.symm
    have h4 : (1 - ε ^ 2 / 4) * (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)) ≤ E - t := by
      have h5 : (1 - ε ^ 2 / 4) * ((1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)))
          ≤ (1 - ε ^ 2 / 4) * E := mul_le_mul_of_nonneg_left hElb hcoefnn
      have h6 : (1 - ε ^ 2 / 4) * E = E - t := by rw [ht]; ring
      calc (1 - ε ^ 2 / 4) * (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ))
          = (1 - ε ^ 2 / 4) * ((1 + ε ^ 2) * ((M : ℝ) / (N : ℝ))) := by ring
        _ ≤ (1 - ε ^ 2 / 4) * E := h5
        _ = E - t := h6
    calc (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)
        = (1 + ε ^ 2 / 2) * ((M : ℝ) / (N : ℝ)) := by ring
      _ ≤ (1 - ε ^ 2 / 4) * (1 + ε ^ 2) * ((M : ℝ) / (N : ℝ)) := h2
      _ ≤ E - t := h4
  have hincl : ∀ S : Fin M → Fin N,
      ¬ ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S) →
        t ≤ |sampleSum p S - E| := by
    intro S hS
    have hlt : sampleSum p S < (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) := not_le.mp hS
    have hlt' : sampleSum p S < E - t := lt_of_lt_of_le hlt hthr
    have hpos : 0 < E - sampleSum p S := by linarith
    rw [abs_sub_comm, abs_of_pos hpos]
    linarith

  have hfail : p.probEvent (L := M)
      (fun S => ¬ ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) ≤ (1 : ℝ) / 4 := by
    have hmono : p.probEvent (L := M)
        (fun S => ¬ ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S))
        ≤ p.probEvent (L := M) (fun S => t ≤ |sampleSum p S - E|) :=
      probEvent_mono p _ _ hincl
    have hcheb' : p.probEvent (L := M) (fun S => t ≤ |sampleSum p S - E|) ≤ (1 : ℝ) / 4 :=
      le_trans hcheb hratio
    linarith

  have hcompl := probEvent_compl (M := M) p
    (fun S => (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)
  have hlt : p.probEvent (L := M)
      (fun S => ¬ ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) ≤ (1 : ℝ) / 4 := hfail
  unfold probSampleSumGe
  linarith

/-- The many-big-elements bound keeps the source score above three halves of the uniform benchmark for rounded sample sizes. -/
theorem utest_many_big_rounded [NeZero N] (p : Dist N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) (hMu : 3 * (ε ^ 4 * (M : ℝ) ^ 3) ≤ 128 * (N : ℝ))
    (hmany : manyBig p M ε) :
    (1 : ℝ) / 2 ≤ probSampleSumGe p M ((3/2 : ℝ) * (M : ℝ) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hεne : ε ≠ 0 := hε.ne'
  have hαpos : 0 < alpha ε := by rw [alpha]; positivity
  have hα8 : (8 : ℝ) ≤ alpha ε := by
    have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
    rw [alpha, le_div_iff₀ (pow_pos hε 4)]
    nlinarith
  set w : ℝ := wBig p M with hw
  have hwval : w = ∑ x ∈ bigSet p M, p.prob x := by rw [hw]; rfl
  have hmany' : alpha ε / (M : ℝ) < w := hmany
  have hMw : (M : ℝ) * w > alpha ε := by
    have h := (div_lt_iff₀ hMpos).mp hmany'
    linarith
  have hwpos : 0 < w := by
    have h : 0 < alpha ε / (M : ℝ) := div_pos hαpos hMpos
    linarith

  have hexp : (independent (fun _ : Fin M => p)).expect (fun S => hitCount (bigSet p M) S)
      = (M : ℝ) * w := by
    rw [hitCount_expect, hwval]
  have hvar : (independent (fun _ : Fin M => p)).variance (fun S => hitCount (bigSet p M) S)
      ≤ (M : ℝ) * w := by
    rw [hwval]
    exact hitCount_variance_le p (bigSet p M)

  have hMwpos : 0 < (M : ℝ) * w := mul_pos hMpos hwpos
  have hcheb := chebyshev (independent (fun _ : Fin M => p))
    (fun S => hitCount (bigSet p M) S) ((M : ℝ) * w / 2) (by linarith)
  have hMwne : (M : ℝ) * w ≠ 0 := hMwpos.ne'
  rw [hexp] at hcheb
  have hratio : ((M : ℝ) * w) / ((M : ℝ) * w / 2) ^ 2 ≤ (1 : ℝ) / 2 := by
    have h4 : ((M : ℝ) * w) / ((M : ℝ) * w / 2) ^ 2 = 4 / ((M : ℝ) * w) := by
      field_simp [hMwne]
      ring
    rw [h4, div_le_iff₀ hMwpos]
    nlinarith [hMw, hα8]
  have hcheb' : eventMass (independent (fun _ : Fin M => p))
      (fun S => (M : ℝ) * w / 2 ≤ |hitCount (bigSet p M) S - (M : ℝ) * w|)
      ≤ (1 : ℝ) / 2 := by
    calc eventMass (independent (fun _ : Fin M => p))
          (fun S => (M : ℝ) * w / 2 ≤ |hitCount (bigSet p M) S - (M : ℝ) * w|)
        ≤ ((independent (fun _ : Fin M => p)).variance (fun S => hitCount (bigSet p M) S))
            / ((M : ℝ) * w / 2) ^ 2 := hcheb
      _ ≤ ((M : ℝ) * w) / ((M : ℝ) * w / 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar (by positivity)
      _ ≤ (1 : ℝ) / 2 := hratio

  have hsub₁ : ∀ S : Fin M → Fin N,
      hitCount (bigSet p M) S < alpha ε / 2 →
        (M : ℝ) * w / 2 ≤ |hitCount (bigSet p M) S - (M : ℝ) * w| := by
    intro S hS
    have hlt : hitCount (bigSet p M) S < (M : ℝ) * w := by nlinarith [hS, hMw]
    have hhalf : 2 * hitCount (bigSet p M) S < (M : ℝ) * w := by nlinarith [hS, hMw]
    have hpos : 0 < (M : ℝ) * w - hitCount (bigSet p M) S := by linarith
    rw [abs_sub_comm, abs_of_pos hpos]
    linarith
  have hfail : p.probEvent (L := M)
      (fun S => hitCount (bigSet p M) S < alpha ε / 2) ≤ (1 : ℝ) / 2 := by
    rw [← eventMass_independent_const p
      (fun S : Fin M → Fin N => hitCount (bigSet p M) S < alpha ε / 2)]
    exact le_trans (eventMass_mono _ _ _ hsub₁) hcheb'

  have hthr : (3/2 : ℝ) * (M : ℝ) / (N : ℝ) ≤
      64 / (ε ^ 4 * (M : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ hNpos (by positivity)).mpr
    nlinarith only [hMu]

  have hsub₂ : ∀ S : Fin M → Fin N,
      alpha ε / 2 ≤ hitCount (bigSet p M) S →
        (3/2 : ℝ) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S := by
    intro S hS
    have hpoint : ∀ a : Fin M,
        (if S a ∈ bigSet p M then (1 : ℝ) / (2 * (M : ℝ) ^ 2) else 0) ≤ p.prob (S a) := by
      intro a
      by_cases ha : S a ∈ bigSet p M
      · simp only [ha, ite_true]
        exact le_of_lt (Finset.mem_filter.mp ha).2
      · simp only [ha, ite_false]
        exact p.nonneg _
    have hsum_le : (∑ a, (if S a ∈ bigSet p M then (1 : ℝ) / (2 * (M : ℝ) ^ 2) else 0))
        ≤ sampleSum p S := Finset.sum_le_sum fun a _ => hpoint a
    have hpull : (∑ a, (if S a ∈ bigSet p M then (1 : ℝ) / (2 * (M : ℝ) ^ 2) else 0))
        = (1 / (2 * (M : ℝ) ^ 2)) * hitCount (bigSet p M) S := by
      simp only [hitCount]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases ha : S a ∈ bigSet p M <;> simp [ha]
    rw [hpull] at hsum_le
    have hval : (1 / (2 * (M : ℝ) ^ 2)) * (alpha ε / 2) = 64 / (ε ^ 4 * (M : ℝ) ^ 2) := by
      rw [alpha]; field_simp [hMne, hεne]; ring
    have h1 : (1 / (2 * (M : ℝ) ^ 2)) * (alpha ε / 2)
        ≤ (1 / (2 * (M : ℝ) ^ 2)) * hitCount (bigSet p M) S :=
      mul_le_mul_of_nonneg_left hS (le_of_lt (div_pos one_pos
        (by nlinarith [hMpos] : (0 : ℝ) < 2 * (M : ℝ) ^ 2)))
    rw [hval] at h1
    exact hthr.trans (h1.trans hsum_le)

  have hge : (1 : ℝ) / 2 ≤ p.probEvent (L := M)
      (fun S => alpha ε / 2 ≤ hitCount (bigSet p M) S) := by
    have hcompl := probEvent_compl (M := M) p
      (fun S => alpha ε / 2 ≤ hitCount (bigSet p M) S)
    have hlt : p.probEvent (L := M)
        (fun S => ¬ (alpha ε / 2 ≤ hitCount (bigSet p M) S)) ≤ (1 : ℝ) / 2 := by
      have heq : p.probEvent (L := M)
            (fun S => ¬ (alpha ε / 2 ≤ hitCount (bigSet p M) S))
          = p.probEvent (L := M)
            (fun S => hitCount (bigSet p M) S < alpha ε / 2) := by
        apply le_antisymm
        · apply probEvent_mono
          intro S hS
          exact not_le.mp hS
        · apply probEvent_mono
          intro S hS
          exact not_le.mpr hS
      rw [heq]
      exact hfail
    linarith
  unfold probSampleSumGe
  exact le_trans hge (probEvent_mono p _ _ hsub₂)

/-- The few-big-elements renormalization bound survives rounding the sample count up. -/
theorem rounded_big_mass_le (p : Dist N) (ε : ℝ) (hε : 0 < ε)
    (hM : 0 < M) (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hfew : fewBig p M ε) (hNlarge : (2 : ℝ) ^ 37 ≤ ε ^ 14 * (N : ℝ)) :
    wBig p M ≤ ε ^ 2 / 64 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h2 : (16384 : ℝ) ^ 3 ≤ (ε ^ 6 * (M : ℝ)) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left hMl (pow_nonneg hε.le 14)
    nlinarith only [hh, hNlarge]
  have hnn : 0 ≤ ε ^ 6 * (M : ℝ) := by positivity
  have h3 : (16384 : ℝ) ≤ ε ^ 6 * (M : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 16384) hnn
      (by norm_num : (3 : ℕ) ≠ 0)).mp h2
  have hden : 0 < ε ^ 4 * (M : ℝ) := by positivity
  have hstep : 256 / (ε ^ 4 * (M : ℝ)) ≤ ε ^ 2 / 64 := by
    rw [div_le_iff₀ hden]
    nlinarith [h3]
  calc wBig p M ≤ alpha ε / (M : ℝ) := hfew
    _ = 256 / ε ^ 4 / (M : ℝ) := by rw [alpha]
    _ = 256 / (ε ^ 4 * (M : ℝ)) := by rw [div_div]
    _ ≤ ε ^ 2 / 64 := hstep

/-- The few-big-elements bound requires only the lower cubic sample-size inequality. -/
theorem utest_few_big_rounded [NeZero N] (p : Dist N) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hM : 0 < M)
    (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hnu : nonuniform ε p) (hfew : fewBig p M ε)
    (hNlarge : (2 : ℝ) ^ 37 ≤ ε ^ 14 * (N : ℝ)) :
    (1 - wBig p M) ^ M * (2 / 3)
      ≤ probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hw64 : wBig p M ≤ ε ^ 2 / 64 := rounded_big_mass_le p ε hε hM hMl hfew hNlarge
  have hw0 : 0 ≤ wBig p M := wBig_nonneg p M
  have hw1 : wBig p M < 1 := by nlinarith [hw64, hε.le, hε2]
  have h1w : 0 < 1 - wBig p M := by linarith
  have hε'pos : 0 < ε - 2 * wBig p M := by nlinarith [hw64, hε, hε2]
  set B : Finset (Fin N) := bigSet p M with hBdef
  have hmass : massOf p B = wBig p M := rfl
  have hwB1 : massOf p B < 1 := by rw [hmass]; exact hw1
  set q : Dist N := renormalizeOff p B hwB1 with hqdef
  have hqnu : nonuniform (ε - 2 * wBig p M) q := by
    have h := prop3_renormalize_nonuniform p ε hwB1 hnu
    simpa only [q] using! h

  have hD0 : 0 ≤ (1 : ℝ) / (2 * (M : ℝ) ^ 2) := by positivity
  have hDoff : ∀ i, i ∉ B → p.prob i ≤ 1 / (2 * (M : ℝ) ^ 2) := by
    intro i hi
    by_contra hcon
    have hlt : (1 : ℝ) / (2 * (M : ℝ) ^ 2) < p.prob i := not_le.mp hcon
    have hmem : i ∈ bigSet p M := by
      simp only [bigSet]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    exact hi (by rw [hBdef]; exact hmem)
  have hD : ∀ i, q.prob i ≤ (1 / (2 * (M : ℝ) ^ 2)) / (1 - wBig p M) := by
    intro i
    have h := renormalizeOff_le_sup p B hwB1 (1 / (2 * (M : ℝ) ^ 2)) hD0 hDoff i
    simpa only [q, hmass] using! h

  have he'le : ε - 2 * wBig p M ≤ 1 / 2 := by nlinarith [hw0, hε2]
  have hfac : 0 ≤ 1 - (ε - 2 * wBig p M) ^ 2 / 4 := by nlinarith [hε'pos, he'le]
  have hthr : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
      ≤ (1 - (ε - 2 * wBig p M) ^ 2 / 4) * ((M : ℝ) * inner q q) := by
    have hPlow := prop2_inner_lower (ε - 2 * wBig p M) q hε'pos.le hqnu
    have hMPlow : (M : ℝ) * ((1 + (ε - 2 * wBig p M) ^ 2) / (N : ℝ))
        ≤ (M : ℝ) * inner q q :=
      mul_le_mul_of_nonneg_left hPlow hMpos.le
    have hstep1 : (1 - (ε - 2 * wBig p M) ^ 2 / 4)
          * ((M : ℝ) * ((1 + (ε - 2 * wBig p M) ^ 2) / (N : ℝ)))
        ≤ (1 - (ε - 2 * wBig p M) ^ 2 / 4) * ((M : ℝ) * inner q q) :=
      mul_le_mul_of_nonneg_left hMPlow hfac
    have hnum := few_big_threshold ε (wBig p M) hε hε2 hw0 hw64
    have hMN : (0 : ℝ) ≤ (M : ℝ) / (N : ℝ) := div_nonneg hMpos.le hNpos.le
    have hstep2 : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
        ≤ ((1 - (ε - 2 * wBig p M) ^ 2 / 4) * (1 + (ε - 2 * wBig p M) ^ 2))
            * ((M : ℝ) / (N : ℝ)) := by
      have hE : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
          = ((1 + ε ^ 2 / 2) / (1 - wBig p M)) * ((M : ℝ) / (N : ℝ)) := by ring_nf
      rw [hE]
      exact mul_le_mul_of_nonneg_right hnum hMN
    have hstep3 : ((1 - (ε - 2 * wBig p M) ^ 2 / 4) * (1 + (ε - 2 * wBig p M) ^ 2))
            * ((M : ℝ) / (N : ℝ))
        = (1 - (ε - 2 * wBig p M) ^ 2 / 4)
            * ((M : ℝ) * ((1 + (ε - 2 * wBig p M) ^ 2) / (N : ℝ))) := by ring_nf
    calc (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
        ≤ ((1 - (ε - 2 * wBig p M) ^ 2 / 4) * (1 + (ε - 2 * wBig p M) ^ 2))
            * ((M : ℝ) / (N : ℝ)) := hstep2
      _ = (1 - (ε - 2 * wBig p M) ^ 2 / 4)
            * ((M : ℝ) * ((1 + (ε - 2 * wBig p M) ^ 2) / (N : ℝ))) := hstep3
      _ ≤ (1 - (ε - 2 * wBig p M) ^ 2 / 4) * ((M : ℝ) * inner q q) := hstep1

  have hcheb := probSampleSumGe_of_thr q
    ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M))
    (ε - 2 * wBig p M) hε'pos M hM
    ((1 / (2 * (M : ℝ) ^ 2)) / (1 - wBig p M)) (div_nonneg hD0 h1w.le) hD hqnu hthr
  have hratio : 16 * ((1 / (2 * (M : ℝ) ^ 2)) / (1 - wBig p M)) * (N : ℝ)
      / ((ε - 2 * wBig p M) ^ 4 * (M : ℝ)) ≤ 1 / 3 := by
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hSne : ε - 2 * wBig p M ≠ 0 := hε'pos.ne'
    have hfactor : 32 * (N : ℝ) / (M : ℝ)^3 ≤ ε^4 :=
      (div_le_iff₀ (pow_pos hMpos 3)).mpr hMl
    calc
      _ = (32 * (N : ℝ) / (M : ℝ)^3) /
          (4 * (1 - wBig p M) * (ε - 2 * wBig p M)^4) := by
        field_simp [hMne, h1w.ne', hSne]
        ring
      _ ≤ ε^4 / (4 * (1 - wBig p M) * (ε - 2 * wBig p M)^4) :=
        div_le_div_of_nonneg_right hfactor (by positivity)
      _ ≤ 1 / 3 := by
        have hleft : (15 : ℝ)/16 ≤ 1 - wBig p M := by
          nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε2)]
        have hright : (31 : ℝ)/32 * ε ≤ ε - 2 * wBig p M := by
          nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε2)]
        have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ (31 : ℝ)/32 * ε) hright 4
        have hproduct := mul_le_mul hleft hPow (by positivity) h1w.le
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [hproduct, pow_nonneg hε.le 4]
  have hPq : (2 : ℝ) / 3
      ≤ probSampleSumGe q M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)) := by
    simp only [probSampleSumGe]
    have hc := probEvent_compl (M := M) q
      (fun S => (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S)
    have hle : q.probEvent (L := M)
        (fun S => ¬ ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S))
        ≤ 1 / 3 := le_trans hcheb hratio
    linarith [hc, hle]

  have hPY : q.probEvent (L := M)
        (fun S => (∀ a, S a ∉ B) ∧
          ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S))
      = q.probEvent (L := M)
        (fun S => (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S) := by
    apply probEvent_congr_of_probOf_zero
    intro S hne
    by_cases hav : ∀ a, S a ∉ B
    · exact absurd (propext ⟨fun h => h.2, fun h => ⟨hav, h⟩⟩) hne
    · exact renormalizeOff_probOf_of_not_avoid p B hwB1 S hav
  have hPP' : q.probEvent (L := M)
        (fun S => (∀ a, S a ∉ B) ∧
          ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S))
      = q.probEvent (L := M)
        (fun S => (∀ a, S a ∉ B) ∧
          ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S)) := by
    apply probEvent_congr_of_probOf_zero
    intro S hne
    by_cases hav : ∀ a, S a ∉ B
    · exfalso
      apply hne
      apply propext
      constructor
      · intro h
        have hs := sampleSum_renormalizeOff p B hwB1 S hav
        have hle : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
            ≤ sampleSum p S / (1 - wBig p M) := by
          have hE : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
              = ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) / (1 - wBig p M) := by ring_nf
          rw [hE]
          exact div_le_div_of_nonneg_right h.2 h1w.le
        refine ⟨hav, ?_⟩
        rw [hs, hmass]
        exact hle
      · intro h
        have hs := sampleSum_renormalizeOff p B hwB1 S hav
        have hle : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S := by
          rw [hs, hmass] at h
          have hE : (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M)
              = ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) / (1 - wBig p M) := by ring_nf
          rw [hE] at h
          exact (div_le_div_iff_of_pos_right h1w).mp h.2
        exact ⟨hav, hle⟩
    · exact renormalizeOff_probOf_of_not_avoid p B hwB1 S hav
  have hcond := probEvent_avoid_eq p B hwB1 M
    (fun S => (∀ a, S a ∉ B) ∧
      ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S))
    (fun S hS => hS.1)
  have hmono : p.probEvent (L := M)
        (fun S => (∀ a, S a ∉ B) ∧
          ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S))
      ≤ probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
    simp only [probSampleSumGe]
    apply probEvent_mono
    intro S hS
    exact hS.2
  have hqY : (2 : ℝ) / 3 ≤ q.probEvent (L := M)
      (fun S => (1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) / (1 - wBig p M) ≤ sampleSum q S) := by
    simpa only [probSampleSumGe] using! hPq
  have hPr : (2 : ℝ) / 3 ≤ q.probEvent (L := M)
      (fun S => (∀ a, S a ∉ B) ∧
        ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) := by
    rw [hPP', hPY]
    exact hqY
  have hprod : (1 - wBig p M) ^ M * (2 / 3)
      ≤ (1 - wBig p M) ^ M * q.probEvent (L := M)
          (fun S => (∀ a, S a ∉ B) ∧
            ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) :=
    mul_le_mul_of_nonneg_left hPr (pow_nonneg h1w.le M)
  calc (1 - wBig p M) ^ M * (2 / 3)
      ≤ (1 - wBig p M) ^ M * q.probEvent (L := M)
          (fun S => (∀ a, S a ∉ B) ∧
            ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) := hprod
    _ = p.probEvent (L := M)
          (fun S => (∀ a, S a ∉ B) ∧
            ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ) ≤ sampleSum p S)) := by
        rw [hcond, hmass]
    _ ≤ probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := hmono

/-- The finite exponential lower bound in the few-big-elements case survives rounding. -/
theorem utest_few_big_rounded_exp [NeZero N] (p : Dist N) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hM : 0 < M)
    (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hnu : nonuniform ε p) (hfew : fewBig p M ε)
    (hNlarge : (2 : ℝ) ^ 37 ≤ ε ^ 14 * (N : ℝ)) :
    (1 : ℝ) / 2 * Real.exp (-(2 * alpha ε))
      ≤ probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
  have hmain := utest_few_big_rounded p ε hε hε2 hM hMl hnu hfew hNlarge
  have hw64 : wBig p M ≤ ε ^ 2 / 64 := rounded_big_mass_le p ε hε hM hMl hfew hNlarge
  have hw0 : 0 ≤ wBig p M := wBig_nonneg p M
  have hw12 : wBig p M ≤ 1 / 2 := by nlinarith [hw64, hε.le, hε2]
  have hg : Real.exp (-(2 * (M : ℝ) * wBig p M)) ≤ (1 - wBig p M) ^ M :=
    pow_one_sub_ge_exp_neg (wBig p M) hw0 hw12 M
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMw : (M : ℝ) * wBig p M ≤ alpha ε := by
    have h1 : (M : ℝ) * wBig p M ≤ (M : ℝ) * (alpha ε / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hfew hMpos.le
    have h2 : (M : ℝ) * (alpha ε / (M : ℝ)) = alpha ε := by
      field_simp
    linarith
  have hmono : Real.exp (-(2 * alpha ε)) ≤ Real.exp (-(2 * (M : ℝ) * wBig p M)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hMw]
  have hexp : Real.exp (-(2 * alpha ε)) ≤ (1 - wBig p M) ^ M := le_trans hmono hg
  have hhalf : (1 : ℝ) / 2 * Real.exp (-(2 * alpha ε))
      ≤ (1 - wBig p M) ^ M * (1 / 2) := by
    have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [this]
  have hpow := pow_nonneg (show 0 ≤ 1 - wBig p M by linarith) M
  linarith [hhalf, hmain]

/-- With any integer sample size in the rounded cubic window, all distributions that
are ε-far from uniform reach the paper's score threshold with constant-in-N probability. -/
theorem utest_good_record_rounded [NeZero N] (p : Dist N) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε ≤ 1/2) (hM : 0 < M)
    (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hMu : 3 * (ε ^ 4 * (M : ℝ) ^ 3) ≤ 128 * (N : ℝ))
    (hnu : nonuniform ε p) (hNlarge : (2 : ℝ) ^ 37 ≤ ε ^ 14 * (N : ℝ)) :
    (1 : ℝ) / 2 * Real.exp (-(2 * alpha ε)) ≤
      probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
  have hε1 : ε ≤ 1 := by linarith
  have hα : 0 ≤ alpha ε := by rw [alpha]; positivity
  have hb : (1 : ℝ)/2 * Real.exp (-(2 * alpha ε)) ≤ 1/2 := by
    have re := Real.exp_le_one_iff.mpr (show -(2*alpha ε) ≤ 0 by linarith)
    linarith
  by_cases hfew : fewBig p M ε
  · exact utest_few_big_rounded_exp p ε hε hε2 hM hMl hnu hfew hNlarge
  · have hmany : manyBig p M ε := lt_of_not_ge hfew
    have hh := utest_many_big_rounded p ε hε hε1 hM hMu hmany
    have hthr : (1 + ε^2/2)*(M:ℝ)/(N:ℝ) ≤ (3/2 : ℝ)*(M:ℝ)/(N:ℝ) := by
      have hs : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (Nat.cast_nonneg N)
    exact hb.trans (hh.trans (probEvent_mono p _ _ (fun _ h => hthr.trans h)))


/-- A uniform finite version of the few-big-element avoidance bound. -/
private theorem rounded_avoidance {w α : ℝ} (M : ℕ) (hM : 0 < M)
    (hw₀ : 0 ≤ w) (hw₂ : w ≤ 1 / 2) (hMw : (M : ℝ)*w ≤ α)
    (hsize : 8*α^2 ≤ (M : ℝ)) :
    (3 : ℝ)/4 * Real.exp (-α) ≤ (1-w)^M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hw₁ : 0 < 1-w := by linarith
  have hα : 0 ≤ α := (mul_nonneg hm.le hw₀).trans hMw
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hw₁)
  rw [Real.log_inv] at hlog
  have hid : (1-w)⁻¹ - 1 = w/(1-w) := by field_simp; ring
  rw [hid] at hlog
  have hratio : w/(1-w) ≤ w + 2*w^2 := by
    apply (div_le_iff₀ hw₁).mpr
    nlinarith only [mul_nonneg (sq_nonneg w) (show 0 ≤ 1-2*w by linarith)]
  have hsquare : (M : ℝ)*w^2 ≤ 1/8 := by
    have hs := pow_le_pow_left₀ (mul_nonneg hm.le hw₀) hMw 2
    have ht : 8*((M : ℝ)*w)^2 ≤ (M : ℝ) := by linarith
    have hMul : (M : ℝ)*(8*((M : ℝ)*w^2)) ≤ (M : ℝ)*1 := by nlinarith only [ht]
    have := (mul_le_mul_iff_right₀ hm).mp hMul
    linarith
  have htotal : -α-1/4 ≤ Real.log ((1-w)^M) := by
    rw [Real.log_pow]
    have hlow : -(w+2*w^2) ≤ Real.log (1-w) := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hlow hm.le
    nlinarith only [hscaled, hMw, hsquare]
  have he := (Real.le_log_iff_exp_le (pow_pos hw₁ M)).mp htotal
  rw [show -α-1/4 = -α+(-1/4) by ring, Real.exp_add] at he
  have hconst : (3 : ℝ)/4 ≤ Real.exp (-1/4) := by
    linarith [Real.add_one_le_exp (-1/4)]
  calc
    _ ≤ Real.exp (-α) * Real.exp (-1/4) := by
      rw [mul_comm (3/4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hconst (Real.exp_nonneg _)
    _ ≤ _ := he

/-- For sufficiently large rounded sample sizes, the bound has the exponent and
prefactor printed in Lemma 2. -/
theorem utest_good_record_printed [NeZero N] (p : Dist N) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε ≤ 1/2) (hM : 0 < M)
    (hMl : 32 * (N : ℝ) ≤ ε ^ 4 * (M : ℝ) ^ 3)
    (hMu : 3 * (ε ^ 4 * (M : ℝ) ^ 3) ≤ 128 * (N : ℝ))
    (hnu : nonuniform ε p) (hNlarge : (2 : ℝ) ^ 37 ≤ ε ^ 14 * (N : ℝ))
    (hMlarge : 8*(alpha ε)^2 ≤ (M : ℝ)) :
    (1 : ℝ) / 2 * Real.exp (-alpha ε) ≤
      probSampleSumGe p M ((1 + ε ^ 2 / 2) * (M : ℝ) / (N : ℝ)) := by
  have hε1 : ε ≤ 1 := by linarith
  have hα : 0 ≤ alpha ε := by rw [alpha]; positivity
  have hb : (1 : ℝ)/2 * Real.exp (-alpha ε) ≤ 1/2 := by
    have re := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα)
    linarith
  by_cases hfew : fewBig p M ε
  · have hw64 := rounded_big_mass_le p ε hε hM hMl hfew hNlarge
    have hw0 := wBig_nonneg p M
    have hw12 : wBig p M ≤ 1 / 2 := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε2)]
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have hMw : (M : ℝ)*wBig p M ≤ alpha ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hm).mp hfew
    have hAvoid := rounded_avoidance M hM hw0 hw12 hMw hMlarge
    have hFew := utest_few_big_rounded p ε hε hε2 hM hMl hnu hfew hNlarge
    linarith only [hAvoid,hFew]
  · have hmany : manyBig p M ε := lt_of_not_ge hfew
    have hh := utest_many_big_rounded p ε hε hε1 hM hMu hmany
    have hthr : (1 + ε^2/2)*(M:ℝ)/(N:ℝ) ≤ (3/2 : ℝ)*(M:ℝ)/(N:ℝ) := by
      have hs : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (Nat.cast_nonneg N)
    exact hb.trans (hh.trans (probEvent_mono p _ _ (fun _ h => hthr.trans h)))

end Qatlib.Papers.DistTesting09.AmpEstimation
