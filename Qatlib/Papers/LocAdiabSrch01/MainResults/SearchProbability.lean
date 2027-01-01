/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchLeakage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform search probability from the Hamiltonian evolution

The local schedule in Eq. (17) of [RolandCerf2002] has a rigorous
finite-dimensional failure bound of `4r/(1+4r)`, with
`r = ε² (N-1)/N`. The linear interpolation obeys the same formula
with `ε = N/T`. These bounds come from the trajectories directly.
Neither assumes a probability conclusion from a pointwise rate test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Set

/-- A finite-size upper bound for excitation during the search. -/
def loss (R ε : ℝ) : ℝ :=
  (4 * ε^2 * ((R-1)/R)) / (1 + 4 * ε^2 * ((R-1)/R))

variable {R ε T t : ℝ}

private theorem loss_eq {k a : ℝ} (hR : 1 < R) (ha : 0 < a)
    (he : k^2 = a^2 * ε^2 * ((R-1)/R)) :
    4*k^2 / (a^2 + 4*k^2) = loss R ε := by
  have hp : 0 < (R-1)/R := div_pos (by linarith) (by linarith)
  rw [loss, he]
  field_simp

private theorem turn_sq (hR : 1 < R) : turnFactor R ^ 2 = (R-1) / R^2 := by
  rw [turnFactor, div_pow, Real.sq_sqrt (by linarith : 0 ≤ R-1)]

private theorem clock_middle (hε : 0 < ε) (hR : 1 < R)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε R)) :
    (t ≤ localAdiabaticTime ε R / 2 → clock ε R t ≤ 1/2) ∧
    (localAdiabaticTime ε R / 2 ≤ t → 1/2 ≤ clock ε R t) := by
  let T := localAdiabaticTime ε R
  have hp : 0 < T := local_elapsed_time_pos hε hR
  have hm : T/2 ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
  have he : elapsedLocalSchedule ε R (T/2) = 1/2 := by
    have h := elapsed_schedule_reflection hε hR (T/2)
    rw [show localAdiabaticTime ε R - T/2 = T/2 from by change T - T/2 = T/2; ring] at h
    linarith only [h]
  have hmono : MonotoneOn (elapsedLocalSchedule ε R) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ hu => (elapsed_schedule_derivative hε hR hu).continuousAt.continuousWithinAt
    · exact fun _ hu =>
        (elapsed_schedule_derivative hε hR (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(elapsed_schedule_derivative hε hR (interior_subset hu)).deriv, localRate]
      exact mul_nonneg hε.le (gapSq_pos hR).le
  rw [clock_on ht, ← he]
  exact ⟨fun h => hmono ht hm h, fun h => hmono hm ht h⟩

private theorem gap_direction (hR : 1 < R) {d s : ℝ} (hd : 0 ≤ d)
    (h₁ : t ≤ T/2 → s ≤ 1/2) (h₂ : T/2 ≤ t → 1/2 ≤ s) :
    let e := 2 * ((R-1)/R) * (2*s-1) * d / gap R s
    (t ≤ T/2 → e ≤ 0) ∧ (T/2 ≤ t → 0 ≤ e) := by
  have hp : 0 < (R-1)/R := div_pos (by linarith) (by linarith)
  have hg : 0 < gap R s := Real.sqrt_pos.mpr (gapSq_pos hR)
  intro e
  constructor
  · intro h
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h₁ h])) hd) hg.le
  · intro h
    have hs : 0 ≤ 2*s-1 := by linarith [h₂ h]
    unfold e
    positivity

/-- Excitation bound at every time under the source local clock. -/
theorem local_leakage (hN : 1 < N) (hε : 0 < ε)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε N)) :
    leakage N (clock ε N t) (reducedRun N (clock ε N) t) ≤ loss N ε := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hc := clock_continuous hε hn
  have h₀ : clock ε N 0 = 0 := by
    rw [clock_on (left_mem_Icc.mpr (local_elapsed_time_pos hε hn).le),
      (elapsed_schedule_endpoints hε hn).1]
  let a := 1/Real.sqrt (N:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have he : (turnFactor N * ε)^2 = a^2 * ε^2 * (((N:ℝ)-1)/N) := by
    rw [mul_pow, turn_sq hn, show a^2 = 1/(N:ℝ) by
      rw [show a = 1 / Real.sqrt N from rfl, div_pow, one_pow, Real.sq_sqrt hp.le]]
    ring
  rw [← loss_eq hn ha he]
  refine leakage_bound hN hc h₀ ha (w := fun u => gap N (clock ε N u))
    ?_ (fun _ _ => gap_ge_half hn) ?_ ht
  · unfold gap gapSq
    fun_prop
  · intro u hu
    have hs := clock_rate hε hn hu
    have hd : 0 ≤ localRate ε N (clock ε N u) := mul_nonneg hε.le (gapSq_pos hn).le
    obtain ⟨hl, hr⟩ := clock_middle hε hn (Ioo_subset_Icc_self hu)
    obtain ⟨h₁, h₂⟩ := gap_direction hn hd hl hr
    refine ⟨_, _, hs, gap_rate hn hs, ?_, h₁, h₂⟩
    have hg : 0 < gap N (clock ε N u) := Real.sqrt_pos.mpr (gapSq_pos hn)
    have hsq : gap N (clock ε N u)^2 = gapSq N (clock ε N u) :=
      Real.sq_sqrt (gapSq_pos hn).le
    rw [localRate, ← hsq]
    field_simp

/-- Marked-item success of the full ordered evolution, for every mark
and every positive local speed parameter, at the exact duration in Eq. (18). -/
theorem local_readout (hN : 1 < N) (m : Fin N) (hε : 0 < ε) :
    1 - loss N ε ≤ BornProb (run m (clock ε N) (localAdiabaticTime ε N)) m := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have ht := (local_elapsed_time_pos hε hn).le
  have h := local_leakage hN hε (right_mem_Icc.mpr ht)
  have he : clock ε N (localAdiabaticTime ε N) = 1 := by
    rw [clock_on (right_mem_Icc.mpr ht), (elapsed_schedule_endpoints hε hn).2]
  have hc := clock_continuous hε hn
  rw [he, leakage_end _ (reduced_normalized hN hc ht)] at h
  rw [BornProb, marked_amplitude hN m hc ht]
  linarith only [h]

/-- Excitation during the linear interpolation of Eq. (10). Cubing
the gap gives the appropriate weight for the constant-speed clock. -/
theorem linear_leakage (hN : 1 < N) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    leakage N (t/T) (reducedRun N (fun r => r/T) t) ≤ loss N (N/T) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  let a := (1/Real.sqrt (N:ℝ))^3
  have ha : 0 < a := by unfold a; positivity
  have he : (turnFactor N * (1/T))^2 = a^2 * ((N:ℝ)/T)^2 * (((N:ℝ)-1)/N) := by
    have hsq : a^2 = (1/(N:ℝ))^3 := by
      unfold a
      rw [← pow_mul, mul_comm 3 2, pow_mul, div_pow, one_pow, Real.sq_sqrt hp.le]
    rw [mul_pow, turn_sq hn, hsq]
    field_simp
  rw [← loss_eq hn ha he]
  refine leakage_bound hN (σ := fun u => u/T) (by fun_prop) (zero_div _) ha
    (w := fun u => gap N (u/T)^3) ?_ ?_ ?_ ht
  · unfold gap gapSq
    fun_prop
  · exact fun _ _ => pow_le_pow_left₀ (by positivity) (gap_ge_half hn) 3
  · intro u hu
    have hs : HasDerivAt (fun r => r/T) (1/T) u := (hasDerivAt_id' u).div_const T
    have hg : 0 < gap N (u/T) := Real.sqrt_pos.mpr (gapSq_pos hn)
    have hl : u ≤ T/2 → u/T ≤ 1/2 := fun h =>
      (div_le_iff₀ hT).mpr (by linarith)
    have hr : T/2 ≤ u → 1/2 ≤ u/T := fun h =>
      (le_div_iff₀ hT).mpr (by linarith)
    obtain ⟨h₁, h₂⟩ := gap_direction hn (by positivity : 0 ≤ 1/T) hl hr
    refine ⟨_, _, hs, (gap_rate hn hs).fun_pow 3, ?_, ?_, ?_⟩
    · field_simp
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h₁ h)
    · intro h
      exact mul_nonneg (by positivity) (h₂ h)

/-- The same finite-size error estimate at the final linear runtime, with
`N/T` playing the role of the local schedule parameter. -/
theorem linear_readout (hN : 1 < N) (m : Fin N) (hT : 0 < T) :
    1 - loss N (N/T) ≤ BornProb (run m (fun t => t/T) T) m := by
  have hc : Continuous (fun u => u/T) := by fun_prop
  have h := linear_leakage hN hT (right_mem_Icc.mpr hT.le)
  rw [div_self hT.ne', leakage_end _ (reduced_normalized hN hc hT.le)] at h
  rw [BornProb, marked_amplitude hN m hc hT.le]
  linarith only [h]

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
