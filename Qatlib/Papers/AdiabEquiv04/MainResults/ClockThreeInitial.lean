/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompression
public import Qatlib.Papers.AdiabEquiv04.MainResults.EndpointPenalties

@[expose] public section

/-!
# The initial ground state of the three-local path

[AharonovEtAl2007Adiabatic], Theorem 3.15, printed pp. 17 and 20,
starts the actual penalized three-local path at the initial history
basis state. Every positive clock penalty retains this unique ground state.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Positive illegal-clock penalties leave the all-zero history basis state as the
unique normalized ground state of the three-local initial endpoint, up to phase. -/
theorem source_three_initial_ground {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J : ℝ) (hJ : 0 < J) :
    let γ := gamma (L := L) gates ⟨0, Nat.zero_lt_succ L⟩
    IsGroundVector (sourcePathThree n L hL gates J 0) γ ∧
      ∀ v, IsGroundVector (sourcePathThree n L hL gates J 0) v →
        ∃ z : ℂ, Complex.normSq z = 1 ∧ v = z • γ := by
  intro γ
  have hPath : sourcePathThree n L hL gates J 0 = Hinit3 n L hL J := by
    unfold sourcePathThree Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  rw [hPath]
  have hForm (v : Vector (TotalBasis n L)) :
      rayleigh (Hinit3 n L hL J).mat v =
        rayleigh (Hclockinit n L hL) v + rayleigh (Hinput n L hL) v +
          J * rayleigh (Hclock n L hL) v := by
    change rayleigh (Hclockinit n L hL + (Hinput n L hL + (J : ℂ) • Hclock n L hL)) v = _
    rw [rayleigh_add, rayleigh_add, rayleigh_real_smul]
    ring
  have hA (v : Vector (TotalBasis n L)) : 0 ≤ rayleigh (Hclockinit n L hL) v :=
    basisProj_isPositive _ v
  have hB (v : Vector (TotalBasis n L)) : 0 ≤ rayleigh (Hinput n L hL) v :=
    input_penalty_nonnegative n L hL v
  have hC (v : Vector (TotalBasis n L)) : 0 ≤ rayleigh (Hclock n L hL) v :=
    clock_penalty_nonnegative n L hL v
  have hPos (v : Vector (TotalBasis n L)) : 0 ≤ rayleigh (Hinit3 n L hL J).mat v := by
    rw [hForm]
    exact add_nonneg (add_nonneg (hA v) (hB v)) (mul_nonneg hJ.le (hC v))
  have hZero : rayleigh (Hinit3 n L hL J).mat γ = 0 := by
    have hclockinit : rayleigh (Hclockinit n L hL) γ = 0 := by
      rw [rayleigh, Hclockinit_mulVec_gamma0 n L hL gates, dotProduct_zero, Complex.zero_re]
    have hi : rayleigh (Hinput n L hL) γ = 0 := by rw [rayleigh, Hinput_mulVec_gamma0,
      dotProduct_zero, Complex.zero_re]
    have hc : rayleigh (Hclock n L hL) γ = 0 := by rw [rayleigh, Hclock_mulVec_gamma0,
      dotProduct_zero, Complex.zero_re]
    simp [hForm, hclockinit, hi, hc]
  have hNorm : IsNormalized γ := (gamma0_isGroundVector n L hL gates).1
  have hγGround : IsGroundVector (Hinit3 n L hL J) γ := ⟨hNorm, fun v _ => by
    rw [hZero]
    exact hPos v⟩
  refine ⟨hγGround, fun v hv => ?_⟩
  have hv₀ : rayleigh (Hinit3 n L hL J).mat v = 0 :=
    le_antisymm ((hv.2 γ hNorm).trans_eq hZero) (hPos v)
  rw [hForm] at hv₀
  have hClockWeighted : 0 ≤ J * rayleigh (Hclock n L hL) v := mul_nonneg hJ.le (hC v)
  have hc : J * rayleigh (Hclock n L hL) v = 0 := by linarith [hA v, hB v]
  have hc' := (mul_eq_zero.mp hc).resolve_left hJ.ne'
  have hvStd : rayleigh (Hinit n L hL).mat v = 0 := by
    change rayleigh (Hclockinit n L hL + Hinput n L hL + Hclock n L hL) v = 0
    rw [rayleigh_add, rayleigh_add, hc', add_zero]
    linarith only [hv₀, hc]
  let z := v ((fun _ => 0), fun _ => 0)
  have hz : v = z • γ := by
    have hγ : γ = zeroTotal n L := gamma_zero n L gates
    rw [hγ]
    funext x
    by_cases hx : x = ((fun _ => 0), fun _ => 0)
    · subst x
      simp [z, zeroTotal]
    · have hvx : v x = 0 := by
        by_contra hnx
        exact hx (initial_zero_energy_support hL v hvStd x hnx)
      simp [zeroTotal, hx, hvx]
  exact ⟨z, normSq_phase_of_normalized γ v z hNorm hv.1 hz, hz⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
