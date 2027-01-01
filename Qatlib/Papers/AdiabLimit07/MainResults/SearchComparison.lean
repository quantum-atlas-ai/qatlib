/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Qatlib.Papers.AdiabLimit07.MainResults.SearchDriver
public import Qatlib.Papers.AdiabLimit07.MainResults.SpectralGrowth

@[expose] public section

/-!
# Pointwise runtime comparison with the uniform search driver

Equations (4)–(5) of [IoannouMosca2008] define the benchmark `Hᵤ + H𝓌`.
The explicit trajectory below reaches the marked state up to a global phase
in time `π√N/2`. For the *same* marked string, a time-dependent driver diagonal
in the Hadamard basis needs a constant fraction of this time at fixed positive
success and sufficiently large register size. This compares orders of growth,
without claiming that the benchmark minimizes the leading constant.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix Filter
open scoped Asymptotics
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- The search driver of Eq. (4), with zero energy on the uniform vector
and energy one on its orthogonal complement. -/
def uniformSearchDriver (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  hadamardDiagonal (fun z => if z = ZeroStr n then 0 else 1)

/-- The transfer time for `Hᵤ + H𝓌` with unit oracle energy. -/
def uniformSearchTime (n : ℕ) : ℝ := Real.pi / 2 * Real.sqrt ((2 : ℝ) ^ n)

/-- In computational coordinates the uniform search driver subtracts the
orthogonal projection onto the uniform state. -/
theorem uniformSearchDriver_mulVec (v : QState (Reg n)) :
    uniformSearchDriver n *ᵥ v = v - QInner (initialUniform n) v • initialUniform n := by
  have hv : ((HadamardN n)ᴴ *ᵥ v) (ZeroStr n) = QInner (initialUniform n) v := by
    have h := inner_mulVec_left_rect (HadamardN n) (Ket (ZeroStr n)) v
    rw [show HadamardN n *ᵥ Ket (ZeroStr n) = initialUniform n from
      applyGate_hadamardN_ket_zero n] at h
    rw [QInner, h, inner_apply, Finset.sum_eq_single (ZeroStr n)]
    · simp
    · intro x _ hx
      simp [Ket, hx]
    · simp
  have hp : (diagonal fun z : Reg n => ((if z = ZeroStr n then 0 else 1 : ℝ) : ℂ)) =
      finalProjector 1 (ZeroStr n) := by
    ext x y
    rw [diagonal_apply, finalProjector_apply]
    by_cases hxy : x = y
    · subst y
      by_cases hx : x = ZeroStr n <;> simp [hx]
    · have h : ¬(x = ZeroStr n ∧ y = ZeroStr n) := fun p => hxy (p.1.trans p.2.symm)
      simp [hxy, h]
  have hU := Matrix.mem_unitaryGroup_iff.mp (hadamardN_unitary n)
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [uniformSearchDriver, hadamardDiagonal, hp, ← mulVec_mulVec, ← mulVec_mulVec,
    finalProjector_mulVec, Complex.ofReal_one, one_smul, hv, mulVec_sub, mulVec_smul,
    mulVec_mulVec, hU, one_mulVec]
  rw [show HadamardN n *ᵥ Ket (ZeroStr n) = initialUniform n from
    applyGate_hadamardN_ket_zero n]

private def searchState (w : Reg n) (t : ℝ) : QState (Reg n) :=
  let x := (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  Complex.exp (-Complex.I * t) •
    ((Real.cos (x * t) : ℂ) • initialUniform n + (Complex.I * Real.sin (x * t)) • Ket w)

private theorem search_equation (w : Reg n) (T : ℝ) :
    SchrodingerIVP (fun _ => uniformSearchDriver n + finalProjector 1 w)
      (searchState w) T := by
  let H := uniformSearchDriver n + finalProjector 1 w
  let u := initialUniform n
  let x := (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  have hx : u w = (x : ℂ) := by simp [u, initialUniform, Uniform, x]
  have hu : H *ᵥ u = u - (x : ℂ) • Ket w := by
    have hnorm : QInner u u = 1 :=
      (normalized_iff_inner_self _).mp (normalized_uniform (by positivity))
    unfold H
    rw [add_mulVec, uniformSearchDriver_mulVec, finalProjector_mulVec, hnorm,
      hx, Complex.ofReal_one, one_smul, one_smul, sub_self, zero_add]
  have hw : H *ᵥ Ket w = Ket w - (x : ℂ) • u := by
    unfold H
    rw [add_mulVec, uniformSearchDriver_mulVec, uniform_ket_overlap, finalProjector_mulVec, ket_self,
      Complex.ofReal_one, one_smul, one_smul, sub_self, add_zero]
    simp only [x, u, Complex.ofReal_inv]
  intro t _ i
  have angle : HasDerivAt (fun s : ℝ => x * s) x t := by
    simpa using (hasDerivAt_id t).const_mul x
  have phase : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)
  have hd := phase.cexp.mul ((angle.cos.ofReal_comp.mul_const (u i)).add
    ((angle.sin.ofReal_comp.const_mul Complex.I).mul_const (Ket w i)))
  change HasDerivAt (fun s => searchState w s i) (-Complex.I * (H *ᵥ searchState w t) i) t
  convert hd using 1
  · rfl
  unfold searchState
  rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, hu, hw]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_neg, x, u]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The exact benchmark is itself a Schrödinger trajectory from the uniform
state. It hits this particular marked string with probability one. -/
theorem uniform_driver_perfect_search (w : Reg n) :
    ∃ ψ : ℝ → QState (Reg n), InitialUniform ψ ∧
      SchrodingerIVP (fun _ => uniformSearchDriver n + finalProjector 1 w)
        ψ (uniformSearchTime n) ∧ BornProb (ψ (uniformSearchTime n)) w = 1 := by
  refine ⟨searchState w, ?_, search_equation w _, ?_⟩
  · simp [InitialUniform, searchState]
  · have angle : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * uniformSearchTime n = Real.pi / 2 := by
      unfold uniformSearchTime
      field_simp
    have phase : ‖Complex.exp (-Complex.I * uniformSearchTime n)‖ = 1 := by
      rw [show -Complex.I * uniformSearchTime n = ((-uniformSearchTime n : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [searchState, angle, Real.cos_pi_div_two, Real.sin_pi_div_two, BornProb, -neg_mul, phase]

private theorem large_register {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ c * Real.sqrt ((2 : ℝ) ^ n) := by
  have hs : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hs).eventually
    (eventually_ge_atTop (2 / c))] with n hn
  have he : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ n by positivity), ← pow_mul, mul_comm n,
      pow_mul, Real.sq_sqrt (by norm_num)]
  rw [he, mul_comm]
  exact (div_le_iff₀ hc).mp hn

private theorem success_time {c E T : ℝ} {n : ℕ}
    (hsize : 2 ≤ c * Real.sqrt ((2 : ℝ) ^ n))
    (h : c ≤ (2 * E * T + 1) / Real.sqrt ((2 : ℝ) ^ n)) :
    c * Real.sqrt ((2 : ℝ) ^ n) ≤ 4 * E * T := by
  rw [le_div_iff₀ (by positivity)] at h
  linarith only [h, hsize]

/-- For all sufficiently large sizes and *every* marked string, a driver
diagonal in the Hadamard basis with the unit oracle `H𝓌` needs at least
`c / (2π)` times the runtime of the exact uniform-driver search to attain
success `c`. The size threshold depends only on `c`. The two trajectories
use the same oracle and the same uniform initial state. -/
theorem uniform_driver_comparison {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Reg n,
      (∃ ψ : ℝ → QState (Reg n), InitialUniform ψ ∧
        SchrodingerIVP (fun _ => uniformSearchDriver n + finalProjector 1 w)
          ψ (uniformSearchTime n) ∧ BornProb (ψ (uniformSearchTime n)) w = 1) ∧
      ∀ (D : ℝ → Reg n → ℝ) (ψ : ℝ → QState (Reg n)) (T : ℝ), 0 ≤ T →
        InitialUniform ψ →
        SchrodingerIVP (fun t => hadamardDiagonal (D t) + finalProjector 1 w) ψ T →
        c ≤ BornProb (ψ T) w → c / (2 * Real.pi) * uniformSearchTime n ≤ T := by
  filter_upwards [large_register hc] with n hn
  intro w
  refine ⟨uniform_driver_perfect_search w, ?_⟩
  intro D ψ T hT h₀ h hsucc
  have b := search_success_of_uniform_eigenvector (fun t => hadamardDiagonal (D t))
    (fun _ => 1) w ψ (E := 1) hT (fun t _ => hadamardDiagonal_isHermitian (D t))
    (fun t _ => ⟨D t (ZeroStr n), hadamardDiagonal_uniform (D t)⟩)
    (fun _ _ => by norm_num) h₀ h
  have low := success_time hn (hsucc.trans b)
  have eq : c / (2 * Real.pi) * uniformSearchTime n =
      c * Real.sqrt ((2 : ℝ) ^ n) / 4 := by
    unfold uniformSearchTime
    field_simp
    norm_num
  rw [eq]
  linarith only [low]

/-- The exponential-time consequence of Eq. (30) for subexponential oracle
energy. For each fixed `1 < r < √2` the threshold applies to all marked
strings, schedules, and initial energies of that size. -/
theorem interpolated_search_exponential_time {E : ℕ → ℝ} {c r : ℝ}
    (hE : Subexponential E) (hc : 0 < c) (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ E n →
      ∀ (F : Reg n → ℝ) (w : Reg n) (s : ℝ → ℝ) (ψ : ℝ → QState (Reg n)) (T : ℝ),
        0 ≤ T → Set.MapsTo s (Set.Icc 0 T) (Set.Icc 0 1) → InitialUniform ψ →
        SchrodingerIVP (fun t => genHamiltonian (s t) (hadamardDiagonal F)
          (finalProjector (E n) w)) ψ T →
        c ≤ BornProb (ψ T) w → r ^ n ≤ T := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hratio : 1 < Real.sqrt 2 / r := (one_lt_div hr₀).mpr hr₂
  filter_upwards [large_register hc, (hE _ hratio).def (show 0 < c / 4 by positivity)]
    with n hsize henergy
  intro he F w s ψ T hT hs h₀ h hsucc
  have low := success_time hsize
    (hsucc.trans (interpolated_search_success F (E n) w s ψ hT he hs h₀ h))
  rw [Real.norm_of_nonneg he, Real.norm_of_nonneg (by positivity)] at henergy
  have heq : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2 / r) ^ n * r ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hr₀.ne',
      ← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ n by positivity), ← pow_mul, mul_comm n,
      pow_mul, Real.sq_sqrt (by norm_num)]
  rw [heq] at low
  apply le_of_mul_le_mul_left _ (show 0 < c * (Real.sqrt 2 / r) ^ n by positivity)
  linarith only [low, mul_le_mul_of_nonneg_right henergy hT]

end Qatlib.Papers.AdiabLimit07.MainResults
