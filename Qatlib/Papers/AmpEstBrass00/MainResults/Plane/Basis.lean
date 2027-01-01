/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Plane.Decomposition
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two eigenvectors span the entire amplification plane
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Plane

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {θ α φ ϕ : ℝ} {m : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


private theorem span_iff (g b x : E) (k l r : ℂ) (hk : k ≠ 0)
    (hl : l ≠ 0) (hr : r ≠ 0) :
    let p := r • (k • g + l • b)
    let n := r • (k • g - l • b)
    (∃ u v : ℂ, x = u • g + v • b) ↔ ∃ u v : ℂ, x = u • p + v • n := by
  intro p n
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨(u/k + v/l)/(2*r), (u/k - v/l)/(2*r),?_⟩
    dsimp only [p,n]
    match_scalars <;> field_simp <;> ring
  · rintro ⟨u,v,rfl⟩
    refine ⟨(u+v)*r*k,(u-v)*r*l,?_⟩
    dsimp only [p,n]
    module

variable [CompleteSpace E] {S : Set ℤ}

/-- Orthonormal eigenbasis, with its span identified even when the ambient
Hilbert space is infinite dimensional. -/
theorem eigenbasis (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (θ : ℝ) (ht : 0 < θ) (hp : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0,hz⟩))‖ ^ 2) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    let ψ := A e
    let a := ‖P ψ‖ ^ 2
    let u := (↑(1 / sqrt a) : ℂ) • P ψ
    let w := (↑(1 / sqrt (1-a)) : ℂ) • (ψ - P ψ)
    let vp := quantum_amplitude_amplification_theorem2_eigenvector u w 1
    let vm := quantum_amplitude_amplification_theorem2_eigenvector u w (-1)
    Orthonormal ℂ ![vp,vm] ∧
      step A e P vp = Complex.exp ((↑(2*θ) : ℂ) * Complex.I) • vp ∧
      step A e P vm = Complex.exp (-((↑(2*θ) : ℂ) * Complex.I)) • vm ∧
      (∀ x : E, inside P ψ x ↔ ∃ s t : ℂ, x = s • vp + t • vm) ∧
      ψ = (-Complex.I / (↑(sqrt 2) : ℂ)) •
        (Complex.exp ((↑θ : ℂ) * Complex.I) • vp -
          Complex.exp (-((↑θ : ℂ) * Complex.I)) • vm) := by
  intro e P ψ a u w vp vm
  obtain ⟨hn,hplus,hminus⟩ :=
    quantum_amplitude_amplification_theorem2_diagonalization hz basis A χ θ ht hp ha
  refine ⟨hn,hplus,hminus,?_,?_⟩
  · intro x
    obtain ⟨hs,hc⟩ := quantum_amplitude_amplification_theorem2_square_roots ht hp ha
    have hs' : sqrt a ≠ 0 := hs.trans_ne
      (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])).ne'
    have hc' : sqrt (1-a) ≠ 0 := hc.trans_ne
      (Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos],hp⟩).ne'
    have hk : (↑(1 / sqrt a) : ℂ) ≠ 0 := by exact_mod_cast one_div_ne_zero hs'
    have hl : Complex.I * (↑(1 / sqrt (1-a)) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast one_div_ne_zero hc')
    have hr : (↑(1 / sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1 / sqrt 2 ≠ 0)
    simpa only [inside,vp,vm,quantum_amplitude_amplification_theorem2_eigenvector,
      u,w,one_mul,neg_mul,neg_smul,smul_smul,sub_eq_add_neg] using
      span_iff (P ψ) (ψ-P ψ) x _ _ _ hk hl hr
  · simpa only [Function.iterate_zero_apply,Nat.cast_zero,mul_zero,zero_add,one_mul] using
      quantum_amplitude_amplification_theorem2_exponential_state hz basis A χ θ ht hp ha 0

end Qatlib.Papers.AmpEstBrass00.MainResults.Plane
