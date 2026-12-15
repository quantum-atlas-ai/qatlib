/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Abel

/-!
# SU(1,1) mode operations and loss branches

This gives the Heisenberg coefficient action of the parametric amplifier
in Eq. (1) of arXiv:2308.03002v1, and a finite number-basis realization of
the single- and two-arm loss operations in Eqs. (19)–(21). The cutoff can
include any fixed input occupations, since each loss branch only lowers
the photon number.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.Su11CatStats23.Interferometer

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- One nonlinear beam splitter acts on the doublet of a mode and the other mode's adjoint. -/
noncomputable def amplify (u v : ℂ) (p : M × M) : M × M :=
  (u • p.1 + v • p.2, (star v) • p.1 + (star u) • p.2)

/-- The physical mixing coefficient of Eq. (1), with gain and pump phase. -/
noncomputable def mixingCoeff (gain θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * θ) * (Real.sinh gain : ℂ)

/-- The number-generated arm shifts act with opposite signs on the mode and adjoint entries. -/
noncomputable def phaseDoublet (φa φb : ℝ) (p : M × M) : M × M :=
  (Complex.exp (Complex.I * φa) • p.1, Complex.exp (-Complex.I * φb) • p.2)

/-- Two nonlinear beam splitters enclose independent phase shifters on the arms. -/
noncomputable def modeCircuit (u v u' v' : ℂ) (φa φb : ℝ) (p : M × M) : M × M :=
  amplify u' v' (phaseDoublet φa φb (amplify u v p))

/-- The Fig. 1 interferometer uses the physical gain and pump phase for each amplifier. -/
noncomputable def physicalCircuit (g₁ θ₁ g₂ θ₂ φa φb : ℝ) (p : M × M) : M × M :=
  modeCircuit (Real.cosh g₁) (mixingCoeff g₁ θ₁) (Real.cosh g₂) (mixingCoeff g₂ θ₂) φa φb p

/-- In the balanced arrangement the amplifiers cancel when both arm phases are zero. -/
theorem balanced_zero_phase (u v : ℂ) (hu : star u = u)
    (hnorm : u * u - v * star v = 1) (p : M × M) :
    modeCircuit u v u (-v) 0 0 p = p := by
  have hsecond : u * u - star v * v = 1 := by rw [mul_comm (star v) v, hnorm]
  simp only [modeCircuit, phaseDoublet, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    amplify, star_neg, hu, smul_add, ← mul_smul, one_mul, neg_mul, neg_smul]
  apply Prod.ext
  · change (u * u) • p.1 + (u * v) • p.2 +
        (-((v * star v) • p.1) + -((v * u) • p.2)) = _
    calc
      _ = (u * u - v * star v) • p.1 := by
        rw [sub_smul, mul_comm v u]
        abel
      _ = p.1 := by rw [hnorm, one_smul]
  · change -((star v * u) • p.1) + -((star v * v) • p.2) +
        ((u * star v) • p.1 + (u * u) • p.2) = _
    calc
      _ = (u * u - star v * v) • p.2 := by
        rw [sub_smul, mul_comm (star v) u]
        abel
      _ = p.2 := by rw [hsecond, one_smul]

/-- The transition probability for losing a fixed number of photons from one arm. -/
noncomputable def lossWeight (η : ℝ) (ell k m : ℕ) : ℝ :=
  (k.choose ell : ℝ) * (1 - η) ^ ell * η ^ m

/-- Equation (19) on a finite number basis, where output plus loss equals input. -/
noncomputable def lossGate (N : ℕ) (η : ℝ) (ell : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun m k => if k.val = m.val + ell then Real.sqrt (lossWeight η ell k.val m.val) else 0

/-- The finite single-arm Kraus branch has exactly the binomial photon-loss probability. -/
theorem one_arm_probability {N : ℕ} (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (ell : ℕ) (m k : Fin N) :
    BornProb (ApplyGate (lossGate N η ell) (Ket k)) m =
      if k.val = m.val + ell then lossWeight η ell k.val m.val else 0 := by
  rw [BornProb, applyGate_eq_mulVec_ket, lossGate]
  split
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hη₁) _))
        (pow_nonneg hη₀ _))
  · simp

/-- The phase applied to each surviving occupation in Eq. (21), in arm coordinates. -/
noncomputable def outputPhase {N K : ℕ} (φa φb γa γb : ℝ) (la lb : ℕ)
    (m : Fin N × Fin K) : ℂ :=
  Complex.exp (Complex.I *
    (φa * ((m.1.val : ℝ) - γa * la) + φb * ((m.2.val : ℝ) - γb * lb) : ℝ))

/-- The Eq. (21) operation combines two loss registers and multiplies by the output phase. -/
noncomputable def lossBranch (N K : ℕ) (ηa ηb φa φb γa γb : ℝ) (la lb : ℕ) :
    Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ :=
  fun m k => outputPhase φa φb γa γb la lb m *
    TensorGate (lossGate N ηa la) (lossGate K ηb lb) m k

/-- The two-arm operation on a number-basis input is the phased product of the one-arm
amplitudes, with both loss counts retained. -/
theorem two_arm_amplitude {N K : ℕ} (ηa ηb φa φb γa γb : ℝ) (la lb : ℕ)
    (ma ka : Fin N) (mb kb : Fin K) :
    ApplyGate (lossBranch N K ηa ηb φa φb γa γb la lb) (Ket (ka, kb)) (ma, mb) =
      outputPhase φa φb γa γb la lb (ma, mb) *
        (ApplyGate (lossGate N ηa la) (Ket ka) ma *
         ApplyGate (lossGate K ηb lb) (Ket kb) mb) := by
  rw [applyGate_eq_mulVec_ket, applyGate_eq_mulVec_ket, applyGate_eq_mulVec_ket]
  rfl

end Qatlib.Papers.Su11CatStats23.Interferometer
