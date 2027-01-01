/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.QuquartPhases
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Ideal ququart ensemble readout

The NMR model in arXiv:1403.5861v3, pages 4–5, mixes the maximally mixed
state with a pure component of weight `ε`. Unitary conjugation carries the
pure component through the same three operations while preserving the
uniform background. Subtracting two populations cancels the background.

These are ideal ensemble predictions. They do not certify the reported
pulse fidelities, the tomography data or an error rate on a single shot.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped Matrix ComplexOrder

/-- Pseudopure mixture of the identity state with a specified ququart column. -/
noncomputable def ququartMixture (ε : ℝ) (v : QState (ZMod 4)) : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ((1 - ε) / 4) • (1 : Matrix (ZMod 4) (ZMod 4) ℂ) + ε • outerProduct v

/-- The pseudopure model is positive semidefinite and trace one. -/
theorem ququart_mixture_density {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {v : QState (ZMod 4)} (hv : Normalized v) :
    (ququartMixture ε v).PosSemidef ∧ (ququartMixture ε v).trace = 1 := by
  have hp := outerProduct_density hv
  constructor
  · exact (Matrix.PosSemidef.one.smul (div_nonneg (sub_nonneg.mpr h1)
      (by norm_num : (0 : ℝ) ≤ 4))).add (hp.1.smul h0)
  · rw [ququartMixture, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, ZMod.card, hp.2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- Conjugation preserves the uniform component exactly. -/
theorem ququart_mixture_conjugate (ε : ℝ) (v : QState (ZMod 4))
    (U : Matrix (ZMod 4) (ZMod 4) ℂ) (hU : U ∈ Matrix.unitaryGroup (ZMod 4) ℂ) :
    U * ququartMixture ε v * Uᴴ = ququartMixture ε (ApplyGate U v) := by
  have hunit : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hop : U * outerProduct v * Uᴴ = outerProduct (ApplyGate U v) := by
    change U * Matrix.vecMulVec v (star v) * Uᴴ =
      Matrix.vecMulVec (U *ᵥ v) (star (U *ᵥ v))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [ququartMixture, ququartMixture, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hunit, hop]

/-- The diagonal contains the common background plus the weighted pure-state probability. -/
theorem ququart_mixture_population (ε : ℝ) (v : QState (ZMod 4)) (i : ZMod 4) :
    ((ququartMixture ε v) i i).re = (1 - ε) / 4 + ε * BornProb v i := by
  rw [ququartMixture, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    outerProduct_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.real_smul,
    Complex.real_smul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  rfl

/-- The full density matrix after the Fourier transform, the forward permutation
and the inverse transform, acting on the initially prepared second level. -/
noncomputable def ququartOutput (ε : ℝ) (f : Equiv.Perm (ZMod 4)) :
    Matrix (ZMod 4) (ZMod 4) ℂ :=
  let U := zmodQFTGateᴴ * (permMatrix f * zmodQFTGate)
  U * ququartMixture ε (Ket 1) * Uᴴ

/-- The same normalized pure-state run determines the complete output mixture. -/
theorem ququart_output_run (ε : ℝ) (f : Equiv.Perm (ZMod 4)) :
    ququartOutput ε f =
      ququartMixture ε (Run (permMatrix f) (orientationCircuit 4) (Ket 1)) := by
  have hf := zmodQFTGate_unitary (by decide : 0 < 4)
  have hU := Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hf)
    (Submonoid.mul_mem _ (qudit_equiv_perm_unitary f) hf)
  unfold ququartOutput
  rw [ququart_mixture_conjugate _ _ _ hU, applyGate_mul, applyGate_mul]
  rfl

/-- The two pointer populations in the two promised directions. For `0 < ε < 1`
the larger population is strictly below one, although the pure-component
readout has probability one. -/
theorem ququart_pointer_populations (ε : ℝ) (f : Equiv.Perm (ZMod 4)) :
    let ρ := ququartOutput ε f
    (IsPositiveCyclic f → (ρ 1 1).re = (1 + 3 * ε) / 4 ∧
      (ρ (-1) (-1)).re = (1 - ε) / 4) ∧
    (IsNegativeCyclic f → (ρ 1 1).re = (1 - ε) / 4 ∧
      (ρ (-1) (-1)).re = (1 + 3 * ε) / 4) := by
  dsimp only
  rw [ququart_output_run, ququart_mixture_population, ququart_mixture_population]
  constructor
  · intro hp
    rw [(orientation_readout f 1 1).1 hp, (orientation_readout f 1 (-1)).1 hp,
      ite_eq_left rfl, ite_eq_right (by decide)]
    constructor <;> ring
  · intro hn
    rw [(orientation_readout f 1 1).2 hn, (orientation_readout f 1 (-1)).2 hn,
      ite_eq_right (by decide), ite_eq_left rfl]
    constructor <;> ring

/-- The two experiments reported for `U₂` and `U₆` give opposite ideal deviation
signals with the same magnitude. Each starts from a fresh copy. -/
theorem ququart_experimental_contrast (ε : ℝ) :
    let signal (f : Equiv.Perm (ZMod 4)) :=
      ((ququartOutput ε f) 1 1).re - ((ququartOutput ε f) (-1) (-1)).re
    signal (rotPerm 1) = ε ∧ signal (reflPerm 2) = -ε := by
  obtain ⟨hp,hp'⟩ := (ququart_pointer_populations ε (rotPerm 1)).1 ⟨1, rfl⟩
  obtain ⟨hn,hn'⟩ := (ququart_pointer_populations ε (reflPerm 2)).2 ⟨2, rfl⟩
  dsimp only
  rw [hp, hp', hn, hn']
  constructor <;> ring

/-- Below full polarization every basis outcome has positive weight. The
ensemble contrast therefore cannot be read as certain single-shot success. -/
theorem positive_background {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (f : Equiv.Perm (ZMod 4)) (i : ZMod 4) :
    0 < ((ququartOutput ε f) i i).re := by
  rw [ququart_output_run, ququart_mixture_population]
  exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h1) (by norm_num))
    (mul_nonneg h0 (sq_nonneg _))

end Qatlib.Papers.SingleQudit14.MainResults
