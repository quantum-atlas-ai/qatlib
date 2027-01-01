/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# The final phase of the DB-QITE group commutator

Page 3 of [Zander et al.](https://arxiv.org/abs/2504.01065v1) passes from
Eq. (10) to Eq. (11) by dropping a factor that acts on the input line.
Its eigenvalue is `exp(-i √s)`. The positive sign printed just before
Eq. (11) gives a different vector at `s = (π/2)²`. The omitted factor
preserves the rank-one matrix and all computational-basis probabilities,
including after any further unitary evolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ProjectorPhase

open Matrix NormedSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exponentiating the projector onto a normalized vector acts by the scalar
exponential on that vector. In particular the sign of the exponent is preserved. -/
theorem projector_exp_mulVec {ψ : QState ι} (hψ : Normalized ψ) (z : ℂ) :
    exp (z • outer ψ) *ᵥ ψ = Complex.exp z • ψ := by
  apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
  rw [smul_mulVec]
  change z • (Reflection.outerProduct ψ *ᵥ ψ) = _
  rw [Reflection.outerProduct_mulVec, Reflection.inner_self_eq_one hψ, one_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- Unit-modulus scaling preserves the outer product and all computational probabilities. -/
theorem phase_invariance {z : ℂ} (hz : ‖z‖ = 1) (v : QState ι) :
    outer (z • v) = outer v ∧ ∀ i, BornProb (z • v) i = BornProb v i := by
  have hu : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      hz, one_pow, Complex.ofReal_one]
  constructor
  · ext i j
    change (z * v i) * star (z * v j) = v i * star (v j)
    rw [star_mul]
    calc
      _ = (star z * z) * (v i * star (v j)) := by ring
      _ = _ := by rw [hu, one_mul]
  · intro i
    simp only [BornProb, Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]

/-- The four exponentials of Eq. (10) act on a unit vector by the three
exponentials of Eq. (11) times the negative phase. The resulting density
matrices and Born probabilities agree after any common downstream matrix. -/
theorem group_commutator_step (H : Matrix ι ι ℂ) {ψ : QState ι} (hψ : Normalized ψ)
    (s : ℝ) :
    let t := (Real.sqrt s : ℂ) * Complex.I
    let U := exp (t • H) * exp (t • outer ψ) * exp (-t • H)
    let G := U * exp (-t • outer ψ)
    let next := exp (t • H) *ᵥ (exp (t • outer ψ) *ᵥ (exp (-t • H) *ᵥ ψ))
    G *ᵥ ψ = Complex.exp (-t) • next ∧
      ∀ V : Matrix ι ι ℂ, outer (V *ᵥ (G *ᵥ ψ)) = outer (V *ᵥ next) ∧
        ∀ i, BornProb (V *ᵥ (G *ᵥ ψ)) i = BornProb (V *ᵥ next) i := by
  intro t U G next
  have he : G *ᵥ ψ = Complex.exp (-t) • next := by
    change (U * exp (-t • outer ψ)) *ᵥ ψ = _
    rw [← mulVec_mulVec, projector_exp_mulVec hψ, mulVec_smul]
    simp only [U, next, mulVec_mulVec]
  have hz : ‖Complex.exp (-t)‖ = 1 := by
    rw [show -t = ((-Real.sqrt s : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg, neg_mul]]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨he, fun V => ?_⟩
  rw [he, mulVec_smul]
  exact phase_invariance hz _

/-- At `s = (π/2)²` the final factor sends the first computational basis
state to `-i` times that state. The printed right-hand side gives `+i`. -/
theorem printed_phase_counterexample :
    let ψ : QState (Fin 2) := Ket 0
    let s := (Real.pi / 2) ^ 2
    let t := (Real.sqrt s : ℂ) * Complex.I
    Normalized ψ ∧ exp (-t • outer ψ) *ᵥ ψ = -Complex.I • ψ ∧
      Complex.exp t • ψ = Complex.I • ψ ∧
      exp (-t • outer ψ) *ᵥ ψ ≠ Complex.exp t • ψ := by
  intro ψ s t
  have hψ : Normalized ψ := normalized_ket _
  have ht : t = (Real.pi : ℂ) / 2 * Complex.I := by
    rw [show t = (Real.sqrt ((Real.pi / 2) ^ 2) : ℂ) * Complex.I from rfl,
      Real.sqrt_sq (by positivity), Complex.ofReal_div, Complex.ofReal_ofNat]
  have hn : Complex.exp (-t) = -Complex.I := by
    rw [ht, ← neg_mul, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
  have hp : Complex.exp t = Complex.I := by rw [ht, Complex.exp_pi_div_two_mul_I]
  rw [projector_exp_mulVec hψ, hn, hp]
  refine ⟨hψ, rfl, rfl, ?_⟩
  intro he
  have hi := congrArg (fun v : QState (Fin 2) => (v 0).im) he
  norm_num [ψ, Ket] at hi

end Qatlib.Papers.RiemannQITE25.MainResults.ProjectorPhase
