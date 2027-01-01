/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Path
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Supremum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Endpoints of the legal-string interpolation

Identify the initial ket and the final optimization objective on the
same register. The limit transfer isolates the remaining dynamical
obligation of approaching that objective with alternating circuits.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open Matrix Filter Topology

variable {V : Type} [Fintype V] (G : SimpleGraph V) {T M : ℝ}

/-- Every legal configuration is an eigenstate of the final driver. -/
theorem driver_eigen (x : Legal G) :
    driver G *ᵥ Pi.single x 1 = (cost G x : ℂ) • Pi.single x 1 := by
  funext y
  rw [driver,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split
  · next h => rw [h]
  · simp

/-- The walk starts in a zero-energy eigenvector of the first Hamiltonian. -/
theorem path_start (hT : 0 < T) : path G T 0 *ᵥ start G = 0 := by
  rw [(path_ends G hT).1,Matrix.neg_mulVec,start,driver_eigen,
    (cost_zero_iff G _).mpr rfl,Complex.ofReal_zero,zero_smul,neg_zero]

/-- The real-valued cost expectation of an arbitrary vector. -/
def energy (ψ : Legal G → ℂ) : ℝ := ∑ x, ‖ψ x‖ ^ 2 * cost G x

/-- Weighted costs agree with the operator quadratic form. -/
theorem energy_eq (ψ : Legal G → ℂ) :
    (energy G ψ : ℂ) = star ψ ⬝ᵥ (driver G *ᵥ ψ) := by
  rw [energy,Complex.ofReal_sum,dotProduct,driver]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Pi.star_apply,Matrix.mulVec_diagonal,
    Complex.star_def,← Complex.conj_mul']
  ring

/-- The normalized output cost varies continuously with the amplitudes. -/
theorem energy_continuous : Continuous (energy G) := by
  unfold energy
  fun_prop

/-- No vector can have strictly positive initial energy. -/
theorem initial_upper (hT : 0 < T) (ψ : Legal G → ℂ) :
    (star ψ ⬝ᵥ (path G T 0 *ᵥ ψ)).re ≤ 0 := by
  rw [(path_ends G hT).1,Matrix.neg_mulVec,dotProduct_neg,← energy_eq,
    Complex.neg_re,Complex.ofReal_re,neg_nonpos]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (cost_range G x).1

/-- A maximizing legal set gives an eigenket at the final time. -/
theorem path_end (hT : 0 < T) (x : Legal G) :
    path G T T *ᵥ Pi.single x 1 = (cost G x : ℂ) • Pi.single x 1 := by
  rw [(path_ends G hT).2,driver_eigen]

/-- An upper bound on all independent sets controls the final
quadratic form of every normalized vector. -/
theorem final_upper (hT : 0 < T) (h : ∀ x, cost G x ≤ M)
    (ψ : Legal G → ℂ) (hu : ∑ x, ‖ψ x‖^2 = 1) :
    (star ψ ⬝ᵥ (path G T T *ᵥ ψ)).re ≤ M := by
  rw [(path_ends G hT).2,← energy_eq,Complex.ofReal_re]
  have hw := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (sq_nonneg ‖ψ x‖)
  rw [← Finset.sum_mul,hu,one_mul] at hw
  exact hw

/-- The final cost of the circuit output is the measured mean in Eq. (42). -/
theorem energy_state {n : ℕ} (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    energy G (state G b γ) = mean G b γ := rfl

/-- Approximation by arbitrary real-time words implies the supremum
version of Eq. (45). Reduction of all cost times is built into the proof. -/
theorem limit_of_approximation (h : ∀ x, cost G x ≤ M)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ b : Fin (n+1) → ℝ, ∃ γ : Fin n → ℝ,
      M - ε ≤ energy G (state G b γ)) : Tendsto (best G) atTop (𝓝 M) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a haM
    obtain ⟨n,b,γ,he⟩ := ha ((M-a)/2) (by linarith)
    rw [energy_state] at he
    filter_upwards [eventually_ge_atTop n] with k hk
    exact lt_of_lt_of_le (by linarith only [haM,he]) ((mean_le_best G b γ).trans (best_monotone G hk))
  · intro a hMa
    exact Eventually.of_forall fun n => (best_le G n h).trans_lt hMa

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
