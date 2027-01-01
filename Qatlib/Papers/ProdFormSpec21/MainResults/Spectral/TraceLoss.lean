/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Expectation
public import Qatlib.Papers.ProdFormSpec21.PhaseCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mixed-state projector-distance bound for the actual iterated step
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- Unitary conjugation preserves orthogonal projectors. -/
theorem Projector.pullback (hp : Projector P) (hu : Uᴴ * U = 1) :
    Projector (Uᴴ*P*U) := by
  have hu' : U*Uᴴ = 1 := mul_eq_one_comm.mp hu
  refine ⟨?_,?_⟩
  · change (Uᴴ*P*U)ᴴ = Uᴴ*P*U
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hp.1.eq,Matrix.mul_assoc]
  calc
    _ = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu',mul_one,Matrix.mul_assoc Uᴴ P P,hp.2]

omit [DecidableEq ι] in
/-- Cyclicity identifies the physical trace in Theorem 1
with the pullback expression used in the library. -/
theorem physical_trace (ρ P U : Matrix ι ι ℂ) :
    leakageRate ρ P U = 1 - (trace (U*ρ*Uᴴ*P)).re := by
  rw [leakageRate,Matrix.mul_assoc U ρ,Matrix.mul_assoc U,
    trace_mul_comm U]
  simp only [Matrix.mul_assoc]

/-- The inequality needed from Appendix D holds for the
physical pullback, without assuming the minimum formula. -/
theorem pullback_loss (hρ : Density ρ) (hp : Projector P)
    (h : trace (ρ*P) = 1) (hu : Uᴴ*U = 1) :
    leakageRate ρ P U ≤ ‖Uᴴ*P*U - P‖^2 := by
  rw [leakageRate,norm_sub_rev]
  exact loss_le hρ hp (hp.pullback hu) h

/-- The first leakage bound of Theorem 1 for arbitrary mixed
inputs satisfying the stated support condition. -/
theorem mixed_leakage (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) (hu : Uᴴ*U = 1) (hc : U*Q = Q*U) (hd : ‖P-Q‖ < 1) :
    1 - (trace (U*ρ*Uᴴ*P)).re ≤ 4*‖P-Q‖^2 := by
  rw [← physical_trace]
  exact theorem1_leakage ρ P Q U hp.2 hq.2 hu hc h hd (pullback_loss hρ hp h hu)

/-- A common invariant effective projector for one product
step commutes with the full iterated circuit. -/
theorem commute_power (h : U*Q = Q*U) (L : ℕ) : U^L*Q = Q*U^L :=
  (Commute.pow_left (show Commute U Q from h) L).eq

/-- The ordered list of actual Hermitian layer exponentials,
repeated an arbitrary number of times, obeys the same
projector-distance estimate uniformly in the step count. -/
theorem physical_leakage (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) (layers : List (Matrix ι ι ℂ))
    (hl : ∀ H ∈ layers, H.IsHermitian)
    (hc : PhaseCircuit.productStep t layers * Q = Q * PhaseCircuit.productStep t layers)
    (hd : ‖P-Q‖ < 1) (L : ℕ) :
    let V := PhaseCircuit.productStep t layers ^ L
    1 - (trace (V*ρ*Vᴴ*P)).re ≤ 4*‖P-Q‖^2 := by
  have hu := (Matrix.unitaryGroup ι ℂ).pow_mem (PhaseCircuit.product_step_unitary t layers hl) L
  exact mixed_leakage hρ hp hq h (Matrix.mem_unitaryGroup_iff'.mp hu) (commute_power hc L) hd

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
