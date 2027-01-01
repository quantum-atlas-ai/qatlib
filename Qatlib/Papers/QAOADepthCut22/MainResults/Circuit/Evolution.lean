/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Mixer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Alternating QAOA evolution for a diagonal real cost

The matrix product is ordered exactly as in Eq. (2.1) of
arXiv:2110.14206v3. The first cost layer acts on the uniform
superposition first. This construction applies also to costs on
hyperedges, without a locality assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {p : ℕ}

/-- The real cost as a diagonal Hamiltonian. -/
def driver (c : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  diagonal fun x => (c x : ℂ)

omit [DecidableEq V] in
theorem driver_hermitian (c : (V → Bool) → ℝ) : (driver c)ᴴ = driver c := by
  rw [driver,diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- Real-time evolution `exp(-itA)`, with the sign used on kets. -/
def evolve {I : Type} [DecidableEq I] [Fintype I] (t : ℝ) (A : Matrix I I ℂ) :
    Matrix I I ℂ := NormedSpace.exp ((-t) • (Complex.I • A))

theorem evolve_unitary {I : Type} [DecidableEq I] [Fintype I] (t : ℝ)
    {A : Matrix I I ℂ} (ha : Aᴴ = A) : evolve t A ∈ unitaryGroup I ℂ := by
  let B := (-t) • (Complex.I • A)
  have hb : Bᴴ = -B := by
    simp [B,conjTranspose_smul,ha]
  change NormedSpace.exp B ∈ unitaryGroup I ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hb, ← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

/-- Cost evolution multiplies each configuration by its scalar phase. -/
theorem evolve_driver (t : ℝ) (c : (V → Bool) → ℝ) :
    evolve t (driver c) =
      diagonal (fun x => Complex.exp (-Complex.I * (t:ℂ) * (c x:ℂ))) := by
  rw [evolve,driver,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_neg, ← Complex.exp_eq_exp_ℂ]
  congr 1
  ring

/-- One layer, cost first and mixer second. -/
def step (β γ : ℝ) (c : (V → Bool) → ℝ) := evolve β (mixer V) * evolve γ (driver c)

theorem step_unitary (β γ : ℝ) (c : (V → Bool) → ℝ) :
    step β γ c ∈ unitaryGroup (V → Bool) ℂ :=
  (unitaryGroup _ _).mul_mem (evolve_unitary β mixer_hermitian)
    (evolve_unitary γ (driver_hermitian c))

/-- The kernel for one step, in the direction of the ket. -/
theorem step_entry (β γ : ℝ) (c : (V → Bool) → ℝ) (x y : V → Bool) :
    step β γ c x y =
      (∏ v, q (-β) (x v) (y v)) * Complex.exp (-Complex.I * (γ:ℂ) * (c y:ℂ)) := by
  rw [step,evolve_driver,Matrix.mul_diagonal,evolve,mixer_entry]

/-- The depth-`p` circuit matrix in chronological execution order. -/
def circuit : (m : ℕ) → (Fin m → ℝ) → (Fin m → ℝ) → ((V → Bool) → ℝ) →
    Matrix (V → Bool) (V → Bool) ℂ
  | 0, _, _, _ => 1
  | m+1, β, γ, c =>
      circuit m (fun r => β r.succ) (fun r => γ r.succ) c * step (β 0) (γ 0) c

theorem circuit_unitary (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) :
    circuit p β γ c ∈ unitaryGroup (V → Bool) ℂ := by
  induction p with
  | zero => exact (unitaryGroup _ _).one_mem
  | succ m ih =>
    rw [circuit]
    exact (unitaryGroup _ _).mul_mem (ih _ _) (step_unitary _ _ _)

/-- The product of one `|+⟩` state at every site. -/
def plus (V : Type) [Fintype V] : (V → Bool) → ℂ :=
  fun _ => (Real.sqrt (2:ℝ) : ℂ)⁻¹ ^ Fintype.card V

/-- The output of Eq. (2.1), for an arbitrary real cost function. -/
def state (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) : (V → Bool) → ℂ :=
  circuit p β γ c *ᵥ plus V

/-- Mean of a diagonal observable in the output state. -/
def expectation (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (O : (V → Bool) → ℂ) : ℂ :=
  ∑ x, star (state β γ c x) * state β γ c x * O x

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
