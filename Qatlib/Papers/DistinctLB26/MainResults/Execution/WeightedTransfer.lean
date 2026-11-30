/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DistinctLB26.MainResults.Execution.FourierReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer from a uniform run to a weighted input law

[Belovs2026], Proposition 3.6, reweights the computational readout of the
uniform Fourier run by square roots of input probabilities. A finite type of
sample labels can encode both the problem type and its input, with multiple
labels allowed to carry the same input. The identity holds for arbitrary
program prefixes and hence at both sides of a query boundary.

<https://arxiv.org/pdf/2604.05133v2#page=16>
-/

namespace Qatlib.Papers.DistinctLB26.MainResults.Execution

open Qatlib.Papers.DistinctLB26.MainResults.Execution
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {n q : ℕ} [NeZero q] {W Y : Type*} [Fintype W]

/-- Rescale each decoded input amplitude for the chosen sample label. -/
def sampleTransfer (x : Y → Label n q) (p : Y → ℝ) (ψ : Joint n q W) :
    EuclideanSpace ℂ (Y × Work n q W) :=
  WithLp.toLp 2 fun z =>
    (Real.sqrt (Fintype.card (Label n q)) : ℂ) * (Real.sqrt (p z.1) : ℂ) *
      readout ψ (x z.1, z.2)

/-- Apply the physical input program independently in every preserved sample sector. -/
def sampledRun (x : Y → Label n q) (prog : List (Instr n q W))
    (ψ : EuclideanSpace ℂ (Y × Work n q W)) : EuclideanSpace ℂ (Y × Work n q W) :=
  WithLp.toLp 2 fun z =>
    inputRun (x z.1) prog (WithLp.toLp 2 fun a => ψ (z.1, a)) z.2

/-- Each execution is linear in the initial vector's scalar amplitude. -/
private theorem input_run_smul (x : Label n q) (prog : List (Instr n q W))
    (c : ℂ) (φ : Local n q W) : inputRun x prog (c • φ) = c • inputRun x prog φ := by
  induction prog generalizing φ with
  | nil => rfl
  | cons instr rest ih =>
    cases instr with
    | gate U => simp only [inputRun, U.map_smul, ih]
    | oracle =>
      have hphase : phaseQuery x (c • φ) = c • phaseQuery x φ := by
        ext a
        change _ * (c * φ a) = c * (_ * φ a)
        ring
      simp only [inputRun, hphase, ih]

/-- A branch of the transferred uniform state has the exact requested initial amplitude. -/
theorem sample_transfer_apply (x : Y → Label n q) (p : Y → ℝ)
    (prog : List (Instr n q W)) (φ : Local n q W) (y : Y) (a : Work n q W) :
    sampleTransfer x p (execute prog (zeroInput φ)) (y, a) =
      (Real.sqrt (p y) : ℂ) * inputRun (x y) prog φ a := by
  change (Real.sqrt (Fintype.card (Label n q)) : ℂ) * (Real.sqrt (p y) : ℂ) *
    readout (execute prog (zeroInput φ)) (x y, a) = _
  rw [readout_execute]
  have hd : 0 < (Fintype.card (Label n q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Label n q)
  have hz : (Real.sqrt (Fintype.card (Label n q)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  let s : ℂ := Real.sqrt (Fintype.card (Label n q))
  calc
    _ = (s * s⁻¹) * ((Real.sqrt (p y) : ℂ) * inputRun (x y) prog φ a) := by
      change s * _ * (s⁻¹ * _) = _
      ring
    _ = _ := by rw [mul_inv_cancel₀ (show s ≠ 0 from hz), one_mul]

/-- Transferring a uniform prefix equals running that prefix on the weighted input state. -/
theorem sample_transfer_execute (x : Y → Label n q) (p : Y → ℝ)
    (prog : List (Instr n q W)) (φ : Local n q W) :
    sampleTransfer x p (execute prog (zeroInput φ)) =
      sampledRun x prog
        (WithLp.toLp 2 fun (y, a) => (Real.sqrt (p y) : ℂ) * φ a) := by
  ext z
  rcases z with ⟨y, a⟩
  rw [sample_transfer_apply]
  change (Real.sqrt (p y) : ℂ) * inputRun (x y) prog φ a =
    inputRun (x y) prog ((Real.sqrt (p y) : ℂ) • φ) a
  simp only [input_run_smul, PiLp.smul_apply, smul_eq_mul]

/-- A probability law preserves the norm of the work input under the transferred run. -/
theorem sample_transfer_norm [Fintype Y] (x : Y → Label n q) (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hmass : ∑ y, p y = 1)
    (prog : List (Instr n q W)) (φ : Local n q W) :
    ‖sampleTransfer x p (execute prog (zeroInput φ))‖ = ‖φ‖ := by
  have hs : ‖sampleTransfer x p (execute prog (zeroInput φ))‖ ^ 2 = ‖φ‖ ^ 2 := by
    calc
      _ = ∑ y, p y * ‖inputRun (x y) prog φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sample_transfer_apply, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp y)]
      _ = _ := by
        simp_rw [inputRun_norm]
        rw [← Finset.sum_mul, hmass, one_mul]
  nlinarith [norm_nonneg (sampleTransfer x p (execute prog (zeroInput φ))), norm_nonneg φ]

end

end Qatlib.Papers.DistinctLB26.MainResults.Execution
