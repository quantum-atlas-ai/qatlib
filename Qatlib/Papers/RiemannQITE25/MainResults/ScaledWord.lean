/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ProductConnection
public import Qatlib.Papers.RiemannQITE25.MainResults.WordError
public import Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct

@[expose] public section

/-!
# Rescaled DB-QITE preparation

Section 4 of arXiv:2504.01065v1 takes `α=10`, `β=1` in its
numerical study. We keep both scales positive and trace their effect
through the *executed* word. Hamiltonian and reference durations
scale in opposite directions. The three query counts are invariant.
No claim about the optimizer's performance is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ScaledWord

open Matrix NormedSpace
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
open Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer)
open Qatlib.Papers.RiemannQITE25.MainResults.Word
open Qatlib.Papers.RiemannQITE25.MainResults.WordError
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder
open Qatlib.Papers.RiemannQITE25.MainResults.ProjectorPhase

/-- Signed simulation times scale by `x` and reference times by `y`. -/
def adjust (x y : ℝ) : Gate ℝ → Gate ℝ
  | .warm u => .warm u
  | .diagonal t => .diagonal (y * t)
  | .hamiltonian t => .hamiltonian (x * t)

/-- The transformation preserves each kind of occurrence separately. -/
theorem count_adjust (x y : ℝ) (k : Kind) (w : List (Gate ℝ)) :
    count k (w.map (adjust x y)) = count k w := by
  have hk (g : Gate ℝ) : (adjust x y g).kind = g.kind := by cases g <;> rfl
  simp [count, List.countP_map, Function.comp_def, hk]

/-- Error is charged at the actual Hamiltonian times. -/
theorem budget_adjust (x y : ℝ) (f : ℝ → ℝ) (w : List (Gate ℝ)) :
    simulationBudget f (w.map (adjust x y)) = simulationBudget (fun t => f (x * t)) w := by
  induction w with
  | nil => rfl
  | cons g w ih => cases g <;> simp [adjust, simulationBudget, ih]

private theorem adjust_adjoint (x y : ℝ) (w : List (Gate ℝ)) :
    (adjointWord w).map (adjust x y) = adjointWord (w.map (adjust x y)) := by
  have h (g : Gate ℝ) : adjust x y g.adj = (adjust x y g).adj := by
    cases g <;> simp [adjust, Gate.adj]
  simp [adjointWord, Function.comp_def, h]

/-- The word of Equation (12) with the reciprocal duration factors of Section 4. -/
def word (α β : ℝ) (s : ℕ → ℝ) (k : ℕ) : List (Gate ℝ) :=
  (prepareWord gcStep s k).map (adjust (Real.sqrt (β / α)) (Real.sqrt (α / β)))

/-- Reweighting leaves the number of queries unchanged. -/
theorem word_counts (α β : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    let w := word α β s k
    count .warm w = 3 ^ k ∧ count .hamiltonian w + 1 = 3 ^ k ∧
      2 * count .diagonal w + 1 = 3 ^ k := by
  simp only [word, count_adjust]
  exact gc_word_counts s k

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
  (hH : H.IsHermitian) (z : ι) (U : Matrix.unitaryGroup ι ℂ)

/-- The scaled recurrence conjugates the new reference phase by precisely
the previous scaled preparation. -/
theorem execute_scaled (α β : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    let V := execute hH z U (word α β s k)
    let p := Real.sqrt (β / α) * Real.sqrt (s k)
    let q := Real.sqrt (α / β) * Real.sqrt (s k)
    execute hH z U (word α β s (k+1)) =
      pulse hH p * V * pulse (reference_hermitian z) q * V⁻¹ * pulse hH (-p) * V := by
  have ha := execute_adjoint hH z U (word α β s k)
  unfold execute word at ha ⊢
  simp only [prepareWord, gcStep, List.map_append, List.map_cons, List.map_nil,
    adjust_adjoint, adjust, mul_neg, evaluate_append, evaluate_hamiltonian, evaluate_diagonal, ha]

omit [Fintype ι] [DecidableEq ι] in
private theorem scale (A : Matrix ι ι ℂ) (x t : ℝ) :
    ((t : ℂ) * Complex.I) • (x • A) = (((x * t : ℝ) : ℂ) * Complex.I) • A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Complex.ofReal_mul]
  change ((t : ℂ) * Complex.I * x) • A = _
  rw [mul_comm _ (x : ℂ), mul_assoc]

/-- The rescaled product is the output of the next circuit level up to
the final scalar phase. The equality uses the actual earlier state. -/
theorem scaled_product {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (s : ℕ → ℝ) (k : ℕ) :
    let v := fun j => (execute hH z U (word α β s j)).val *ᵥ Pi.single z 1
    let q := Real.sqrt (α / β) * Real.sqrt (s k)
    groupProduct (α⁻¹ • H) (β⁻¹ • outer (v k)) (α * β * s k) *ᵥ v k =
      Complex.exp (-((q : ℂ) * Complex.I)) • v (k+1) := by
  intro v q
  let V := execute hH z U (word α β s k)
  have hn : Normalized (v k) := by
    have h0 : Normalized (Pi.single z (1 : ℂ)) := by
      have he : Pi.single z (1 : ℂ) = Qatlib.Foundations.PureStateMath.Ket z := by
        funext i
        simp [Pi.single_apply, Qatlib.Foundations.PureStateMath.Ket]
      rw [he]
      exact normalized_ket _
    exact normalized_applyGate V.property h0
  have hp (r : ℝ) : V.val * (pulse (reference_hermitian z) r).val * V.valᴴ =
      exp (((r : ℂ) * Complex.I) • outer (v k)) := prepared_pulse z V r
  rw [rescale _ _ ha hb]
  simp only [scaled, groupProduct, neg_smul, scale]
  rw [← mulVec_mulVec, ← neg_smul _ (outer (v k)), projector_exp_mulVec (ψ := v k) hn, mulVec_smul]
  have he := execute_scaled hH z U α β s k
  let p := Real.sqrt (β / α) * Real.sqrt (s k)
  have hev : v (k+1) = ((pulse hH p).val * V.val *
      (pulse (reference_hermitian z) q).val * V.valᴴ *
      (pulse hH (-p)).val * V.val) *ᵥ Pi.single z 1 := by
    unfold v
    rw [he]
    rfl
  rw [hev, ← hp q, pulse_matrix hH p, pulse_matrix hH (-p), Complex.ofReal_neg, neg_mul, neg_smul]
  simp only [v, V, q, p, ← mulVec_mulVec]

end Qatlib.Papers.RiemannQITE25.MainResults.ScaledWord
