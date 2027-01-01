/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Shift
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Template
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Endpoint signs from ordinary integer comparisons

After the static degree-dependent conversion the algorithm uses a pivot,
a bounded prime search, integer polynomial arithmetic and a comparison
against zero. The proof treats the identically zero word separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial
open Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
open Hermite

/-- An exact comparison on a signed integer. -/
def compareInt (a : ℤ) : Ordering := if a < 0 then .lt else if 0 < a then .gt else .eq

/-- This is the three-way comparison used by the semantic sign table. -/
theorem compareInt_eq (a : ℤ) : compareInt a = direction (a : ℝ) := by
  simp [compareInt, direction]

/-- Read the sign of a finite cosine series. The only input-dependent
operations are integer operations and tests. -/
def query {d : ℕ} (M K : ℕ) (a : Fin (d+1) → ℤ) : Ordering :=
  if ∃ i, a i ≠ 0 then
    compareInt (integerValue M (2*d) K (shifted (pivot a)) (weights a))
  else .eq

/-- A fixed precision rule is valid for every coefficient vector. -/
theorem query_exact {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (h₀ : 0 < M) (d : ℕ) :
    ∃ K : ℕ, ∀ a : Fin (d+1) → ℤ,
      query M K a = direction (cosineSum θ Fin.val a) := by
  obtain ⟨K,hK⟩ := compare_constant hm h₀ (2*d)
  refine ⟨K, fun a => ?_⟩
  rw [query]
  split
  next ha =>
    rw [compareInt_eq, direction_eq]
    have h := (hK _ _ (shift_degree (pivot a)) (pivot_nonzero a ha)).symm
    rw [shift_value] at h
    have ht : 0 < 4 + 2 * Real.cos ((pivot a).val * θ) := by
      linarith [Real.neg_one_le_cos ((pivot a).val * θ)]
    exact h.trans (by simpa only [one_mul] using
      ((Same.pos ht (show (0 : ℝ) < 1 by norm_num)).mul
        (Same.refl (cosineSum θ Fin.val a))))
  next h =>
    push Not at h
    simp [direction,cosineSum,h]

/-- Arithmetic identity for the printed endpoint. -/
theorem endpoint_scale {D : ℕ} (hd : 0 < D) :
    ((100 * D : ℕ) : ℝ) * GridBound.width D ^ 2 = 1 := by
  unfold GridBound.width
  push_cast
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (D : ℝ))]
  field_simp
  norm_num

/-- A sign evaluator specialized to any degree cap, before the integer
polynomial is supplied. -/
theorem polynomial_sign {D : ℕ} (hd : 0 < D) (d : ℕ) :
    ∃ (C : Coefficients d) (K : ℕ), ∀ q : ℤ[X], q.natDegree ≤ d →
      query (100*D) K (transform C q) = direction ((toReal q).eval (endpoint D)) := by
  obtain ⟨C,hC⟩ := conversion d
  obtain ⟨K,hK⟩ := query_exact (endpoint_scale hd) (by positivity) d
  refine ⟨C,K,fun q hq => ?_⟩
  rw [hK,hC _ hq,direction_eq]
  simpa only [one_mul,endpoint] using
    ((Same.pos (show (0 : ℝ) < 2^d by positivity) (show (0 : ℝ) < 1 by norm_num)).mul
      (Same.refl ((toReal q).eval (endpoint D))))

/-- The finite sign vector computed without supplying any real values. -/
def signs {d : ℕ} (D K : ℕ) (C : Coefficients d) (t : Finset Test)
    (a : Cell → ℤ) : ↥t → Ordering :=
  fun i => query (100*D) K (transform C (instantiate a i.val))

/-- All tests use one integer matrix and one constant threshold. -/
theorem signs_exact {D : ℕ} (hd : 0 < D) (t : Finset Test) :
    ∃ (C : Coefficients (t.sup natDegree)) (K : ℕ), ∀ a : Cell → ℤ,
      signs D K C t a = observations t (specialize a (endpoint D)) := by
  obtain ⟨C,K,h⟩ := polynomial_sign hd (t.sup natDegree)
  refine ⟨C,K,fun a => ?_⟩
  ext i
  have he : (instantiate a i.val).natDegree ≤ t.sup natDegree :=
    natDegree_map_le.trans (Finset.le_sup i.property)
  change query (100*D) K (transform C (instantiate a i.val)) = _
  rw [h _ he]
  simp only [observations, specialize, RingHom.comp_apply, coe_eval₂RingHom,
    toReal, eval_map]

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
