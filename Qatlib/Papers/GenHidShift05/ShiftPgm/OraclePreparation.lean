/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import QuantumInfo.ForMathlib.Matrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# One-query preparation of the generalized hidden-shift state

The input is uniform on the two address registers. A reversible query
adds the label of the addressed pair to a finite value register. We use
the actual matrix partial trace over the value register to obtain the
uniform mixture of shifted fibre states in [ChildsVanDam2007HiddenShift],
equations (1)–(3). The query count here covers state preparation.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators ComplexConjugate

namespace Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation

/-- The block index and the cyclic coordinate retained after querying. -/
abbrev Address (M N : ℕ) := Fin M × ZMod N

variable {M N : ℕ} [NeZero M] [NeZero N]
variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]

/-- The fibre identifier of an address for the hidden shift `s`. -/
def offset (s : ZMod N) (p : Address M N) : ZMod N := p.2 - (p.1.val : ZMod N) * s

omit [NeZero M] [NeZero N] [AddGroup A] [Fintype A] [DecidableEq A] in
/-- The source's within-row translation condition determines every label from row zero. -/
theorem source_rows (hM : 0 < M) (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (p : Address M N) :
    f p = f (⟨0, hM⟩, offset s p) := by
  have rows : ∀ (b : ℕ) (hb : b < M) (x : ZMod N),
      f (⟨b, hb⟩, x) = f (⟨0, hM⟩, x - (b : ZMod N) * s) := by
    intro b
    induction b with
    | zero =>
      intro hb x
      simp
    | succ b ih =>
      intro hb x
      have hstep := step b hb (x - s)
      simp only [sub_add_cancel] at hstep
      rw [← hstep, ih (by omega) (x - s)]
      congr 2
      push_cast
      ring
  exact rows p.1.val p.1.isLt p.2

omit [NeZero M] [NeZero N] in
/-- Reversible addition of the queried label into the value register. -/
def labelPermutation (f : Address M N → A) : Equiv.Perm (Address M N × A) where
  toFun p := (p.1, f p.1 + p.2)
  invFun p := (p.1, -f p.1 + p.2)
  left_inv p := by simp [← add_assoc]
  right_inv p := by simp [← add_assoc]

omit [NeZero M] [NeZero N] in
/-- The inverse-indexed permutation matrix implements the source value oracle. -/
def valueOracle (f : Address M N → A) : Matrix (Address M N × A) (Address M N × A) ℂ :=
  Equiv.Perm.permMatrix ℂ (labelPermutation f).symm

omit [NeZero M] in
/-- The value oracle is a unitary permutation of computational basis addresses. -/
theorem valueOracle_unitary (f : Address M N → A) :
    valueOracle f ∈ Matrix.unitaryGroup (Address M N × A) ℂ := by
  rw [valueOracle, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- The single evaluation that follows uniform address preparation. -/
def preparation : Circuit (Address M N × A) := [.query]

/-- Uniform input on both addresses with a zero value register. -/
def input : QState (Address M N × A) :=
  TensorState (TensorState (Uniform (Fin M)) (Uniform (ZMod N))) (Ket (0 : A))

/-- The input to the query is a normalized state. -/
theorem input_normalized : Normalized (input (M := M) (N := N) (A := A)) := by
  apply normalized_tensorState
  · apply normalized_tensorState
    · exact normalized_uniform (by simpa using (NeZero.pos M))
    · exact normalized_uniform (by simpa [ZMod.card] using (NeZero.pos N))
  · exact normalized_ket (0 : A)

/-- The state after evaluating the hiding function in the input superposition. -/
def queried (f : Address M N → A) : QState (Address M N × A) :=
  Run (valueOracle f) preparation input

omit [NeZero M] in
/-- Equation (1) follows by evaluating the one-query word on the computational basis. -/
theorem queried_apply (f : Address M N → A) (p : Address M N) (a : A) :
    queried f (p, a) =
      Uniform (Fin M) p.1 * Uniform (ZMod N) p.2 * Ket (f p) a := by
  rw [queried, preparation, run_query, run_nil, valueOracle]
  simp only [ApplyGate, Matrix.permMatrix_mulVec]
  change Uniform (Fin M) p.1 * Uniform (ZMod N) p.2 * Ket 0 (-f p + a) = _
  simp only [Ket, neg_add_eq_zero]
  by_cases ha : a = f p
  · rw [ite_eq_left ha.symm, ite_eq_left ha]
  · rw [ite_eq_right (Ne.symm ha), ite_eq_right ha]

/-- The physical state in equation (1) remains normalized after the query. -/
theorem queried_normalized (f : Address M N → A) : Normalized (queried f) := by
  apply normalized_run (valueOracle f) (valueOracle_unitary f)
  · simp [preparation]
  · exact input_normalized

omit [NeZero M] [NeZero N] [AddGroup A] [Fintype A] [DecidableEq A] in
/-- One independent preparation evaluates the hiding function exactly once. -/
theorem preparation_count : QueryCount (preparation (M := M) (N := N) (A := A)) = 1 := rfl

/-- The normalized uniform vector on the fibre with label `z`, equation (2). -/
def fibre (s z : ZMod N) : QState (Address M N) :=
  fun p => if z = offset s p then Uniform (Fin M) p.1 else 0

omit [NeZero M] [NeZero N] in
/-- Membership of the fibre is the affine relation printed in equation (2). -/
theorem offset_eq_iff (s z : ZMod N) (p : Address M N) :
    z = offset s p ↔ p.2 = z + (p.1.val : ZMod N) * s := by
  unfold offset
  rw [eq_sub_iff_add_eq, eq_comm]

/-- Equation (3), the uniform mixture over the cyclic fibre labels. -/
def shiftDensity (s : ZMod N) : Matrix (Address M N) (Address M N) ℂ :=
  ((N : ℂ)⁻¹) • ∑ z : ZMod N, outerProduct (fibre s z)

/-- Forget the actual final value register after the query. -/
def oracleDensity (f : Address M N → A) : Matrix (Address M N) (Address M N) ℂ :=
  Matrix.traceRight (outerProduct (queried f))

/-- The constant amplitude for a uniform register of the given size. -/
private def invRoot (n : ℕ) : ℂ := ((Real.sqrt (n : ℝ))⁻¹ : ℝ)

/-- The squared magnitude of the uniform amplitude. -/
private theorem root_sq (n : ℕ) :
    invRoot n * (starRingEnd ℂ) (invRoot n) = (n : ℂ)⁻¹ := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h : (Real.sqrt n : ℝ)⁻¹ * (Real.sqrt n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hnR]
  unfold invRoot
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, h, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Summing two equal-label indicators retains their coefficient exactly once. -/
private theorem sum_labels {T : Type*} [Fintype T] [DecidableEq T]
    (u v : T) (c : ℂ) :
    (∑ a : T, if a = u ∧ a = v then c else 0) = if u = v then c else 0 := by
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl, Finset.sum_eq_single u]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · rw [ite_eq_right huv]
    apply Finset.sum_eq_zero
    intro a _
    have ha : ¬ (a = u ∧ a = v) := fun h => huv (h.1.symm.trans h.2)
    simp [ha]

omit [NeZero M] in
/-- In the mixture, two entries have nonzero coherence exactly when they share a fibre. -/
theorem shiftDensity_apply (s : ZMod N) (p q : Address M N) :
    shiftDensity s p q = if offset s p = offset s q then (N : ℂ)⁻¹ * (M : ℂ)⁻¹ else 0 := by
  have hterm (z : ZMod N) : outerProduct (fibre s z) p q =
      if z = offset s p ∧ z = offset s q then (M : ℂ)⁻¹ else 0 := by
    rw [outerProduct_apply]
    by_cases h : z = offset s p ∧ z = offset s q
    · rw [fibre, fibre, ite_eq_left h.1, ite_eq_left h.2, ite_eq_left h]
      simpa only [Uniform, Fintype.card_fin, ← Complex.ofReal_inv, invRoot] using root_sq M
    · rw [fibre, fibre, ite_eq_right h]
      by_cases hp : z = offset s p
      · rw [ite_eq_right (fun hq => h ⟨hp, hq⟩), map_zero, mul_zero]
      · rw [ite_eq_right hp, zero_mul]
  simp only [shiftDensity, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hterm]
  rw [sum_labels]
  split_ifs <;> simp

omit [NeZero M] in
/-- Equations (1)–(3) agree under actual partial trace, for any injective value labelling
of the fibres. -/
theorem oracleDensity_eq (s : ZMod N) (f₀ : ZMod N → A)
    (hinj : Function.Injective f₀) :
    oracleDensity (fun p : Address M N => f₀ (offset s p)) = shiftDensity (M := M) s := by
  ext p q
  rw [shiftDensity_apply]
  let u := f₀ (offset s p)
  let v := f₀ (offset s q)
  have hterm (a : A) : outerProduct (queried (fun p : Address M N => f₀ (offset s p)))
      (p, a) (q, a) = if a = u ∧ a = v then (N : ℂ)⁻¹ * (M : ℂ)⁻¹ else 0 := by
    rw [outerProduct_apply, queried_apply, queried_apply]
    change Uniform (Fin M) p.1 * Uniform (ZMod N) p.2 * Ket u a *
      (starRingEnd ℂ) (Uniform (Fin M) q.1 * Uniform (ZMod N) q.2 * Ket v a) = _
    by_cases h : a = u ∧ a = v
    · rw [Ket, Ket, ite_eq_left h.1, ite_eq_left h.2, ite_eq_left h, mul_one, mul_one]
      simp only [Uniform, Fintype.card_fin, ZMod.card, ← Complex.ofReal_inv]
      change (invRoot M * invRoot N) * (starRingEnd ℂ) (invRoot M * invRoot N) = _
      rw [map_mul]
      calc
        _ = (invRoot N * (starRingEnd ℂ) (invRoot N)) *
            (invRoot M * (starRingEnd ℂ) (invRoot M)) := by ring
        _ = _ := by rw [root_sq N, root_sq M]
    · rw [Ket, Ket, ite_eq_right h]
      by_cases hp : a = u
      · rw [ite_eq_right (fun hq => h ⟨hp, hq⟩), mul_zero, map_zero, mul_zero]
      · rw [ite_eq_right hp, mul_zero, zero_mul]
  change (∑ a : A, outerProduct (queried (fun p : Address M N => f₀ (offset s p)))
    (p, a) (q, a)) = _
  simp_rw [hterm]
  rw [sum_labels]
  have he : u = v ↔ offset s p = offset s q := hinj.eq_iff
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (he.mpr hq))]

/-- An arbitrary source oracle with injective first row and the within-row shift promise
prepares the same density matrix. -/
theorem source_preparation (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (inj : Function.Injective (fun x => f (⟨0, NeZero.pos M⟩, x))) :
    oracleDensity f = shiftDensity s := by
  let f₀ : ZMod N → A := fun x => f (⟨0, NeZero.pos M⟩, x)
  have hf : f = fun p => f₀ (offset s p) :=
    funext (source_rows (NeZero.pos M) s f step)
  exact (congrArg oracleDensity hf).trans (oracleDensity_eq s f₀ inj)

/-- Every fibre has one address for each block and its state in equation (2) is normalized. -/
theorem fibre_normalized (s z : ZMod N) : Normalized (fibre (M := M) s z) := by
  unfold Normalized
  rw [Fintype.sum_prod_type]
  have hsum (b : Fin M) :
      (∑ x : ZMod N, ‖fibre s z (b, x)‖ ^ 2) = ‖Uniform (Fin M) b‖ ^ 2 := by
    rw [Finset.sum_eq_single (z + (b.val : ZMod N) * s)]
    · simp [fibre, offset_eq_iff]
    · intro x _ hx
      simp [fibre, offset_eq_iff, hx]
    · simp
  simp_rw [hsum]
  exact normalized_uniform (by simpa using NeZero.pos M)

omit [NeZero M] in
/-- The actual value-register slice is the fibre state times the uniform cyclic amplitude. -/
theorem queried_slice (s z : ZMod N) (f₀ : ZMod N → A) (hinj : Function.Injective f₀)
    (p : Address M N) :
    queried (fun q : Address M N => f₀ (offset s q)) (p, f₀ z) =
      Uniform (ZMod N) z * fibre s z p := by
  rw [queried_apply]
  simp only [Ket, hinj.eq_iff, fibre]
  by_cases hz : z = offset s p
  · simp [hz, Uniform, mul_comm]
  · simp [hz]

/-- In the actual queried state, the total probability of the outcome corresponding to
each fibre is one over the cyclic group size. -/
theorem fibre_probability (s z : ZMod N) (f₀ : ZMod N → A)
    (hinj : Function.Injective f₀) :
    (∑ p : Address M N, BornProb (queried (fun q : Address M N => f₀ (offset s q))) (p, f₀ z)) =
      (N : ℝ)⁻¹ := by
  simp only [BornProb, queried_slice s z f₀ hinj, norm_mul, mul_pow, ← Finset.mul_sum]
  change ‖Uniform (ZMod N) z‖ ^ 2 * (∑ p : Address M N, ‖fibre s z p‖ ^ 2) = _
  rw [show (∑ p : Address M N, ‖fibre s z p‖ ^ 2) = 1 from fibre_normalized (M := M) s z, mul_one]
  simp only [Uniform, ZMod.card, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- The joint state of independently queried copies, grouping the discarded registers last. -/
def queriedCopies (f : Address M N → A) (k : ℕ) :
    QState ((Fin k → Address M N) × (Fin k → A)) :=
  fun p => ∏ i : Fin k, queried f (p.1 i, p.2 i)

omit [NeZero M] in
/-- The entries of the discarded-register state factor as the product of independently
prepared reduced states. This is the tensor-power preparation including zero copies. -/
theorem forget_copies (f : Address M N → A) (k : ℕ) (p q : Fin k → Address M N) :
    Matrix.traceRight (outerProduct (queriedCopies f k)) p q =
      ∏ i : Fin k, oracleDensity f (p i) (q i) := by
  change (∑ a : Fin k → A, outerProduct (queriedCopies f k) (p, a) (q, a)) = _
  simp only [outerProduct_apply, queriedCopies, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => A)
    (fun i a => queried f (p i, a) * (starRingEnd ℂ) (queried f (q i, a)))).symm

/-- One preparation word per register of an independent batch. -/
def batch (k : ℕ) : List (Circuit (Address M N × A)) :=
  List.replicate k preparation

omit [NeZero M] [NeZero N] [AddGroup A] [Fintype A] [DecidableEq A] in
/-- The total charge for the independent batch is exactly one hiding query per copy. -/
theorem batch_count (k : ℕ) :
    (((batch (M := M) (N := N) (A := A) k).map QueryCount).sum) = k := by
  simp [batch, List.map_replicate, preparation_count]

omit [NeZero M] in
/-- Equations (1)–(3) produce the actual tensor-power state on independently prepared
registers, with exactly the query count used for the source's copies. -/
theorem prepare_copies (s : ZMod N) (f₀ : ZMod N → A) (hinj : Function.Injective f₀)
    (k : ℕ) (p q : Fin k → Address M N) :
    Matrix.traceRight (outerProduct (queriedCopies (fun a : Address M N => f₀ (offset s a)) k)) p q =
        ∏ i : Fin k, shiftDensity s (p i) (q i) ∧
      (((batch (M := M) (N := N) (A := A) k).map QueryCount).sum) = k := by
  exact ⟨by simp only [forget_copies, oracleDensity_eq s f₀ hinj],
    batch_count k⟩

end Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation
