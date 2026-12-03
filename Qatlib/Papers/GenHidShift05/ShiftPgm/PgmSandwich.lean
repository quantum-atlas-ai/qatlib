/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PgmSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The supported inverse-root formula for the hidden-shift PGM

[ChildsVanDam2007HiddenShift], p. 5, Eqs. (10)–(13). Each Fourier block is a
direct sum over the solution fibres. Its inverse root acts only on their
normalized vectors. Applied to a queried state, it gives the stated
conditional rank-one effect at the Eq. (13) scale.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Papers.GenHidShift05.MainResults (card_fiber_eq_sum_indicator)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} {B : Type} [Fintype B]

/-- Counting one constant over one physical solution fibre. -/
theorem pgm_const_on_fibre (f : B → ZMod N) (w : ZMod N) (a : ℂ) :
    (∑ b, if f b = w then a else 0) = (pgmFibreCount f w:ℂ)*a := by
  have hc : (∑ b, if f b = w then 1 else (0:ℂ)) = (pgmFibreCount f w:ℂ) := by
    unfold pgmFibreCount
    rw [card_fiber_eq_sum_indicator]
    push_cast
    exact Finset.sum_congr rfl (fun b _ => by split <;> simp)
  calc
    _ = ∑ b, (if f b = w then 1 else (0:ℂ))*a := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : f b = w <;> simp [hb]
    _ = _ := by rw [← Finset.sum_mul, hc]

/-- Matrices constant on the matching fibres and zero across distinct fibres. -/
def pgmFibreKernel (f : B → ZMod N) (a : ZMod N → ℂ) : Matrix B B ℂ :=
  Matrix.of fun p q => if f p = f q then a (f p) else 0

/-- Multiplication of two fibre kernels contracts over the cardinality of their shared fibre. -/
theorem pgm_fibre_kernel_mul (f : B → ZMod N) (a b : ZMod N → ℂ) :
    pgmFibreKernel f a * pgmFibreKernel f b =
      pgmFibreKernel f (fun w => a w*b w*(pgmFibreCount f w:ℂ)) := by
  ext p q
  simp only [Matrix.mul_apply, pgmFibreKernel, Matrix.of_apply]
  by_cases he : f p = f q
  · rw [ite_eq_left he]
    have hsum : (∑ i, (if f p = f i then a (f p) else 0)*(if f i = f q then b (f i) else 0)) =
        ∑ i, if f i = f p then a (f p)*b (f p) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : f i = f p
      · simp [hi, he]
      · simp [Ne.symm hi, hi]
    rw [hsum, pgm_const_on_fibre f (f p)]
    ring
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : f p = f i
    · have hq : f i ≠ f q := fun h => he (hi.trans h)
      simp [hq]
    · simp [hi]

omit [Fintype B] in
/-- A real coefficient kernel is self-adjoint. -/
theorem pgm_fibre_kernel_selfadj (f : B → ZMod N) (a : ZMod N → ℝ) :
    (pgmFibreKernel f (fun w => (a w:ℂ)))ᴴ = pgmFibreKernel f (fun w => (a w:ℂ)) := by
  ext p q
  by_cases he : f p = f q
  · simp [Matrix.conjTranspose_apply, pgmFibreKernel, he]
  · simp [Matrix.conjTranspose_apply, pgmFibreKernel, he, Ne.symm he]

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Concepts.QuditTeleport.TeleportCore (sum_stdAddChar_mul)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct_apply)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} [NeZero N] {B : Type} [Fintype B]

omit [Fintype B] in
/-- The source normalization matrix is constant on each diagonal fibre before
division by the fibre normalization. -/
theorem pgm_ensemble_as_kernel (a : ℂ) (f : B → ZMod N) :
    (∑ s : ZMod N, sourceBlockDensity a f s) = pgmFibreKernel f (fun _ => (N:ℂ)*a) := by
  ext p q
  simp only [Matrix.sum_apply, sourceBlockDensity, pgmFibreKernel, Matrix.of_apply]
  have harg (s : ZMod N) : s*(f p-f q) = (f p-f q)*s := mul_comm _ _
  simp_rw [harg]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases he : f p = f q <;> simp [sub_eq_zero, he, mul_comm]

/-- The normalized support projector has reciprocal fibre cardinalities along its diagonal blocks. -/
theorem pgm_support_as_kernel (f : B → ZMod N) :
    pgmSupport f = pgmFibreKernel f (fun w => (pgmFibreCount f w:ℂ)⁻¹) := by
  ext p q
  simp only [pgmSupport, Matrix.sum_apply, pgmFibreKernel, Matrix.of_apply]
  rw [Finset.sum_eq_single (f p)]
  · rw [outerProduct_apply]
    by_cases he : f p = f q
    · have hn : 0 < (pgmFibreCount f (f p):ℝ) := by exact_mod_cast pgm_count_pos f p
      have hR : ((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹)^2 =
          (pgmFibreCount f (f p):ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hn.le]
      have hC :
          ((↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹) : ℂ))^2 =
            (pgmFibreCount f (f p):ℂ)⁻¹ := by
        have h := congrArg (fun x : ℝ => (x:ℂ)) hR
        push_cast at h
        simpa only [Complex.ofReal_inv] using h
      have h1 : pgmFibreKet f (f p) p = (↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹):ℂ) := by
        simp [pgmFibreKet]
      have h2 : pgmFibreKet f (f p) q = (↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹):ℂ) := by
        simp [pgmFibreKet, he.symm]
      rw [ite_eq_left he, h1, h2, Complex.conj_ofReal, ← pow_two]
      exact hC
    · rw [ite_eq_right he]
      simp [pgmFibreKet, Ne.symm he]
  · intro w _ hw
    simp [outerProduct_apply, pgmFibreKet, Ne.symm hw]
  · simp

/-- Coefficient of the inverse square root on the physical normalization support. -/
def pgmInvWeight (N n : ℕ) (a : ℝ) : ℝ :=
  (Real.sqrt ((N:ℝ)*a*(n:ℝ)))⁻¹*(n:ℝ)⁻¹

/-- The inverse-root matrix divides each normalized nonempty fibre by its square-root eigenvalue. -/
def pgmFilter (a : ℝ) (f : B → ZMod N) : Matrix B B ℂ :=
  pgmFibreKernel f (fun w => (pgmInvWeight N (pgmFibreCount f w) a:ℂ))

omit [NeZero N] [Fintype B] in
/-- The inverse-root support filter is self-adjoint. -/
theorem pgm_filter_selfadj (a : ℝ) (f : B → ZMod N) :
    (pgmFilter a f)ᴴ = pgmFilter a f :=
  pgm_fibre_kernel_selfadj f (fun w => pgmInvWeight N (pgmFibreCount f w) a)

omit [Fintype B] in
/-- The normalized fibre projectors carry their exact inverse-root weights.
An empty fibre contributes the zero matrix. -/
theorem pgm_filter_expansion (a : ℝ) (f : B → ZMod N) :
    pgmFilter a f =
      ∑ w : ZMod N, (↑((Real.sqrt ((N:ℝ)*a*(pgmFibreCount f w:ℝ)))⁻¹):ℂ) •
        Qatlib.Foundations.PureStateMath.Reflection.outerProduct (pgmFibreKet f w) := by
  ext p q
  simp only [pgmFilter, pgmFibreKernel, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (f p)]
  · rw [outerProduct_apply]
    by_cases he : f p = f q
    · rw [ite_eq_left he]
      have hn : 0 ≤ (pgmFibreCount f (f p):ℝ) := Nat.cast_nonneg _
      have hR : (Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹ *
          (Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹ = (pgmFibreCount f (f p):ℝ)⁻¹ := by
        rw [← pow_two, inv_pow, Real.sq_sqrt hn]
      have hC := congrArg (fun x : ℝ => (x:ℂ)) hR
      simp only [Complex.ofReal_mul] at hC
      have h1 : pgmFibreKet f (f p) p = (↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹):ℂ) := by
        simp [pgmFibreKet]
      have h2 : pgmFibreKet f (f p) q = (↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹):ℂ) := by
        simp [pgmFibreKet, he.symm]
      rw [h1, h2, Complex.conj_ofReal, hC]
      exact Complex.ofReal_mul _ _
    · rw [ite_eq_right he]
      simp [pgmFibreKet, Ne.symm he]
  · intro w _ hw
    simp [outerProduct_apply, pgmFibreKet, Ne.symm hw]
  · simp

/-- The spectral inverse root whitenes the actual ensemble sum precisely onto its support. -/
theorem pgm_filter_normalizes (a : ℝ) (ha : 0 < a) (f : B → ZMod N) :
    pgmFilter a f * (∑ s : ZMod N, sourceBlockDensity (a:ℂ) f s) * pgmFilter a f = pgmSupport f := by
  rw [pgm_ensemble_as_kernel, pgm_support_as_kernel, pgmFilter, pgm_fibre_kernel_mul,
    pgm_fibre_kernel_mul]
  ext p q
  simp only [pgmFibreKernel, Matrix.of_apply]
  by_cases he : f p = f q
  · rw [ite_eq_left he, ite_eq_left he]
    let n := pgmFibreCount f (f p)
    have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    have hn : 0 < (n:ℝ) := by simpa only [n, Nat.cast_pos] using pgm_count_pos f p
    have hcost : 0 < (N:ℝ)*a*(n:ℝ) := mul_pos (mul_pos hN ha) hn
    have hR : (pgmInvWeight N n a * ((N:ℝ)*a)*(n:ℝ))*pgmInvWeight N n a*(n:ℝ) = (n:ℝ)⁻¹ := by
      unfold pgmInvWeight
      calc
        _ = ((Real.sqrt ((N:ℝ)*a*(n:ℝ)))⁻¹)^2*((N:ℝ)*a) := by
          field_simp [hn.ne']
        _ = _ := by
          rw [inv_pow, Real.sq_sqrt hcost.le]
          field_simp [hn.ne', hN.ne', ha.ne']
    have hc := congrArg (fun x : ℝ => (x:ℂ)) hR
    push_cast at hc
    exact hc
  · simp [he]

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QuditTeleport.TeleportCore (conj_stdAddChar)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} {B : Type} [Fintype B]

/-- Both fibre kernels contract against a matrix whose coefficients depend only on
the two residue labels. -/
theorem pgm_kernel_sandwich (f : B → ZMod N) (a b : ZMod N → ℂ)
    (coeff : ZMod N → ZMod N → ℂ) :
    pgmFibreKernel f a * (Matrix.of fun p q => coeff (f p) (f q)) * pgmFibreKernel f b =
      Matrix.of fun p q => (pgmFibreCount f (f p):ℂ)*a (f p)*coeff (f p) (f q)*
        (pgmFibreCount f (f q):ℂ)*b (f q) := by
  have hleft (p q : B) :
      (pgmFibreKernel f a * (Matrix.of fun i j => coeff (f i) (f j))) p q =
        (pgmFibreCount f (f p):ℂ)*(a (f p)*coeff (f p) (f q)) := by
    rw [Matrix.mul_apply, ← pgm_const_on_fibre f (f p)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i = f p
    · simp [pgmFibreKernel, hi]
    · simp [pgmFibreKernel, hi, Ne.symm hi]
  ext p q
  rw [Matrix.mul_apply]
  simp_rw [hleft]
  change (∑ i, (pgmFibreCount f (f p):ℂ)*(a (f p)*coeff (f p) (f i))*pgmFibreKernel f b i q) = _
  calc
    _ = ∑ i, if f i = f q then (pgmFibreCount f (f p):ℂ)*(a (f p)*coeff (f p) (f q))*b (f q)
      else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : f i = f q <;> simp [pgmFibreKernel, hi]
    _ = _ := by
      rw [pgm_const_on_fibre f (f q)]
      change _ = (pgmFibreCount f (f p):ℂ)*a (f p)*coeff (f p) (f q)*
        (pgmFibreCount f (f q):ℂ)*b (f q)
      ring

variable [NeZero N]

omit [NeZero N] in
/-- Removing the fibre average from its spectral weight leaves the inverse square root
of the physical eigenvalue, factored into three positive real scales. -/
theorem pgm_filter_count_factor (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    (n:ℂ)*(pgmInvWeight N n a:ℂ) =
      (↑((Real.sqrt (N:ℝ))⁻¹):ℂ) * (↑((Real.sqrt a)⁻¹):ℂ) *
        (↑((Real.sqrt (n:ℝ))⁻¹):ℂ) := by
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hreal : (n:ℝ)*pgmInvWeight N n a =
      (Real.sqrt (N:ℝ))⁻¹ * (Real.sqrt a)⁻¹ * (Real.sqrt (n:ℝ))⁻¹ := by
    unfold pgmInvWeight
    rw [Real.sqrt_mul (mul_nonneg hN ha.le), Real.sqrt_mul hN, mul_inv, mul_inv]
    field_simp [hnR.ne']
  exact_mod_cast hreal

/-- The inverse-root sandwich of the actual frequency density equals the conditional
rank-one effect at the normalization used in Eqs. (13) and (24). -/
theorem pgm_sandwich_effect (a : ℝ) (ha : 0 < a) (f : B → ZMod N) (s : ZMod N) :
    pgmFilter a f * sourceBlockDensity (a:ℂ) f s * pgmFilter a f =
      outerProduct (pgmFrameKet f s) := by
  unfold pgmFilter sourceBlockDensity
  rw [pgm_kernel_sandwich f (fun w => (pgmInvWeight N (pgmFibreCount f w) a:ℂ))
    (fun w => (pgmInvWeight N (pgmFibreCount f w) a:ℂ))
    (fun p q => (a:ℂ)*ZMod.stdAddChar (s*(p-q)))]
  ext p q
  rw [outerProduct_apply]
  have hp := pgm_filter_count_factor (N:=N) a ha _ (pgm_count_pos f p)
  have hq := pgm_filter_count_factor (N:=N) a ha _ (pgm_count_pos f q)
  let R : ℂ := ↑((Real.sqrt (N:ℝ))⁻¹)
  let t : ℂ := ↑((Real.sqrt a)⁻¹)
  let u : ℂ := ↑((Real.sqrt (pgmFibreCount f (f p):ℝ))⁻¹)
  let v : ℂ := ↑((Real.sqrt (pgmFibreCount f (f q):ℝ))⁻¹)
  have ht : (a:ℂ)*t*t = 1 := by
    have hr : a*(Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹ = 1 := by
      rw [mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt ha.le, mul_inv_cancel₀ ha.ne']
    dsimp only [t]
    exact_mod_cast hr
  change (pgmFibreCount f (f p):ℂ)*(pgmInvWeight N (pgmFibreCount f (f p)) a:ℂ)*
      ((a:ℂ)*ZMod.stdAddChar (s*(f p-f q)))*
        (pgmFibreCount f (f q):ℂ)*(pgmInvWeight N (pgmFibreCount f (f q)) a:ℂ) = _
  rw [hp, mul_assoc _ (pgmFibreCount f (f q):ℂ), hq]
  have harg : s*(f p-f q) = f p*s + -(f q*s) := by
    rw [mul_sub, sub_eq_add_neg, mul_comm s (f p), mul_comm s (f q)]
  rw [harg, AddChar.map_add_eq_mul]
  simp only [pgmFrameKet, pgm_scaled_entry, pgmFibreKet, ite_true, map_mul,
    conj_stdAddChar, Complex.conj_ofReal]
  change R*t*u*((a:ℂ)*(ZMod.stdAddChar (f p*s)*ZMod.stdAddChar (-(f q*s))))*
      (R*t*v) = R*(ZMod.stdAddChar (f p*s)*u)*(R*(ZMod.stdAddChar (-(f q*s))*v))
  linear_combination (norm := ring)
    (R*R*u*v*ZMod.stdAddChar (f p*s)*ZMod.stdAddChar (-(f q*s)))*ht

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity (fourierCopies)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Matrix
open scoped BigOperators Matrix

/-- The positive scalar of one common-frequency block after the query and Fourier transform. -/
def pgmScale (M N k : ℕ) : ℝ := (((M:ℝ)*(N:ℝ))^k)⁻¹

/-- The block obtained by restricting the actual Fourier density to one frequency. -/
def queriedPgmBlock {M N : ℕ} [NeZero N] {A : Type} [AddGroup A] [Fintype A] [DecidableEq A]
    (f : Address M N → A) (k : ℕ) (x : Fin k → ZMod N) :
    Matrix (Fin k → Fin M) (Fin k → Fin M) ℂ :=
  Matrix.of fun p q => fourierCopies f k (fun i => (p i,x i)) (fun i => (q i,x i))

/-- The matrix used by the spectral calculation is the actual queried frequency block. -/
theorem queried_pgm_block {M N : ℕ} [NeZero M] [NeZero N]
    {A : Type} [AddGroup A] [Fintype A] [DecidableEq A]
    (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b+1<M) (x : ZMod N),
      f (⟨b, by omega⟩,x) = f (⟨b+1,hb⟩,x+s))
    (inj : Function.Injective (fun x => f (⟨0,NeZero.pos M⟩,x)))
    (k : ℕ) (x : Fin k → ZMod N) :
    queriedPgmBlock f k x =
      sourceBlockDensity (pgmScale M N k:ℂ) (boxDot N M k x) s := by
  ext p q
  simpa only [queriedPgmBlock, Matrix.of_apply, pgmScale, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using
    pgm_actual_frequency_block s f step inj k x p q

/-- The source's supported inverse root applied to the actual finite queried ensemble
and to each of its members, within their common-frequency block. -/
def SourcePgmSandwich : Prop :=
  ∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (queryFamily : ZMod N → Address M N → A),
    (∀ (s : ZMod N) (b : ℕ) (hb : b+1<M) (x : ZMod N),
      queryFamily s (⟨b, by omega⟩,x) = queryFamily s (⟨b+1,hb⟩,x+s)) →
    (∀ s, Function.Injective (fun x => queryFamily s (⟨0,NeZero.pos M⟩,x))) →
    ∀ (k : ℕ) (x : Fin k → ZMod N),
      let a := pgmScale M N k
      let f := boxDot N M k x
      let D := pgmFilter a f
      Dᴴ = D ∧
      (D = ∑ w : ZMod N, (↑((Real.sqrt ((N:ℝ)*a*(pgmFibreCount f w:ℝ)))⁻¹):ℂ) •
        outerProduct (pgmFibreKet f w)) ∧
      D * (∑ s : ZMod N, queriedPgmBlock (queryFamily s) k x) * D = pgmSupport f ∧
      (∀ s, D * queriedPgmBlock (queryFamily s) k x * D = outerProduct (pgmFrameKet f s))

/-- The actual inverse-root sandwich yields the conditional measurement effects of
Eq. (13). On the full ensemble sum it yields their physical support projector. -/
theorem source_pgm_sandwich : SourcePgmSandwich := by
  intro M N _ _ A _ _ _ queryFamily step inj k x
  have ha : 0 < pgmScale M N k := by
    have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    exact inv_pos.mpr (pow_pos (mul_pos hM hN) k)
  refine ⟨pgm_filter_selfadj _ _, pgm_filter_expansion _ _, ?_, ?_⟩
  · simp_rw [queried_pgm_block _ _ (step _) (inj _)]
    exact pgm_filter_normalizes _ ha _
  · intro s
    rw [queried_pgm_block s _ (step s) (inj s)]
    exact pgm_sandwich_effect _ ha _ s

end Qatlib.Papers.GenHidShift05
