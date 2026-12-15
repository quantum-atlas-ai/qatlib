/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Ring homomorphisms on black-box encodings

The representation may assign several codes to one element. Comparisons use the
equality oracle, and arithmetic acts on the decoded values. Reversible queries
retain the input codes and translate a separate answer register.

The kernel contract treats a ring homomorphism as an available encoded operation,
as in the ideal-processing setting of [WocjanEtAl2009], Section 4. The Horner ledger
counts arithmetic invocations and excludes the cost of realizing the primitives.
-/

@[expose] public section

namespace Qatlib.Concepts.AlgebraicOracle.BlackBoxRingHom

/-- A finite and possibly redundant ring representation with exact primitive oracles. -/
structure Encoding (R C : Type*) [Ring R] where
  finite_codes : Finite C
  decode : C → R
  surjective_decode : Function.Surjective decode
  zero : C
  one : C
  add : C → C → C
  mul : C → C → C
  equal : C → C → Bool
  decode_zero : decode zero = 0
  decode_one : decode one = 1
  decode_add (x y : C) : decode (add x y) = decode x + decode y
  decode_mul (x y : C) : decode (mul x y) = decode x * decode y
  equal_spec (x y : C) : equal x y = true ↔ decode x = decode y

variable {R S T C D V A : Type*} [Ring R] [Ring S] [Ring T]

/-- Surjective decoding of a finite set of codes gives a finite semantic ring. -/
theorem Encoding.finiteRing (E : Encoding R C) : Finite R := by
  let _ : Finite C := E.finite_codes
  exact Finite.of_surjective E.decode E.surjective_decode

/-- A homomorphism implementation that respects decoding on every representative. -/
structure EncodedHom (E : Encoding R C) (F : Encoding S D) (f : R →+* S) where
  run : C → D
  decode_run (x : C) : F.decode (run x) = f (E.decode x)

/-- Encoded ring homomorphisms compose at the level of the actual code functions. -/
def EncodedHom.comp {E : Encoding R C} {F : Encoding S D} {J : Encoding T V}
    {f : R →+* S} {g : S →+* T} (outer : EncodedHom F J g) (inner : EncodedHom E F f) :
    EncodedHom E J (g.comp f) where
  run x := outer.run (inner.run x)
  decode_run x := by rw [outer.decode_run, inner.decode_run]; rfl

/-- Decide kernel membership with one encoded homomorphism call and one comparison. -/
def kernelMember {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) (x : C) : Bool :=
  F.equal (H.run x) F.zero

/-- The kernel test decides membership in the semantic kernel ideal. -/
theorem kernelMember_true_iff {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) (x : C) :
    kernelMember H x = true ↔ E.decode x ∈ RingHom.ker f := by
  rw [kernelMember, F.equal_spec, H.decode_run, F.decode_zero, RingHom.mem_ker]

/-- Compare two encoded images, allowing redundant output codes. -/
def imageEqual {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) (x y : C) : Bool :=
  F.equal (H.run x) (H.run y)

/-- Equal encoded images are precisely the congruence defined by the kernel ideal. -/
theorem imageEqual_true_iff {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) (x y : C) :
    imageEqual H x y = true ↔ E.decode x - E.decode y ∈ RingHom.ker f := by
  rw [imageEqual, F.equal_spec, H.decode_run, H.decode_run, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- The kernel congruence is preserved by both black-box arithmetic operations. -/
theorem imageEqual_arithmetic {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) {x x' y y' : C}
    (hx : imageEqual H x x' = true) (hy : imageEqual H y y' = true) :
    imageEqual H (E.add x y) (E.add x' y') = true ∧
      imageEqual H (E.mul x y) (E.mul x' y') = true := by
  simp only [imageEqual, F.equal_spec, H.decode_run] at hx hy ⊢
  simp [E.decode_add, E.decode_mul, hx, hy]

/-- A reversible binary query adds an answer while retaining both input codes. -/
def reversibleQuery [AddGroup A] (response : C → C → A) : (C × C × A) ≃ (C × C × A) where
  toFun p := (p.1, p.2.1, p.2.2 + response p.1 p.2.1)
  invFun p := (p.1, p.2.1, p.2.2 - response p.1 p.2.1)
  left_inv p := by rcases p with ⟨x, y, a⟩; simp
  right_inv p := by rcases p with ⟨x, y, a⟩; simp

/-- The reversible addition query writes the encoded sum to the answer register. -/
def additionQuery [AddGroup A] (E : Encoding R C) (tag : C → A) :
    (C × C × A) ≃ (C × C × A) :=
  reversibleQuery fun x y => tag (E.add x y)

/-- The reversible multiplication query writes the encoded product to the answer register. -/
def multiplicationQuery [AddGroup A] (E : Encoding R C) (tag : C → A) :
    (C × C × A) ≃ (C × C × A) :=
  reversibleQuery fun x y => tag (E.mul x y)

/-- One forward query on a zero register gives the response; one inverse clears it. -/
theorem reversibleQuery_zero_round_trip [AddGroup A] (response : C → C → A) (x y : C) :
    reversibleQuery response (x, y, 0) = (x, y, response x y) ∧
      (reversibleQuery response).symm (x, y, response x y) = (x, y, 0) := by
  simp [reversibleQuery]

/-- Count primitive additions and multiplications separately. -/
structure QueryCount where
  adds : ℕ
  muls : ℕ
  deriving DecidableEq

/-- Sequential evaluation adds componentwise query counts. -/
def QueryCount.plus (u v : QueryCount) : QueryCount :=
  ⟨u.adds + v.adds, u.muls + v.muls⟩

/-- Total calls when each forward addition or multiplication is paired with one inverse call. -/
def QueryCount.withInverses (count : QueryCount) : ℕ :=
  2 * (count.adds + count.muls)

/-- The semantic Horner value of a list of coefficients in increasing degree order. -/
def horner (x : R) : List R → R
  | [] => 0
  | a :: as => a + horner x as * x

/-- Interpret an increasing-degree coefficient list as a polynomial. -/
noncomputable def coefficientPolynomial : List R → Polynomial R
  | [] => 0
  | a :: as => Polynomial.C a + coefficientPolynomial as * Polynomial.X

/-- Horner evaluation computes the value of the corresponding polynomial. -/
theorem eval_coefficientPolynomial (x : R) (coefficients : List R) :
    (coefficientPolynomial coefficients).eval x = horner x coefficients := by
  induction coefficients with
  | nil => simp [coefficientPolynomial, horner]
  | cons a as ih =>
    simp [coefficientPolynomial, Polynomial.eval_mul_X, horner, ih]

/-- Evaluate the same Horner recursion using only encoded arithmetic, returning the ledger. -/
def evaluate (E : Encoding R C) (x : C) : List C → C × QueryCount
  | [] => (E.zero, ⟨0, 0⟩)
  | a :: as =>
    let tail := evaluate E x as
    (E.add a (E.mul tail.1 x), tail.2.plus ⟨1, 1⟩)

/-- Decoding the answer agrees with semantic polynomial evaluation. -/
theorem decode_evaluate (E : Encoding R C) (x : C) (coefficients : List C) :
    E.decode (evaluate E x coefficients).1 =
      horner (E.decode x) (coefficients.map E.decode) := by
  induction coefficients with
  | nil => exact E.decode_zero
  | cons a as ih => simp [evaluate, horner, E.decode_add, E.decode_mul, ih]

/-- Horner evaluation uses exactly one addition and one multiplication per coefficient. -/
theorem evaluate_count (E : Encoding R C) (x : C) (coefficients : List C) :
    (evaluate E x coefficients).2 = ⟨coefficients.length, coefficients.length⟩ := by
  induction coefficients with
  | nil => rfl
  | cons a as ih => simp [evaluate, QueryCount.plus, ih]

/-- Semantic Horner evaluation commutes with every ring homomorphism. -/
theorem map_horner (f : R →+* S) (x : R) (coefficients : List R) :
    f (horner x coefficients) = horner (f x) (coefficients.map f) := by
  induction coefficients with
  | nil => exact map_zero f
  | cons a as ih => simp [horner, ih]

/-- An encoded homomorphism transports Horner evaluation with the same arithmetic ledger. -/
theorem evaluate_hom {E : Encoding R C} {F : Encoding S D} {f : R →+* S}
    (H : EncodedHom E F f) (x : C) (coefficients : List C) :
    F.decode (evaluate F (H.run x) (coefficients.map H.run)).1 =
        f (E.decode (evaluate E x coefficients).1) ∧
      (evaluate F (H.run x) (coefficients.map H.run)).2 = (evaluate E x coefficients).2 := by
  constructor
  · rw [decode_evaluate, decode_evaluate, map_horner, H.decode_run]
    simp only [List.map_map, Function.comp_def, H.decode_run]
  · simp [evaluate_count]

/-- Compose two polynomial evaluations and add their ledgers. -/
def evaluateComp (E : Encoding R C) (x : C) (outer inner : List C) : C × QueryCount :=
  let first := evaluate E x inner
  let second := evaluate E first.1 outer
  (second.1, first.2.plus second.2)

/-- Sequential evaluation gives polynomial composition at exactly the sum of the two costs. -/
theorem evaluateComp_spec (E : Encoding R C) (x : C) (outer inner : List C) :
    E.decode (evaluateComp E x outer inner).1 =
        horner (horner (E.decode x) (inner.map E.decode)) (outer.map E.decode) ∧
      (evaluateComp E x outer inner).2 =
        ⟨inner.length + outer.length, inner.length + outer.length⟩ := by
  simp [evaluateComp, decode_evaluate, evaluate_count, QueryCount.plus]

/-- Counting forward and inverse calls for the composed ledger costs four per coefficient. -/
theorem evaluateComp_with_inverses (E : Encoding R C) (x : C) (outer inner : List C) :
    (evaluateComp E x outer inner).2.withInverses = 4 * (inner.length + outer.length) := by
  rw [(evaluateComp_spec E x outer inner).2]
  simp only [QueryCount.withInverses]
  omega

end Qatlib.Concepts.AlgebraicOracle.BlackBoxRingHom
