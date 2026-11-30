/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse

@[expose] public section


/-!
# Regression Checks for the Signed Natural Machine

Consumes the signed natural-number machine interface at its raw level: the product sums and the total inverse of the executed arithmetic are restated exactly, and the paid fraction-inverse fixtures run through the actual machine.
-/

set_option autoImplicit false
namespace QatlibTests.SignedNatMachineIntakeRegression
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM Turing
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine

/-  The fixed machine precedes all inputs; input parsing, the two products, and the output encoding are all charged within the same run. -/
/-- The exact `sum_products_raw` invariant under the original hypotheses and resource conventions. -/
theorem sum_products_raw :
    ∃ (q c : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))), 0<c ∧ ∀ a b d e : ℕ,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b d e) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (a*b+d*e))
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b d e).length)^3)
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b d e).length)^3) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.raw_sum_products

/-  The output retains the two genuine natural-number fields and does not treat the cancelled integer as a paid encoding. -/
/-- The exact `signed_product_raw` invariant under the original hypotheses and resource conventions. -/
theorem signed_product_raw :
    ∃ (q c : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))), 0<c ∧ ∀ a b d e : ℕ,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b d e) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output a b d e)
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b d e).length)^3)
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b d e).length)^3) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.raw_product

/-  Zero detection is performed by the machine itself; it is not a zero flag supplied by the caller. -/
/-- The exact `total_inverse_raw` invariant under the original hypotheses and resource conventions. -/
theorem total_inverse_raw :
    ∃ (q c : ℕ) (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))), 0<c ∧ ∀ p n r s : ℕ,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output p n r s)
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length)^2)
        (c*(1+(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input p n r s).length)^2) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.raw_inverse

example (r s : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 7 7 r s = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec := by
  simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output 3 1 0 2 =
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 0 ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 2 ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 3 ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 1)) := by
  simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value (32,32) = 0 ∧
    ¬Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound 0 (32,32) := by
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.Bound]
example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y) =
      Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value x * Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value y :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value_mul x y
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x) = (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)⁻¹ :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_inv x
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (⟨(3,1),(0,2),by decide⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) = -1 := by
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv x) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv_bound hx

end QatlibTests.SignedNatMachineIntakeRegression
