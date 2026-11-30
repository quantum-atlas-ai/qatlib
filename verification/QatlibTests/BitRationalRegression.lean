/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Bindings

@[expose] public section


/-!
# Regression Checks for Binomial Bit Rational Arithmetic

Checks the binomial bit-rational arithmetic: multiplication and division-with-remainder return the correct values with the stated widths, columns, and gate counts, rational operations compute through the erased interface, and redundant leading zero bits are charged their real full-adder work.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace QatlibTests.BitRationalRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram

-- Literal unbounded contracts, including the actual selected Boolean gate
-- schedule and the widths of the returned normalized rational fields.
example (xs ys : List Bool) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1 = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs * Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1.length ≤ 2*xs.length+ys.length ∧
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).2 = 5*xs.length^2+6*xs.length*ys.length :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul xs ys

example (ds xs : List Bool) (hd : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds) :
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod ds xs
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.quotient = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs / Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds ∧
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.remainder = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs % Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ds ∧
      r.quotient.length = xs.length ∧ r.remainder.length ≤ xs.length+ds.length ∧
      r.columns = xs.length ∧ r.gates ≤ 11*xs.length*(xs.length+ds.length) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod ds xs hd

example (a b : ℚ) :
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits a b
    r.1 = a*b ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.1).size ≤ H ∧ r.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap H :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits a b

example (a b : ℚ) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratAdd a b = a+b ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratMul a b = a*b ∧
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratSub a b = a-b ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratDiv a b = a/b :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratAdd_value a b, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratMul_value a b,
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratSub_value a b, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratDiv_value a b⟩

-- Redundant high zero bits retain their real full-adder work; there is no
-- free canonicalization of these lists before multiplication or division.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul [true,false,true,false] [false,true,false]).1 = 10 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul [true,false,true,false] [false,true,false]).2 = 152 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul (5 : ℕ).bits (2 : ℕ).bits).2 = 81 := by
  decide +kernel
example :
    let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod [true,true,false] [true,false,true,true,false]
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.quotient = 4 ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.remainder = 1 ∧ r.columns = 5 := by
  decide +kernel

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (12 : ℕ).bits (18 : ℕ).bits).bits = 6 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduced 12 18 (by decide)).num = 2 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduced 12 18 (by decide)).den = 3 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduced 0 17 (by decide)).num = 0 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduced 0 17 (by decide)).den = 1 := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.signed (-12) 18).num = -2 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.signed (-12) 18).den = 3 := by
  decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.signed (-12) 0 = 0 := by decide +kernel

-- Same-sign and opposite-sign branches, exact cancellation, and the total
-- rational zero-divisor convention are all actual executions of the bit code.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratMul (-3/4) (-8/9) = (2/3 : ℚ) := by decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratSub (-2/3) (4/9) = (-10/9 : ℚ) := by decide +kernel
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratDiv (5/7) 0 = 0 := by decide +kernel
example :
    let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratAdd (11/18) (-11/18)
    q.num = 0 ∧ q.den = 1 := by decide +kernel
example :
    let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits (-3/4) (-8/9)
    q.1.num = 2 ∧ q.1.den = 3 ∧ 0 < q.2 := by decide +kernel

-- The full driver now consumes the concrete original bit ports. No primitive
-- refinement equations, expected output or transcript are assumptions here.
example {k r : ℕ} (v : Vector Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar r) (A : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar r) k)
    (D : ℕ) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver v A D).value = Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel v A D ∧
      (∀ s : Fin (D+1), Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode ((Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel v A D)[s]) = Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.tail A v D s) ∧
      (∀ s : Fin (D+1), Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.decode ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver v A D).value[s]) = Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.tail A v D s) :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver_value v A D, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.value_driver_decode v A D, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver_decode v A D⟩

private def v : Vector Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 2 := ⟨#[1, ⟨0,1⟩],rfl⟩
private def A0 : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 2 := ⟨#[⟨#[1,⟨0,1⟩],rfl⟩,⟨#[0,0],rfl⟩],rfl⟩
private def A1 : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 2 := ⟨#[⟨#[0,0],rfl⟩,⟨#[1,1],rfl⟩],rfl⟩
private def A : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 2) 2 := ⟨#[A0,A1],rfl⟩
private def view {n r : ℕ} (out : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar r) n) :
    List (List (List (ℚ × ℚ))) :=
  out.toList.map (fun t => t.toList.map (fun row => row.toList.map (fun z => (z.re,z.im))))

-- Full non-real, noncommuting three-step fixture, with all actual bit-code
-- output entries fixed independently rather than only compared to one another.
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel v A 3) =
    [[[(3,0),(0,-1)],[(0,1),(5,0)]],
     [[(2,0),(0,0)],[(0,0),(4,0)]],
     [[(2,0),(0,0)],[(0,0),(2,0)]],
     [[(0,0),(0,0)],[(0,0),(0,0)]]] := by
  decide +kernel

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver v A 3).value = Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel v A 3 :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver_value v A 3

private def oneV : Vector Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 1 := ⟨#[1],rfl⟩
private def oneA : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 1 := ⟨#[⟨#[1],rfl⟩],rfl⟩
private def twiceA : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 1) 2 := ⟨#[oneA,oneA],rfl⟩
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel oneV twiceA 2)[0][0][0] = 3 := by
  decide +kernel
-- GateRun reports only its selected Boolean schedule, never a fabricated
-- zero allocation field or the unrelated demonstration tariff 574.
example : 0 < (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver oneV twiceA 2).scheduledGates := by
  simp only [gateDriver, Metered.driver, Metered.retain]
  apply Nat.add_pos_left
  decide +kernel

private def emptyV : Vector Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 0 := ⟨#[],rfl⟩
private def emptyA : Vector (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Table Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Scalar 0) 0 := ⟨#[],rfl⟩
example : view (Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Plain.driver Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel emptyV emptyA 2) = [[],[],[]] := by
  decide +kernel
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver emptyV emptyA 2).scheduledGates = 0 := by
  decide +kernel

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratMul_value
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.ratAdd_value
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.valueKernel_eq_algebra
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.value_driver_decode
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.gateDriver_decode
end QatlibTests.BitRationalRegression
