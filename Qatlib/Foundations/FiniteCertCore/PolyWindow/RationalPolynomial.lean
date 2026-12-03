/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat.Basic

/-!
# Integer polynomial arithmetic on rational intervals

Coefficients are stored in ascending powers. Linear multiplication shifts and adds a coefficient
list, and interval integration evaluates the monomial antiderivative using exact rational arithmetic.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCertCore.PolyWindow

/-- Multiply a polynomial in ascending order by a linear factor a + b x. -/
def mulLinear (a b : Int) : List Int → List Int
  | [] => []
  | c :: cs => a * c :: addShift (b * c) cs
where
  addShift (carry : Int) : List Int → List Int
    | [] => [carry]
    | c :: cs => (a * c + carry) :: addShift (b * c) cs

/-- Polynomial integration between two rational endpoints by its monomial antiderivative. -/
def windowIntegral (a b : Rat) : Nat → List Int → Rat
  | _, [] => 0
  | n, c :: cs =>
    (Rat.ofInt c) * (b ^ (n + 1) - a ^ (n + 1)) / (Rat.ofInt (Int.ofNat (n + 1))) +
      windowIntegral a b (n + 1) cs

end Qatlib.Foundations.FiniteCertCore.PolyWindow
