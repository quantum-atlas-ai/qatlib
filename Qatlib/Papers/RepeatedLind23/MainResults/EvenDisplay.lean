/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SourceModel

@[expose] public section

/-!
# The coefficient printed in Eq. (56)

For the free qubit with identical labels, the maximum has a constant
integrand. At order two the displayed quantity decreases to zero along
a family with increasing bath count and improving precision.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator


/-- The label-dependent expression inside the maximum, with all common
factors in Eq. (56) included. -/
def evenDisplay (k l m ν : ℕ) (α₀ αI ω t ε : ℝ) :=
  (l : ℝ) * suzukiStages k * (m : ℝ) ^ (1 / (2 * (k : ℝ))) *
    (((α₀ / m + ω) ^ (1 + 1 / (2 * (k : ℝ))) *
      t ^ (1 + 1 / (2 * (k : ℝ))) * (ν : ℝ) ^ (1 / (2 * (k : ℝ))) +
      αI * t ^ (1/2 + 1 / (4 * (k : ℝ))) * (ν : ℝ) ^ (1/2 + 3 / (4 * (k : ℝ)))) /
      ε ^ (1 / (2 * (k : ℝ))))

/-- Number of labels in the free-qubit family. -/
def labels (d : ℕ) := d ^ 4

/-- Number of passes used to meet precision `1/d`. -/
def passes (d : ℕ) := 1600 * d ^ 5

theorem even_display_free {d : ℕ} (hd : 0 < d) (t : ℝ) :
    evenDisplay 1 3 (labels d) (passes d) 1 0 0 t (1/d) =
    240 * t ^ (1 + 1 / 2 : ℝ) / d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have h : Real.sqrt ((1600 : ℝ) * d ^ 5) / Real.sqrt (1 / (d : ℝ)) =
      40 * (d : ℝ)^3 := by
    rw [← Real.sqrt_div (by positivity), show (1600 : ℝ)*d^5/(1/(d:ℝ)) =
      (40 * (d : ℝ)^3)^2 by field_simp; ring, Real.sqrt_sq (by positivity)]
  have hs : Real.sqrt ((d : ℝ)^4) = (d : ℝ)^2 := by
    rw [show (d : ℝ)^4 = ((d:ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity)]
  simp only [evenDisplay, labels, passes, suzukiStages, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, add_zero, zero_mul]
  rw [Real.rpow_add (by positivity : 0 < 1 / (d : ℝ)^4), Real.rpow_one,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num), Real.sqrt_one, hs, mul_div_assoc, h]
  field_simp
  ring

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
