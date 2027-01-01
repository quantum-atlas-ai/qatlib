/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Combination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Gram tests for integer trial lists
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}
variable {v w : List ℤ}

/-- Integer Gram entry in factorial coordinates. -/
def gram (m : ℕ) (v w : List ℤ) :=
  tally (fun j => (j.factorial:ℤ)*read v j*read w j) m

/-- The raw trial in orthonormal number coordinates. -/
def raw (v : List ℤ) := amplitude (embed (data v))

/-- Normalized integer trial. A zero spare column may be supplied for the
first level, where the corresponding modal coefficient is forced to vanish. -/
def trial (m : ℕ) (v : List ℤ) := (√(gram m v v:ℝ))⁻¹ • raw v

/-- Conditions making the two lists an admissible orthogonal input pair. -/
def Pair (q : Bool) (m : ℕ) (v w : List ℤ) :=
  v.length ≤ m ∧ w.length ≤ m ∧ 0 < gram m v v ∧
    (q = true → 0 < gram m w w) ∧ gram m v w = 0

instance (q : Bool) (m : ℕ) (v w : List ℤ) : Decidable (Pair q m v w) := by
  unfold Pair;infer_instance

/-- Integer Gram computation agrees with the exact inner product. -/
theorem gram_eq (m : ℕ) (v w : List ℤ) :
    (gram m v w:ℝ) = ∑ i ∈ range m, raw v i*raw w i := by
  rw [gram,tally_cast]
  refine sum_congr rfl fun j _ => ?_
  simp only [raw,amplitude,embed,data_succ]
  rw [mul_mul_mul_comm (√(fac j)),mul_self_sqrt (fac_pos j).le,fac]
  push_cast
  ring

/-- A normalized trial remains supported on the certified modes. -/
theorem trial_short (h : v.length ≤ m) : Short m (trial m v) := by
  intro i hi
  rw [trial,Pi.smul_apply,raw,data_short h i hi,smul_zero]

/-- Squared norm of a raw combined trial expressed using integer Gram entries. -/
theorem raw_norm (m : ℕ) (v w : List ℤ) (x y : ℝ) :
    normSq m (x • raw v+y • raw w) =
      x^2*(gram m v v:ℝ)+y^2*(gram m w w:ℝ)+2*x*y*(gram m v w:ℝ) := by
  rw [gram_eq,gram_eq,gram_eq,normSq,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem normalized_term {k : ℤ} (hk : 0 < k) (x : ℝ) :
    (x*(√(k:ℝ))⁻¹)^2*(k:ℝ) = x^2 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [mul_pow,inv_pow,sq_sqrt hp.le,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

/-- Every mode selected at the requested level has exactly unit squared norm. -/
theorem Pair.unit (h : Pair q m v w) (hm : Mode q x y) :
    normSq m (x • trial m v+y • trial m w) = 1 := by
  rw [trial,trial,smul_smul,smul_smul,raw_norm,h.2.2.2.2,Int.cast_zero,mul_zero,add_zero,
    normalized_term h.2.2.1]
  cases q with
  | true => rw [normalized_term (h.2.2.2.1 rfl),hm.1]
  | false =>
    have hz := hm.2 rfl
    simpa [hz] using hm.1

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
