/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Gram
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From three exact integer trial scores to a spectral upper bound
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

/-- Signed test on the three values of a symmetric two-dimensional form. -/
def safe (a b c : ℤ) := a ≤ 0 ∧ b ≤ 0 ∧ (c-a-b)^2 ≤ 4*a*b

instance (a b c : ℤ) : Decidable (safe a b c) := by unfold safe;infer_instance

/-- The integer upper computation evaluates the two trials and their sum. -/
def Digits.pairTest (P : Digits) (E : ℤ) (m : ℕ) (v w : List ℤ) :=
  safe (P.test E m (data v)) (P.test E m (data w)) (P.test E m (data v+data w))

instance (P : Digits) (E : ℤ) (m : ℕ) (v w : List ℤ) :
    Decidable (P.pairTest E m v w) := by unfold Digits.pairTest;infer_instance

/-- Padded vectors remain padded after taking a real combination. -/
theorem Padded.combo (hf : Padded f) (hg : Padded g) (x y : ℝ) :
    Padded (x • f+y • g) := by simp [Padded,hf.1,hf.2,hg.1,hg.2]

/-- Three signed integer inequalities control the entire real span. -/
theorem Digits.span (h : P.pairTest E₀ m v w) (x y : ℝ) :
    P.sheet.hi m (x • raw v+y • raw w) ≤
      real E₀*normSq m (x • raw v+y • raw w) := by
  obtain ⟨ha,hb,hc⟩ := h
  rw [raw,raw,← amplitude_linear,← upper_iff _ _ _ ((padded_data v).combo (padded_data w) x y),
    Digits.combine]
  have he : embed (data v+data w) = embed (data v)+embed (data w) := by
    funext i
    simp only [embed,Pi.add_apply,Int.cast_add]
  rw [← he,← test_eq,← test_eq,← test_eq]
  exact combine_nonpos (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) x y

/-- A pair of signed integer lists yields the claimed exact upper trial family. -/
theorem Digits.trial (h : P.pairTest E₀ m v w) (hp : Pair q m v w) :
    P.sheet.Trial m q (NumberData.trial m v) (NumberData.trial m w) (real E₀) := by
  refine ⟨trial_short hp.1,trial_short hp.2.1,?_⟩
  intro x y hm
  have hv := hp.unit hm
  refine ⟨hv,?_⟩
  rw [NumberData.trial,NumberData.trial,smul_smul,smul_smul] at hv ⊢
  exact (Digits.span h _ _).trans_eq (by rw [hv,mul_one])

/-- The exact scalar bound from a complete integer upper certificate. -/
theorem Digits.ceiling (ha : P.upper A₀) (hp : Pair q m v w) (ht : P.pairTest E₀ m v w) :
    energy q (real A₀) ≤ real E₀ :=
  (Digits.trial ht hp).upper (valid ha.1).width (above ha)

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
