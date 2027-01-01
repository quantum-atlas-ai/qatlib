/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.IntegerTest

@[expose] public section

/-!
# A sound integer certificate of infeasibility for the ordered-search SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

open Qatlib.Papers.OrderedSearch06.SdpForm
open Finset

/-- Check both residuals and the sign of the final integer numerator.
The term in degree six is the allowance for all rounding errors. -/
def rejects (B D n k e w₁ p₁ w₂ p₂ w₃ p₃ : ℕ) : Bool :=
  let a := readMoment B D w₁ p₁
  let b := readMoment B D w₂ p₂
  let c := readMoment B D w₃ p₃
  let w := w₁+w₂+w₃
  balanced n k e a b c (n-1) &&
    decide ((n:ℤ)*D*w + weighted n a (n-1) + 2*(n:ℤ)^4*e + 2*(n:ℤ)^6*w < 0)

variable {B D n k e w₁ w₂ w₃ p₁ p₂ p₃ : ℕ}

/-- Digit extraction recovers the exact integer bias used in the test. -/
theorem read_bias [NeZero n] (hd : (n+1)^2 ≤ D) {r : Samples} (hv : valid D r)
    (hb : 4*D*mass r < B) :
    weighted n (readMoment B D (mass r) (total B D n r)) (n-1) =
      biasSum n (fun j => moment D j r) := by
  rw [weighted_eq,biasSum,biasSum]
  exact sum_congr rfl fun j hj => by rw [decode hd hv hb (mem_Ico.mp hj).2]

/-- No feasible SDP can satisfy the certified strict inequality.
Both the coordinate range and the sufficient spacing of all integer
digits are required independently of the inequality calculation. -/
theorem impossible [NeZero n] (hk : k = 3 ∨ k = 4) (hd : (n+1)^2 ≤ D)
    (h₁ : Encoded B D n w₁ p₁) (h₂ : Encoded B D n w₂ p₂) (h₃ : Encoded B D n w₃ p₃)
    (hb₁ : 4*D*w₁ < B) (hb₂ : 4*D*w₂ < B) (hb₃ : 4*D*w₃ < B)
    (ht : rejects B D n k e w₁ p₁ w₂ p₂ w₃ p₃) : ¬ PaperSDP n k := by
  rintro ⟨A,h⟩
  obtain ⟨r,hr,rfl,rfl⟩ := h₁
  obtain ⟨s,hs,rfl,rfl⟩ := h₂
  obtain ⟨u,hu,rfl,rfl⟩ := h₃
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hl := balanced_ok ht.1
  have hp := ht.2
  rw [read_bias hd hr hb₁] at hp
  apply (not_lt_of_ge (necessary h hk ((show 0 < (n+1)^2 by positivity).trans_le hd)
    hr hs hu (e := e) ?_)) hp
  intro j hj
  have hx := hl j hj
  have hj₁ := (mem_Ico.mp hj).2
  have hj₂ := (mem_Ico.mp (mirror hj)).2
  dsimp only at hx
  rw [decode hd hr hb₁ hj₁,decode hd hs hb₂ hj₁,decode hd hu hb₃ hj₁,
    decode hd hr hb₁ hj₂,decode hd hs hb₂ hj₂,decode hd hu hb₃ hj₂] at hx
  exact hx

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
