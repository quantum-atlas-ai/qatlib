/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Tables
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeBound
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Work and storage of the signed-hypergraph message algorithm

The arithmetic model counts a packed path XOR and a scalar lookup
in constant work. Powering is charged by binary digits. The bound
O(p 4^(p q)) of Theorem 2 is for fixed q and D. The dependence on
both is kept explicit below.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan

open Definitions Message.Loops
variable {p : ℕ} (k : ℕ) (β γ : Fin p → ℝ) (D : ℕ)

/-- Read the central spin product and accumulate the sine sum. -/
def finalCell (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ)
    (v : Bits p → ℂ) (b : Paths p (k+1)) :=
  let t := pack F v (k+1) b
  ((U t.1.1).2 * ((spin (t.1.1 (Message.middle p)) : ℂ) * t.1.2),t.2+4)

/-- Finite iteration including preprocessing and the final scale. -/
def evaluate :=
  let s := setup β γ D
  let t := passes k D s.1.1 s.1.2 p
  let w := fold (k+1) (finalCell k s.1.1 s.1.2 t.get.1)
  (Complex.I * (Real.sqrt ((D:ℝ) / (2*((k:ℝ)+1))) : ℂ) * w.1,s.2+t.work+w.2+1)

/-- Total cost of the actual tuple scans. -/
def total (p D : ℕ) :=
  (2*4^p*(2*p+2) + 2*4^p*(2*p+3)) + (2*4^p + p*passWork k p D) +
    work p (3*(k+1)+4) (k+1) + 1

/-- Value and counter of the same run, Eqs. (8.7)–(8.8). -/
theorem evaluate_spec :
    evaluate k β γ D = (finiteValue k β γ D,total k p D) := by
  let v := message k β γ D p
  have h := fold_spec (k+1) (3*(k+1)+4)
    (finalCell k (f β) (lookup γ D) v)
    (fun b => (Real.sin (phase γ b / Real.sqrt D) : ℂ) *
      ((product b (Message.middle p) : ℂ) * weight β v b)) (fun b => by
        obtain ⟨hs,hw,hc⟩ := pack_spec β v (k+1) b
        simp only [finalCell,sine_lookup,hs,hw,hc])
  have hw : (passes k D (f β) (lookup γ D) p).work =
      2*4^p + p * passWork k p D := congrArg Prod.snd (passes_spec k β γ D p)
  unfold v at h
  simp only [evaluate,setup_spec,passes_spec,h,hw,total,finiteValue]

private theorem estimate (hp : 0 < p) :
    total k p D ≤ (6*k+24)*p*(2*4^p)^(k+1) + 2*p*digits D*(2*4^p) := by
  let B := 2*4^p
  have h₁ : B ≤ B^(k+1) := by
    simpa using Nat.pow_le_pow_right (show 0 < B by unfold B; positivity)
      (show 1 ≤ k+1 by omega)
  have h₂ := Nat.mul_le_mul_left (p*B) (work_bound (p := p) k (3*k+3))
  have h₃ := work_bound (p := p) (k+1) (3*(k+1)+4)
  change B*(2*p+2) + B*(2*p+3) + (B + p*(B*(work p (3*k+3) k + 2*digits D+1))) +
    work p (3*(k+1)+4) (k+1) + 1 ≤ (6*k+24)*p*B^(k+1) + 2*p*digits D*B
  change p*B*(work p (3*k+3) k + 2) ≤ p*B*(B^k*(3*k+3+2)) at h₂
  change work p (3*(k+1)+4) (k+1) + 2 ≤ B^(k+1)*(3*(k+1)+4+2) at h₃
  have h₄ := Nat.mul_le_mul_left (4*p) h₁
  have h₅ := Nat.le_mul_of_pos_left (B^(k+1)) hp
  have h₆ := Nat.mul_le_mul_left k h₅
  rw [pow_succ] at h₁ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (p*B)]

/-- Resource estimate with arity and degree shown. In addition to
the persistent table cells, the tuple scan needs one path address
and one scalar accumulator per nesting level. -/
theorem evaluate_bound (hp : 0 < p) :
    (evaluate k β γ D).1 = finiteValue k β γ D ∧
    (evaluate k β γ D).2 ≤ (6*k+24) * 2^(k+1) * p * 4^(p*(k+1)) +
      4*p*digits D*4^p ∧
    Fintype.card (DegreeAddress p) = 10 * 4^p := by
  rw [evaluate_spec]
  refine ⟨rfl,(estimate k D hp).trans ?_,degree_capacity p⟩
  rw [mul_pow,pow_mul]
  exact le_of_eq (by ring)

/-- Exactly q site labels occur in each fully expanded sum, so the
finite-arity constant includes 2^q. -/
theorem visits (p : ℕ) :
    Fintype.card (Paths p (k+1)) = 2^(k+1) * 4^(p*(k+1)) := by
  rw [show Fintype.card (Paths p (k+1)) = Fintype.card (Bits p)^(k+1) from
    by unfold Paths;rw [Fintype.card_fun,Fintype.card_fin],Message.count,mul_pow,pow_mul]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan
