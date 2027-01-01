/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Signed
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rayleigh comparison at any chosen physical bond
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- At a simple ground eigenvalue every minimizing vector gives the same
distribution in the weight basis. -/
theorem same_square (hn : 3 ≤ n) (hq : 3 ≤ q) (hs : s ≤ 1)
    {v w : Fin (n+1) → ℝ} (hv : Ground (symH q n s) v) (hw : Ground (symH q n s) w) (i) :
    (v i)^2 = (w i)^2 := by
  obtain ⟨u,_,_,he,_⟩ := rigid (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega)
    (symmetric_positive_at hq hn hs)
  exact (he v hv i).symm.trans (he w hw i)

/-- The exact gap times the squared product at any two sites straddling the
edge is controlled by twice the flux there. The sites need not carry equal mass. -/
theorem Mode.edge_upper (h : Mode q n s x) (hi : i ≤ k) (hj : k < j) (hj' : j ≤ n) :
    symGapAt q n s*(x i*x j)^2 ≤ 2*flux n s x k := by
  have hn := h.1
  have hk := hj.trans_le hj'
  let b : Fin n := ⟨k,hk⟩
  let a : Fin (n+1) := ⟨i,by omega⟩
  let c : Fin (n+1) := ⟨j,by omega⟩
  have hg := symmetric_positive_at h.2.1 (by omega : 3 ≤ n) h.time.2.le
  obtain ⟨v,hv,_,hp⟩ := separated (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega)
  have he (r : Fin (n+1)) : (v r)^2 = (x r.val)^2 :=
    same_square (by omega) h.2.1 h.time.2.le hv h.ground r
  have h₁ := signed_deficit v hv.1 k a c hi hj
  rw [mul_pow,he,he,← mul_pow] at h₁
  have h₂ : mean v (symH q n s)+symGapAt q n s*(1-(v ⬝ᵥ signed k v)^2) ≤
      mean (signed k v) (symH q n s) := hp _ (by simp only [signed_sq,hv.1])
  have h₃ : v b.castSucc*v b.succ ≤ x k*x (k+1) := by
    apply (le_abs_self _).trans
    apply le_of_sq_le_sq _ (mul_pos (h.pos hk.le) (h.pos hk)).le
    rw [sq_abs,mul_pow,mul_pow,he,he]
    exact le_rfl
  have h₄ := mul_le_mul_of_nonneg_left h₃ (edge_scale h.1 h.time.2 hk).1.le
  have h₅ := signed_difference q s v b
  change 2*(x i*x j)^2 ≤ _ at h₁
  change mean (signed k v) _-mean v _ = 4*hopping n k s*(v b.castSucc*v b.succ) at h₅
  unfold flux
  linarith only [h₂,h₄,h₅,mul_le_mul_of_nonneg_left h₁ hg.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
