/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The regression coefficient is uniquely determined by the minimum of the actual loss

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

/-- No distinct triple of parameters is as good as the given one. -/
def Optimal (q : ℕ) (ns : List ℕ) (a p c : ℝ) :=
  ∀ x y z, loss q x y z ns ≤ loss q a p c ns → x = a ∧ y = p ∧ z = c

/-- In particular this is a global minimum over all three real parameters. -/
theorem Optimal.le {ns : List ℕ} (h : Optimal q ns a p c) (x y z : ℝ) :
    loss q a p c ns ≤ loss q x y z ns := by
  by_contra! he
  obtain ⟨rfl,rfl,rfl⟩ := h _ _ _ he.le
  exact (lt_irrefl _ he)

private theorem force_zero {m : Moments} (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det)
    (h : m.Solves a p c) (he : m.poly x y z ≤ m.poly a p c) : m.Solves x y z := by
  obtain ⟨ha,hp,hc⟩ := h
  have hz := m.squares a p c
  simp only [ha,hp,hc,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hz
  have hs := m.squares x y z
  have hh : m.det*m.varX*m.first x y z^2+m.det*m.second y z^2+(m.det*z-m.num)^2 ≤ 0 := by
    rw [← hs,← hz]
    have ht := mul_le_mul_of_nonneg_left he (mul_pos (mul_pos hd hv) hn).le
    linarith only [ht]
  have h₁ := mul_nonneg (mul_pos hd hv).le (sq_nonneg (m.first x y z))
  have h₂ := mul_nonneg hd.le (sq_nonneg (m.second y z))
  have h₃ := sq_nonneg (m.det*z-m.num)
  have e₁ := le_antisymm (by linarith only [hh,h₂,h₃]) h₁
  have e₂ := le_antisymm (by linarith only [hh,h₁,h₃]) h₂
  have e₃ := le_antisymm (by linarith only [hh,h₁,h₂]) h₃
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp e₁).resolve_left (mul_pos hd hv).ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e₂).resolve_left hd.ne'),sq_eq_zero_iff.mp e₃⟩

private theorem triangular {m : Moments} (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det)
    (h : m.Solves a p c) (hg : m.Solves x y z) : x = a ∧ y = p ∧ z = c := by
  obtain ⟨ha,hp,hc⟩ := h
  obtain ⟨hx,hy,hz⟩ := hg
  have h₁ := mul_left_cancel₀ hd.ne' (show m.det*z = m.det*c by linarith only [hc,hz])
  subst z
  unfold Moments.second at hp hy
  have h₂ := mul_left_cancel₀ hv.ne' (show m.varX*y = m.varX*p by linarith only [hp,hy])
  subst y
  unfold Moments.first at ha hx
  exact ⟨mul_left_cancel₀ hn.ne' (by linarith only [ha,hx]),rfl,rfl⟩

/-- Solve any regression with the specified abscissae and a response
represented by the same centered moment expansion. -/
theorem minimize {m : Moments} (F : ℝ → ℝ → ℝ → ℝ)
    (hs : ∀ a p c, (precision:ℝ)^2*(F a p c-F 0 0 0) =
      m.poly (intercept a p c) (slope p c) c)
    (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det) :
    ∃ a p : ℝ, ∀ x y z, F x y z ≤ F a p (m.num/m.det) → x = a ∧ y = p ∧ z = m.num/m.det := by
  obtain ⟨u,v,h⟩ := m.solve hn hv hd
  let c := m.num/m.det
  let p := v+79*c
  let a := (u-shift*p+80*precision*c)/precision
  have ha : intercept a p c = u := by
    rw [intercept,show (precision:ℝ)*a = u-shift*p+80*precision*c from
      mul_div_cancel₀ _ precision_pos.ne']
    ring
  have hp : slope p c = v := by unfold slope p; ring
  refine ⟨a,p,?_⟩
  intro x y z he
  have ht := mul_le_mul_of_nonneg_left (sub_le_sub_right he (F 0 0 0))
    (sq_nonneg (precision:ℝ))
  have hi : m.poly (intercept x y z) (slope y z) z ≤ m.poly u v c := by
    rw [← hs,← ha,← hp,← hs]
    exact ht
  obtain ⟨hx,hy,hz⟩ := triangular hn hv hd h (force_zero hn hv hd h hi)
  change z = c at hz
  subst z
  have h₁ : y = p := by unfold slope at hy hp; linarith only [hy,hp]
  subst y
  unfold intercept at hx ha
  have h₂ := mul_left_cancel₀ precision_pos.ne' (show (precision:ℝ)*x = precision*a by
    linarith only [hx,ha])
  exact ⟨h₂,rfl,rfl⟩

/-- Diagonalization applies to the unscaled loss with the original sign of c. -/
theorem unique_fit {ns : List ℕ} {m : Moments} (hm : m = moments q ns)
    (hn : 0 < m.count) (hv : 0 < m.varX) (hd : 0 < m.det) :
    ∃ a p : ℝ, Optimal q ns a p (m.num/m.det) := by
  subst m
  exact minimize (fun a p c => loss q a p c ns) (fun a p c => loss_difference q a p c ns)
    hn hv hd

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
