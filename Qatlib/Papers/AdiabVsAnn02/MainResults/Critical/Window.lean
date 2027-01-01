/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quartic test with exact central differences on an integer window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

/-- Signed distance from the chosen center in units of the window radius. -/
def rel (j L i : ℕ) := ((i:ℝ)-j)/L

/-- The positive trial polynomial inside the window, vanishing on its two endpoints. -/
def bump (u : ℝ) := (1-u^2)^2

/-- Even part of the central difference after extracting two powers of the mesh. -/
def evenPart (u h : ℝ) := 2-6*u^2-h^2

/-- Odd part of the central difference after extracting one power of the mesh. -/
def oddPart (u h : ℝ) := -4*u*(1-u^2)+4*u*h^2

/-- Exact polynomial identity for two arbitrary directed coefficients. -/
theorem bump_identity (a b u h : ℝ) :
    a*(bump u-bump (u-h))+b*(bump u-bump (u+h)) =
      (a+b)*h^2*evenPart u h+(a-b)*h*oddPart u h := by
  unfold bump evenPart oddPart;ring

variable {L : ℕ}

/-- Relative coordinate of an interior point of the window. -/
theorem rel_range (hL : 0 < L) (hl : L ≤ j) (hi : i ∈ Set.Ioo (j-L) (j+L)) :
    rel j L i ∈ Set.Ioo (-1:ℝ) 1 := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have ha : (j:ℝ)-L < i := by
    rw [← Nat.cast_sub hl]
    exact_mod_cast hi.1
  have hb : (i:ℝ) < (j:ℝ)+L := by exact_mod_cast hi.2
  rw [rel,Set.mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [ha,hb]

/-- A physical interior point satisfying the local quartic comparison. -/
theorem Band.window (h : Band n s X) (hL : 0 < L) (hl : L ≤ j) (hr : j+L ≤ n) :
    ∃ b i, i ∈ Set.Ioo (j-L) (j+L) ∧
      (energy n s X-site n i s b)*bump (rel j L i) ≤
        (leftHop n i s b+rightHop n i s b)*(1/L:ℝ)^2*evenPart (rel j L i) (1/L)+
        (leftHop n i s b-rightHop n i s b)*(1/L:ℝ)*oddPart (rel j L i) (1/L) := by
  let f (i : ℕ) := bump (rel j L i)
  have hp : (L:ℝ) ≠ 0 := by positivity
  have ha : rel j L (j-L) = -1 := by
    rw [rel,Nat.cast_sub hl,div_eq_iff hp];ring
  have hb : rel j L (j+L) = 1 := by
    rw [rel,Nat.cast_add,div_eq_iff hp];ring
  have ha' : f (j-L) = 0 := by unfold f;rw [ha];norm_num [bump]
  have hb' : f (j+L) = 0 := by unfold f;rw [hb];norm_num [bump]
  have hj : 0 < f j := by simp [f,bump,rel]
  obtain ⟨b,i,hi,hc⟩ := h.touch ha' hb' (show j ∈ Set.Icc (j-L) (j+L) from
    ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩) hj
  refine ⟨b,i,hi,?_⟩
  have he := h.contact (hi.2.le.trans hr) hc
  have he' : rel j L (i-1) = rel j L i-1/L := by
    have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hi.1))
    rw [rel,rel,Nat.cast_sub hi',Nat.cast_one]
    ring
  have he'' : rel j L (i+1) = rel j L i+1/L := by
    rw [rel,rel,Nat.cast_add,Nat.cast_one]
    ring
  unfold f at he
  rw [he',he'',bump_identity] at he
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
