/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GroundPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized superpositions of the two full-weight assignments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Real vector supported on the two strings with every ordinary bit true. -/
def endVector (n : ℕ) (x y : ℝ) (u : Site n) :=
  if u.2 = Fin.last n then (if u.1 = 0 then x else y) else 0

/-- The norm of the root direction with amplitudes one and r. -/
def rootNorm (r : ℝ) := √(1+r^2)

/-- The normalization factor never vanishes. -/
theorem rootNorm_pos (r : ℝ) : 0 < rootNorm r := by
  unfold rootNorm
  positivity

/-- Normalized terminal state with prescribed relative root amplitude. -/
def lineState (n : ℕ) (r : ℝ) :=
  ket (endVector n (1/rootNorm r) (r/rootNorm r))

/-- The terminal state is a unit vector for every real ratio. -/
theorem line_unit (n : ℕ) (r : ℝ) : ‖lineState n r‖ = 1 := by
  apply ket_unit
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [endVector,div_pow,rootNorm,sq_sqrt (by positivity : 0 < 1+r^2).le]
  all_goals field_simp

/-- Distance to a vector supported on the last layer splits into the
mass of other layers and the two remaining coordinates. -/
theorem vector_distance (hv : ∑ u, v u^2 = 1) (x y : ℝ) :
    ∑ u, (v u-endVector n x y u)^2 =
      1-rowMass v (Fin.last n)+(v (0,Fin.last n)-x)^2+(v (1,Fin.last n)-y)^2 := by
  have he := hv
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at he ⊢
  simp only [endVector,ite_eq_right (Fin.castSucc_ne_last _),sub_zero,ite_true,
    ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
  unfold rowMass
  linarith only [he]

/-- Complex distance identity with scale set by the true-root coordinate. -/
theorem line_distance (hv : ∑ u, v u^2 = 1) (r : ℝ) :
    ‖ket v-((v (0,Fin.last n)*rootNorm r:ℝ):ℂ) • lineState n r‖^2 =
      1-rowMass v (Fin.last n)+(v (1,Fin.last n)-r*v (0,Fin.last n))^2 := by
  let x := v (0,Fin.last n)
  have hp := rootNorm_pos r
  have he : ket v-((x*rootNorm r:ℝ):ℂ) • lineState n r =
      ket (v-endVector n x (r*x)) := by
    ext ⟨c,j⟩
    change ↑(v (c,j))-((x*rootNorm r:ℝ):ℂ)*↑(endVector n (1/rootNorm r) (r/rootNorm r) (c,j)) =
      ((v (c,j)-endVector n x (r*x) (c,j) : ℝ):ℂ)
    rw [← Complex.ofReal_mul,← Complex.ofReal_sub]
    congr 2
    simp only [endVector]
    split
    · split <;> field_simp
    ring
  rw [he,ket_norm]
  simp only [Pi.sub_apply,vector_distance hv,x,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
