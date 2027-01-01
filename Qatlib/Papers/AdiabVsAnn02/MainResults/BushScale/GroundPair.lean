/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.LayerLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative concentration on the preferred last-layer direction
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

/-- The loss is nonnegative in every layer. -/
theorem loss_nonneg (s : ℝ) (v : Site n → ℝ) (j : Fin (n+1)) :
    0 ≤ rowLoss s v j := by
  unfold rowLoss rowMass
  split <;> positivity

/-- The loss outside the final layer is exactly its total probability. -/
theorem loss_sum (s : ℝ) (hv : ∑ z, v z^2 = 1) :
    (∑ j, rowLoss s v j) =
      1-rowMass v (Fin.last n)+
        (v (1,Fin.last n)-turnRatio s (driverScale n s)*v (0,Fin.last n))^2 := by
  have he := (row_sum v).trans hv
  rw [Fin.sum_univ_castSucc] at he ⊢
  have ht : (∑ i : Fin n, rowLoss s v i.castSucc) = 1-rowMass v (Fin.last n) := by
    rw [eq_sub_iff_add_eq]
    simpa [rowLoss,Fin.castSucc_ne_last] using he
  rw [ht,rowLoss,ite_eq_left rfl]

/-- The normalized ground vector cannot place more than eight times
the width in ordinary-spin defects and squared root error combined. -/
theorem ground_loss (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hv : Ground (bushHLam n 1 s) v) :
    1-rowMass v (Fin.last n)+
      (v (1,Fin.last n)-turnRatio s (driverScale n s)*v (0,Fin.last n))^2 ≤
      8*residual n s := by
  have hh := (floor_with_loss hs hd hv.1).trans
    (terminal_upper (by linarith only [hs.1] : 0 < s) hv)
  rw [loss_sum s hv.1] at hh
  linarith only [hh]

/-- The ground energy is within twice the width of the exact last-layer
energy for all sufficiently small residual fields. -/
theorem ground_end_energy (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hv : Ground (bushHLam n 1 s) v) :
    |mean v (bushHLam n 1 s)-(drive s*n+lowest s (driverScale n s))| ≤ 2*residual n s := by
  rw [abs_of_nonpos (sub_nonpos.mpr (terminal_upper (by linarith only [hs.1] : 0 < s) hv))]
  linarith only [floor_with_loss hs hd hv.1,sum_nonneg (s := univ) fun i _ => loss_nonneg s v i]

/-- The mass on the final layer cannot exceed one. -/
theorem row_le (hv : ∑ z, v z^2 = 1) (j : Fin (n+1)) : rowMass v j ≤ 1 := by
  rw [← hv,← row_sum]
  exact single_le_sum (f := rowMass v)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
