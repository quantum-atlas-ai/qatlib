/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LevelPair
public import Qatlib.Papers.WongMultimark16.Search.Physical.LargeCells
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical resonant energy pair for the first search stage

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The active rows initially carry only a small part of the amplitude. -/
theorem start_rows (hm : 0 < m) (R : Finset (Label m)) :
    ‖op (oracle (rows R)) (start m)‖ ≤ ρ m * Real.sqrt R.card := by
  have he : op (oracle (rows R)) (start m) =
      (ρ (m*(m+1)):ℂ) • indicator (rows R) := by
    ext1 v
    simp [oracle_at,start_at,ind_at]
  rw [he,real_norm,abs_of_pos (rho_pos (by positivity))]
  refine (mul_le_mul_of_nonneg_right (start_scale hm) (norm_nonneg _)).trans_eq ?_
  rw [sq,mul_assoc,scaled_rows hm]

/-- Event-size bound guaranteeing that neither approximate mode vanishes. -/
def pairLoss (m p k : ℕ) :=
  (ρ m)^2*(1 + 2*Real.sqrt ((p:ℝ)*k)) + ρ p*ρ m*rowCap p k + ρ m*Real.sqrt p

/-- The resonant pair is present in the full physical spectrum. -/
theorem Layout.first_spectrum (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k β) (he : (m:ℝ)*γ = β) (hs : pairLoss m R.card k ≤ 1/2)
    (ha : 4*exchangeCost m R.card k β ≤ a) (hc : a < firstCenter k * Real.sqrt R.card) :
    Splitting (generator F γ) (-β) (firstCoupling m R.card k) ((ρ m)^3*a) := by
  have hx : ‖op (oracle (rows R)) (uniform (rows R))‖ = 1 := by
    have ht := (row_norms hm hp).1
    rw [uniform] at ht ⊢
    rw [map_smul,included (show rows R ⊆ rows R from le_rfl),ht]
  have hz := pair_size (contract (rows R)) hx (h.input_bound hm hb)
    (h.output_bound hm hp hb) (start_rows hm R) hs
  obtain ⟨hi,ho⟩ := h.first_bounds hm hp hb he
  rw [shifted_eq,he] at hi ho
  apply splitting (generator_hermitian _ _) hz hi ho
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha (pow_nonneg (rho_pos hm).le _)
  rw [firstCoupling,mul_comm (_*_)]
  exact mul_lt_mul_of_pos_left hc (pow_pos (rho_pos hm) _)

/-- The sum of state and initial overlap errors tends to zero. -/
theorem pair_loss_limit (p k : ℕ) : Tendsto (fun m => pairLoss m p k) atTop (𝓝 0) := by
  have hi := (rho_limit.pow 2).mul_const (1 + 2*Real.sqrt ((p:ℝ)*k))
  have ho := (rho_limit.const_mul (ρ p)).mul_const (rowCap p k)
  have hu := rho_limit.mul_const (Real.sqrt p)
  simpa only [pairLoss,show (0:ℝ)^2 = 0 by norm_num,mul_zero,zero_mul,zero_add]
    using (hi.add ho).add hu

/-- Relative accuracy of the first splitting at any tuned rate. The
two witnessed energies have shifts −Mγ ± (k+1)√p/M^(3/2) to leading order. -/
theorem Arranged.spectrum {f : (m : ℕ) → Finset (Vertex m)} {g : ℕ → ℝ}
    (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k) (hg : Tuned (firstCenter k) g)
    (ha : 0 < a) (hc : a < firstCenter k*Real.sqrt p) :
    ∀ᶠ m in atTop, Splitting (generator (f m) (g m)) (-(m*g m))
      (firstCoupling m p k) ((ρ m)^3*a) := by
  have he := ((hg.in_limit p).add ((hg.out_limit p).const_mul (ρ p))).const_mul 4
  simp only [mul_zero,zero_add] at he
  filter_upwards [hf,hg.near hk,(pair_loss_limit p k).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 0,he.eventually_lt_const ha]
    with m h hb hs hm hd
  obtain ⟨R,rfl,hr⟩ := h
  exact hr.first_spectrum hm hp hb rfl hs.le hd.le hc

end Qatlib.Papers.WongMultimark16.Search.Physical
