/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicRatios
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Positive ground level and an orthogonal excited state

Before the last endpoint, all neighboring layers communicate. Taking
the componentwise absolute value of a lowest eigenvector gives a
strictly positive one, orthogonal to the next eigenvalue. The
general variance comparison now estimates the physical gap.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Real Coherent
variable {n q : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ}

private theorem nowhere_zero (hn : 4 ≤ n) (hs : s < 1)
    (hx : Ground (symH q n s) x) (he : symH q n s *ᵥ x = mean x (symH q n s) • x)
    (k : Fin (n+1)) : x k ≠ 0 := by
  have ha := symH_isHermitian q n s
  have ho := symmetric_off q n hs.le
  have hneg (i : Fin n) : symH q n s i.castSucc i.succ < 0 := by
    rw [← neg_pos,adjacent]
    exact (edge_scale hn hs i.isLt).1
  have h₀ : x 0 ≠ 0 := by
    intro h
    have hz (i : Fin (n+1)) : x i = 0 := by
      induction i using Fin.induction with
      | zero => exact h
      | succ j ih => exact propagate ha ho hx he ih (hneg j)
    have hu := hx.1
    simp [hz] at hu
  induction k using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    intro h
    have hh : symH q n s i.succ i.castSucc = symH q n s i.castSucc i.succ := by
      simpa using ha.apply i.castSucc i.succ
    exact ih (propagate ha ho hx he h (hh.trans_lt (hneg i)))

private theorem orthogonal {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    (ha : A.IsHermitian) {u v : ι → ℝ} {E g : ℝ}
    (hu : A *ᵥ u = E • u) (hv : A *ᵥ v = (E+g) • v) (hg : 0 < g) : u ⬝ᵥ v = 0 := by
  have ht : Aᵀ = A := by ext i j; simpa using ha.apply i j
  have h : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht]
  rw [hu,hv,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linarith only [h] : g*(u ⬝ᵥ v) = 0)).resolve_left hg.ne'

/-- The true finite symmetric gap is witnessed by a strictly positive
ground eigenvector and a normalized orthogonal vector. -/
theorem positive_pair (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s < 1) :
    ∃ x y : Fin (n+1) → ℝ, (∀ i, 0 < x i) ∧ Ground (symH q n s) x ∧
      symH q n s *ᵥ x = mean x (symH q n s) • x ∧
      (∑ i, (y i)^2) = 1 ∧ x ⬝ᵥ y = 0 ∧
      mean y (symH q n s)-mean x (symH q n s) = symGapAt q n s := by
  have ha := symH_isHermitian q n s
  obtain ⟨u,y,hu,hy,_,he,hf⟩ := ground_pair ha (by rw [Fintype.card_fin]; omega)
  let x := fun i => |u i|
  have hx : ∀ i, 0 < x i := fun i => abs_pos.mpr (nowhere_zero hn hs hu he i)
  have hm : ∑ i, (x i)^2 = 1 := by simp only [x,sq_abs,hu.1]
  have hz := abs_eigen ha (symmetric_off q n hs.le) hu he
  have hv : mean x (symH q n s) = mean u (symH q n s) := mean_of_eigen hz hm
  have hp := symmetric_positive_at hq (by omega : 3 ≤ n) hs.le
  refine ⟨x,y,hx,⟨hm,fun z h => hv.trans_le (hu.2 z h)⟩,by rw [hv]; exact hz,hy,
    orthogonal ha hz hf hp,?_⟩
  rw [hv,mean_of_eigen hf hy,add_sub_cancel_left]
  rfl

/-- A uniform lower estimate in product form. The factor n³(n+1)
comes from the chain and the finite edge comparison. -/
theorem product_gap (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    1 ≤ ((n:ℝ)+1)*n^2*
      (((ratioCost q*exp 1)^n)^2*(100*ratioCost q*n)*(2*symGapAt q n s)) := by
  obtain ⟨x,y,hx,hg,he,hy,ho,ht⟩ := positive_pair hn hq hs.2
  have hr := cubic_ratios hn hq hs hx hg he
  have hu := chain_growth (ratioCost_one q) hx (fun i => (hr i).1)
  have hv : 0 ≤ mean y (symH q n s)-mean x (symH q n s) :=
    sub_nonneg.mpr (hg.2 _ hy)
  have hp := zero_lt_one.trans_le (ratioCost_one q)
  have hh (i : Fin n) : x i.succ ≤
      100*ratioCost q*n*(-symH q n s i.castSucc i.succ)*x i.castSucc := by
    rw [adjacent]
    exact (hr i).2
  rw [← ht]
  exact chain_variance (symH_isHermitian q n s) (symmetric_off q n hs.2.le)
    hx hg.1 he hy ho hv (by positivity) hh hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
