/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.TwoModes
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Scaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No hidden low mode of the full graph

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- The adjacency has real symmetric entries. -/
theorem hermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [SimpleGraph.adjMatrix_apply,G.adj_comm]

/-- The graph adjacency relation applied to a single basis vector.
The remainder after subtracting the two lower powers is constant
and independent of the chosen vertex. -/
theorem polynomial (h : G.IsSRGWith n k l m) (w : V) :
    let A := op (G.adjMatrix ℂ)
    A (A (ket w)) - (((l:ℝ)-m:ℝ):ℂ) • A (ket w) -
      (((k:ℝ)-m:ℝ):ℂ) • ket w = (m:ℂ) • WithLp.toLp 2 (fun _ => (1:ℂ)) := by
  have hp : ket w + neighbors G w + WithLp.toLp 2 (far G w) =
      WithLp.toLp 2 (fun _ => (1:ℂ)) := by
    ext v
    rw [PiLp.add_apply,PiLp.add_apply,ket_at,neighbors_at]
    change _ + far G w v = 1
    by_cases he : v = w
    · subst v; simp [far]
    by_cases ha : G.Adj v w <;> simp [he,ha,far]
  dsimp only
  rw [adjacent,adjacent_twice h,← hp]
  push_cast
  module

/-- Every adjacency eigenstate above three quarters of the degree is
constant when the degree is at least eight. -/
theorem flat (h : G.IsSRGWith n k l m) (hk : 8 ≤ k) (hb : k+1 < n) (hm : 0 < m)
    {x : EuclideanSpace ℂ V} {y : ℝ} (hy : 3*k/4 < y)
    (he : op (G.adjMatrix ℂ) x = (y:ℂ) • x) (v w : V) : x v = x w := by
  have hl : 2*(l:ℝ)+3 ≤ k+m := by exact_mod_cast local_bound h hb hm
  have ht : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by positivity
  have h₀ : y > 0 := by linarith
  have h₁ : y - (l-m:ℝ) > 2 := by linarith
  have hn : 0 < y^2-((l:ℝ)-m)*y-((k:ℝ)-m) := by nlinarith
  let P := y^2-((l:ℝ)-m)*y-((k:ℝ)-m)
  have e (i : V) : (P:ℂ) * x i = ⟪(m:ℂ) • WithLp.toLp 2 (fun _ => (1:ℂ)),x⟫_ℂ := by
    rw [← polynomial h i]
    simp only [inner_sub_left,inner_smul_left,Complex.conj_ofReal,test_hermitian (hermitian G),
      he,inner_smul_right,read_at,map_smul]
    unfold P
    push_cast
    ring
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne') ((e v).trans (e w).symm)

/-- In the low window any eigenstate vanishing at w must be zero. -/
theorem detect (h : G.IsSRGWith n k l m) (hk : 8 ≤ k) (hb : k+1 < n) (hm : 0 < m)
    {x : EuclideanSpace ℂ V} {y : ℝ} (hy : y < 1/4)
    (he : op (driven G w n k m) x = (y:ℂ) • x) (hw : x w = 0) : x = 0 := by
  let r := gammaC2 k n m
  have hs : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hr : 0 < r := by unfold r gammaC2; positivity
  have hp : 3*k/4 < (k:ℝ)-y/r := by
    have hu : 1 ≤ r*k := sub_nonneg.mp (correction_bound h (by omega) hb hm).1
    rw [lt_sub_comm,div_lt_iff₀ hr]
    linarith
  have hf : op (G.adjMatrix ℂ) x = (((k:ℝ)-y/r:ℝ):ℂ) • x := by
    rw [driven,action h,hw,zero_smul,sub_zero] at he
    have hc : ((k:ℂ) • x - op (G.adjMatrix ℂ) x) = (r:ℂ)⁻¹ • ((y:ℂ) • x) := by
      rw [← he]
      exact (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') _).symm
    rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
      div_eq_inv_mul,sub_smul,mul_smul,← hc]
    abel
  ext i
  exact (flat h hk hb hm hp hf i w).trans hw

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
