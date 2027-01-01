/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Graph
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A geometric obstruction when the nonedge parameter vanishes

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Boundary

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

omit [DecidableEq V] in
/-- No vertex has an adjacent vertex if the degree is zero. -/
theorem edgeless (h : G.IsSRGWith n 0 l m) (v w : V) : ¬G.Adj v w := by
  intro hv
  have hp := (G.degree_pos_iff_exists_adj v).mpr ⟨w,hv⟩
  rw [h.regular.degree_eq] at hp
  omega

omit [DecidableEq V] in
/-- For nonzero degree and zero μ the neighbors exhaust a clique. -/
theorem clique_size (h : G.IsSRGWith n k l 0) (hk : 0 < k) (w : V) : l+1 = k := by
  have hn : 0 < n := h.card ▸ Fintype.card_pos_iff.mpr ⟨w⟩
  have hp := parameter_identity G h hn
  rw [mul_zero,mul_eq_zero] at hp
  have hs := hp.resolve_left hk.ne'
  obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj w).mp ((h.regular.degree_eq w).symm ▸ hk)
  have hu := hv.card_commonNeighbors_lt_degree
  rw [h.of_adj w v hv,h.regular.degree_eq] at hu
  omega

/-- Two nonadjacent vertices have disjoint closed neighborhoods. -/
theorem size_bound (h : G.IsSRGWith n k l 0) (hb : k+1 < n) : 2*(k+1) ≤ n := by
  obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (h.card.symm ▸ (by omega : 0 < n))
  have hc : (insert w (G.neighborFinset w)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      card_neighborFinset_eq_degree,h.regular.degree_eq,Finset.card_univ,h.card]
    exact hb
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert,mem_neighborFinset,not_or] at hv
  let A := G.neighborFinset w ∪ G.neighborFinset v
  have he : A.card = 2*k := (h.card_neighborFinset_union_of_not_adj (Ne.symm hv.1) hv.2).trans
    (Nat.sub_zero _)
  have hl : v ∉ A := by simp [A,hv.2]
  have hr : w ∉ insert v A := by
    have hu : ¬G.Adj v w := fun e => hv.2 e.symm
    simp [A,hu,(Ne.symm hv.1)]
  have hu := Finset.card_le_univ (insert w (insert v A))
  rw [Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hl,he,h.card] at hu
  omega

/-- The unmarked nonneighbors supply an exact invariant direction
when μ vanishes, including the degree-zero case. -/
theorem immobile (h : G.IsSRGWith n k l 0) (w : V) (γ : ℝ) :
    op (generator G w γ) (WithLp.toLp 2 (far G w)) = 0 := by
  have ha : G.adjMatrix ℂ *ᵥ far G w = (k:ℂ) • far G w := by
    rw [adjacency_far G w h,Nat.cast_zero,sub_zero]
    by_cases hk : 0 < k
    · have he : (k:ℂ)-l-1 = 0 := by
        have hc : (l:ℂ)+1 = (k:ℂ) := by exact_mod_cast clique_size h hk w
        rw [← hc]; ring
      rw [he,zero_smul,zero_add]
    have hk' : k = 0 := by omega
    subst k
    have he : near G w = 0 := by
      funext v
      simp [near,SimpleGraph.adjMatrix_apply,edgeless h v w]
    rw [he,smul_zero,zero_add]
  have hh : op (G.adjMatrix ℂ) (WithLp.toLp 2 (far G w)) = (k:ℂ) • WithLp.toLp 2 (far G w) := by
    ext i
    rw [at_vertex]
    exact congrFun ha i
  rw [action h,hh,sub_self,smul_zero]
  simp [far]

/-- Uniform input restricted to the marked point and its neighbors. -/
def localInput (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n : ℕ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (embed G w ![(ρ n:ℂ),ρ n,0])

/-- Keeping the other cells cannot increase the accessible probability
mass when their entire contribution is stationary. -/
theorem split (h : G.IsSRGWith n k l m) (w : V) :
    initial V = localInput G w n + (ρ n:ℂ) • WithLp.toLp 2 (far G w) := by
  ext v
  rw [initial_at h,PiLp.add_apply,PiLp.smul_apply]
  have hv := congrFun (uniform_embedding G w (ρ n:ℂ)) v
  change _ = embed G w ![(ρ n:ℂ),ρ n,0] v + (ρ n:ℂ) • far G w v
  simpa [embed] using hv.symm

/-- Exact squared norm of the accessible part of the initial state. -/
theorem mass (h : G.IsSRGWith n k l m) (w : V) :
    ‖localInput G w n‖^2 = ((k:ℝ)+1)/n := by
  rw [localInput,embed_norm_sq G w h]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,rho_sq]
  ring

end Boundary

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
