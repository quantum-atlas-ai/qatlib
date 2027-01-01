/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint event for all vertices and all powers up to the cutoff

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- The spectral and coordinate controls hold for the same graph.
There is no random choice of marked vertex in this event. -/
def Typical (p : unitInterval) (k : ℕ) (G : SimpleGraph V) :=
  Matrix.trace (centered p G ^ (2*k)) ≤ width k (scale (Fintype.card V) p)^(2*k) ∧
    ∀ (v : V) (m : ℕ), 0 < m → m ≤ k →
      |rowSum p G v m| ≤ width k (scale (Fintype.card V) p)^m

omit [Fintype V] [DecidableEq V] in
/-- Union bound over a finite family of exceptional events. -/
theorem chance_union {ι : Type*} (p : unitInterval) (F : Finset ι)
    (S : ι → Set (SimpleGraph V)) (h : ∀ i ∈ F, chance p (S i) ≤ a) :
    chance p (⋃ i ∈ F, S i) ≤ (F.card:ℝ)*a := by
  refine (measureReal_biUnion_finset_le F S).trans ?_
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

/-- Failure probability bound at finite n. -/
def tailSize (n k : ℕ) := (n:ℝ)*(k+1)*(1/4:ℝ)^k

/-- Simultaneous bound, paying only one union over the n possible
marks and the k positive powers. -/
theorem atypical (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval)
    (hk : 0 < k) (hd : 4*(k:ℝ) ≤ scale (Fintype.card V) p) :
    chance p {G : SimpleGraph V | ¬ Typical p k G} ≤ tailSize (Fintype.card V) k := by
  let bad := fun v : V => ⋃ m ∈ Finset.Icc 1 k, entryTail p v k m
  have hb : ∀ v : V, chance p (bad v) ≤ (k:ℝ)*(1/4:ℝ)^k := by
    intro v
    have ht := chance_union p (Finset.Icc 1 k) (entryTail p v k) (a := (1/4:ℝ)^k)
      (fun m hm => entry_tail p v (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 hd)
    simpa [bad,Nat.card_Icc] using ht
  have ha : {G : SimpleGraph V | ¬ Typical p k G} ⊆
      traceTail V p k ∪ ⋃ v ∈ Finset.univ, bad v := by
    intro G h
    by_cases ht : G ∈ traceTail V p k
    · exact Or.inl ht
    right
    by_contra hu
    apply h
    refine ⟨le_of_not_gt ht,?_⟩
    intro v m hm hm'
    by_contra! he
    exact hu (Set.mem_iUnion₂.mpr ⟨v,Finset.mem_univ v,
      Set.mem_iUnion₂.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hm'⟩,he⟩⟩)
  have htr := trace_tail V p hk (by linarith)
  have hva := chance_union p Finset.univ bad (fun v _ => hb v)
  rw [Finset.card_univ] at hva
  refine (measureReal_mono (μ := binomialRandom V p) ha).trans
    ((measureReal_union_le _ _).trans ((add_le_add htr hva).trans_eq ?_))
  unfold tailSize
  ring

/-- The spectral test gives the desired physical operator bound, on the
joint event and for arbitrary complex superpositions. -/
theorem Typical.action {G : SimpleGraph V} (h : Typical p k G) (hk : 0 < k)
    (x : EuclideanSpace ℂ V) :
    ‖op (liftC (centered p G)) x‖ ≤ width k (scale (Fintype.card V) p)*‖x‖ :=
  trace_action (centered_symm p G) hk (by unfold width; positivity) h.1 x

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
