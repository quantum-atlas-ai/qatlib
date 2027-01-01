/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.NetParameters
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.PaleyParameters
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinParameters
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Families
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Search with field and coordinate data as the only graph input

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels


namespace Net

/-- An ordinary Latin square induces a three-direction net on its own cells. -/
def ofBoard {A : Type} (L : Latin.Board A) : Coordinates A (Latin.Cell L) 3 where
  label := Subtype.val
  pair := fun _ _ h => (Latin.pairs L h).bijective

/-- The two adjacency conventions agree on every vertex. -/
theorem same_graph {A : Type} (L : Latin.Board A) :
    graph (ofBoard L) = Latin.graph L := rfl

/-- Any sequence of nets with two or more directions, with d no larger
than the side, supports the second search prescription. -/
theorem search {A V : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (V i)] {d s : ℕ → ℕ}
    (L : ∀ i, Coordinates (A i) (V i) (d i))
    (hs : ∀ i, Fintype.card (A i) = s i)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ s i) (ht : Tendsto s atTop atTop) (w : ∀ i, V i) :
    Tendsto (fun i => success (graph (L i)) (w i)
      (gammaC2 ↑(d i*(s i-1):ℕ) ↑(s i^2:ℕ) ↑(d i*(d i-1):ℕ))
      (stop (s i^2))) atTop (𝓝 1) := by
  have hf : family (fun i => graph (L i)) (fun i => s i^2)
      (fun i => d i*(s i-1)) (fun i => s i + d i^2 - 3*d i) (fun i => d i*(d i-1)) := by
    constructor
    · apply tendsto_atTop.2
      intro n
      filter_upwards [ht.eventually (eventually_ge_atTop n)] with i hi
      exact hi.trans (Nat.le_self_pow (by decide) _)
    apply Eventually.of_forall
    intro i
    obtain ⟨h₁,h₂⟩ := hd i
    have h := parameters (L i) h₁
    rw [hs] at h
    have hp : 0 < s i - 1 := by omega
    have hb : d i*(s i-1)+1 < s i^2 := by
      nlinarith [Nat.mul_le_mul_right (s i-1) h₂,Nat.sub_add_cancel (show 1 ≤ s i by omega)]
    exact ⟨h,Nat.mul_pos (by omega) hp,hb,Nat.mul_pos (by omega) (by omega)⟩
  exact case_two hf w

end Net

namespace Paley

/-- The first prescription applies to arbitrary growing Paley field orders. -/
theorem search {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] {a : ℕ → ℕ}
    (h : ∀ i, Fintype.card (F i) = 4*a i+1)
    (ht : Tendsto a atTop atTop) (w : ∀ i, F i) :
    Tendsto (fun i => success (graph (h i)) (w i)
      (gammaC1 ↑(2*a i:ℕ)) (stop (4*a i+1))) atTop (𝓝 1) := by
  have hf : family (fun i => graph (h i)) (fun i => 4*a i+1)
      (fun i => 2*a i) (fun i => a i-1) a := by
    constructor
    · apply tendsto_atTop.2
      intro n
      filter_upwards [ht.eventually (eventually_ge_atTop n)] with i hi
      change n ≤ 4*a i+1
      omega
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
    exact ⟨parameters (h i),show 0 < 2*a i by omega,
      show 2*a i+1 < 4*a i+1 by omega,hi⟩
  have hp : positive_density (fun i => 4*a i+1) (fun i => 2*a i) := by
    refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
    have ha : (1:ℝ) ≤ a i := by exact_mod_cast hi
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith
  exact case_one hf hp w

end Paley

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
