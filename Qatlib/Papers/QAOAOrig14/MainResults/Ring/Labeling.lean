/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Cycle
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Optimum

@[expose] public section

/-!
# Transporting cuts along a cyclic labeling

Use a cyclic copy through all vertices to index the actual clauses.
The induced equivalence transports the entire range of cut values
to the numbered ring, including both parity cases.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {n : ℕ} (f : (cycleGraph (n+3)).Copy G)

/-- A consecutive pair labels an actual unordered clause of the graph. -/
def clause (i : Fin (n+3)) : ↥G.edgeFinset :=
  ⟨s(f.toHom i,f.toHom (i+1)),mem_edgeFinset.mpr
    (f.toHom.map_rel' (show (cycleGraph (n+3)).Adj i (i+1) from adj_iff.mpr (Or.inr rfl)))⟩

omit [Fintype V] [G.LocallyFinite] in
/-- Two different cyclic positions cannot give the same clause. -/
theorem clause_injective : Function.Injective (clause f) := by
  intro i j h
  have he := congrArg Subtype.val h
  change s(f.toHom i,f.toHom (i+1)) = s(f.toHom j,f.toHom (j+1)) at he
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,g⟩
  · exact f.injective h
  · have hh := f.injective h
    have hg := f.injective g
    rw [hh] at hg
    exact (two_steps j hg).elim

variable (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
include hd hc

/-- Edge positions enumerate all of the original clauses, without
extra copies or omissions. -/
theorem clause_bijective : Function.Bijective (clause f) := by
  have hcard : Fintype.card (Fin (n+3)) = Fintype.card ↥G.edgeFinset := by
    rw [Fintype.card_coe,edge_number hd]
    exact Fintype.card_congr (Equiv.ofBijective f.toHom ⟨f.injective,cycle_surjective hd hc f⟩)
  exact (Fintype.bijective_iff_injective_and_card (clause f)).mpr ⟨clause_injective f,hcard⟩

/-- The measured score of the relabeled bit string matches the original cut. -/
theorem cyclic_cut (x : V → Bool) :
    cut G.edgeFinset x = cut (cycleGraph (n+3)).edgeFinset (x ∘ f.toHom) := by
  rw [cut_eq,cut,← Finset.sum_attach]
  let e := Equiv.ofBijective (clause f) (clause_bijective f hd hc)
  refine (e.sum_comp (fun a => (1 - parity x a.val) / 2)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => cut_indicator x (f.toHom i) (f.toHom (i+1))

include f in
/-- The sets of all attainable classical cut scores agree. -/
theorem range_eq :
    Set.range (cut G.edgeFinset) = Set.range (cut (cycleGraph (n+3)).edgeFinset) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(cyclic_cut f hd hc x).symm⟩
  · rintro ⟨z,rfl⟩
    let e := Equiv.ofBijective f.toHom ⟨f.injective,cycle_surjective hd hc f⟩
    refine ⟨z ∘ e.symm,?_⟩
    rw [cyclic_cut f hd hc]
    exact congrArg (cut _) (funext fun i => congrArg z (e.symm_apply_apply i))

/-- The classical optimum in Section IV for an arbitrary connected
two-regular graph, with both parities accounted for. -/
theorem optimum :
    IsGreatest (Set.range (cut G.edgeFinset))
      (if Even (Fintype.card V) then (Fintype.card V:ℝ) else (Fintype.card V:ℝ) - 1) := by
  obtain ⟨m,g,_,_,hm⟩ := cycle_exists hd hc
  rw [range_eq g hd hc,hm]
  split
  · next h => exact even_optimum h
  · next h =>
    have he : ((m+3:ℕ):ℝ)-1 = ((m+2:ℕ):ℝ) := by push_cast; ring
    rw [he]
    exact odd_optimum (Nat.not_even_iff_odd.mp h)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
