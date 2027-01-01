/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Family
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Exceptions

@[expose] public section

/-!
# Exclusion of triangles, squares and pentagons

Any prospective short cycle would give a nonbacktracking walk
in the fixed thirty-vertex cell. A finite check of the three
possible next moves rules out returns at lengths three to five.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

/-- The local certificate, phrased in directions to avoid enumerating
the entire space of five-tuples of vertices. -/
theorem local_girth :
    ∀ a : Local, ∀ i j : Fin 3,
      let b := move a i
      let c := move b j
      a ≠ c → ∀ k : Fin 3,
        let d := move c k
        b ≠ d → d ≠ a ∧ ∀ l : Fin 3,
          let e := move d l
          c ≠ e → e ≠ a ∧ ∀ t : Fin 3,
            let f := move e t
            d ≠ f → f ≠ a := by
  decide +kernel

variable {m : ℕ} {a b c d e f : Vertex m}

private theorem chain (hab : (graph m).Adj a b) (hbc : (graph m).Adj b c)
    (hcd : (graph m).Adj c d) (hac : a ≠ c) (hbd : b ≠ d) :
    d.2 ≠ a.2 ∧ ∀ l : Fin 3,
      let y := move d.2 l
      c.2 ≠ y → y ≠ a.2 ∧ ∀ t : Fin 3,
        let z := move y t
        d.2 ≠ z → z ≠ a.2 := by
  have h₁ := projected_ne hab hbc hac
  have h₂ := projected_ne hbc hcd hbd
  obtain ⟨i,hi⟩ := hab
  obtain ⟨j,hj⟩ := hbc
  obtain ⟨k,hk⟩ := hcd
  have hbi := (project a i).symm.trans (congrArg Prod.snd hi)
  have hcj := (project b j).symm.trans (congrArg Prod.snd hj)
  have hdk := (project c k).symm.trans (congrArg Prod.snd hk)
  have he := local_girth a.2 i j
  dsimp only at he
  rw [hbi,hcj] at he
  have ht := he h₁ k
  rw [hdk] at ht
  exact ht h₂

/-- The projection retains the nonbacktracking condition for all
short simple cycles, so none of them can exist. -/
theorem no_short (s : Finset (Vertex m)) : ¬Short (graph m) s := by
  rintro (⟨a,b,c,_,hab,hbc,hca⟩ | ⟨a,b,c,d,_,hab,hbc,hcd,hda,hac,hbd⟩ |
    ⟨a,b,c,d,e,_,hab,hbc,hcd,hde,hea,hac,hbd,hce,hda, _⟩)
  · exact (chain hab hbc hca hca.ne.symm hab.ne.symm).1 rfl
  · obtain ⟨l,hl⟩ := hda
    have he := (chain hab hbc hcd hac hbd).2 l
    dsimp only at he
    rw [← project,hl] at he
    exact (he (projected_ne hcd (show (graph m).Adj d a from ⟨l,hl⟩) hac.symm)).1 rfl
  · have h₁ := projected_ne hcd hde hce
    have h₂ := projected_ne hde hea hda
    obtain ⟨l,hl⟩ := hde
    obtain ⟨t,ht⟩ := hea
    have he := (chain hab hbc hcd hac hbd).2 l
    dsimp only at he
    rw [← project,hl] at he
    have hh := (he h₁).2 t
    rw [← project,ht] at hh
    exact hh h₂ rfl

/-- The exceptional support census vanishes identically. -/
theorem supports_empty (m : ℕ) : supports (graph m) = ∅ := by
  classical
  exact Finset.eq_empty_of_forall_notMem fun s hs => no_short s (Finset.mem_filter.mp hs).2

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
