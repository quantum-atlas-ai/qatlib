/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Frontier
public import Qatlib.Papers.QImagTime19.MainResults.LayerColoring
public import Qatlib.Papers.QImagTime19.MainResults.LayerGeometry

@[expose] public section

/-!
# Original Trotter ordering and one-dimensional widths

In arXiv:1901.07653v3, Eq. (23), a term may reappear in every
sweep. Its original support is counted once at the spatial cut and
once per visit in the time history. We make no change to the order
of the Hamiltonian terms.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset LatticeSupport LayerGeometry LayerColoring
open LatticeEvolution (index)

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

/-- The supports seen at all times before the prescribed prefix length. -/
def schedule (S : Fin m → Finset (Fin N)) (L : ℕ) : Fin L → Finset (Fin N) :=
  fun j => S (index m j.val)

/-- Repetitions and truncations preserve the width of a site order. -/
theorem schedule_width (hw : Width S w) (L : ℕ) : Width (schedule S L) w := by
  intro t ht
  refine le_trans (card_le_card ?_) (hw t ht)
  intro i hi
  obtain ⟨h,a,ha,l,hl,he⟩ := mem_frontier.mp hi
  exact mem_frontier.mpr ⟨h,index m a.val,ha,l,hl,he⟩

/-- In n sweeps a site is touched at most n times its single-sweep
incidence. This includes partial final sweeps. -/
theorem schedule_load (hr : Incidence S r) (hL : L ≤ n*m) :
    Load (schedule S L) (n*r) := by
  intro i
  let visit (j : Fin L) : Fin n × Fin m :=
    (⟨j.val / m, (Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero m)).mpr
      (lt_of_lt_of_le j.isLt hL)⟩,index m j.val)
  calc
    _ ≤ ((univ : Finset (Fin n)) ×ˢ touches S i).card := by
      refine card_le_card_of_injOn visit ?_ ?_
      · intro j hj
        exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩
      intro a _ b _ he
      have hd : a.val / m = b.val / m := congrArg (fun x => x.1.val) he
      have hm : a.val % m = b.val % m := congrArg (fun x => x.2.val) he
      apply Fin.ext
      exact (Nat.mod_add_div a.val m).symm.trans (by rw [hd, hm, Nat.mod_add_div])
    _ ≤ n * r := by
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (hr i)

/-- The ordinary one-dimensional chain in its native physical order. -/
def chain (N : ℕ) : Fin N ↪ (Fin 1 → ℤ) :=
  ⟨fun i _ => i.val, fun _ _ h => Fin.ext (Int.ofNat_inj.mp (congrFun h 0))⟩

omit [NeZero m] in
/-- A diameter bound on the ordered chain directly implies the cut-width
hypothesis. Higher-dimensional layouts retain their explicit width premise. -/
theorem chain_width (hd : ∀ a, Diameter (chain N) (S a) w) : Width S w := by
  apply Span.width
  intro a i hi j hj
  have he := hd a i hi j hj
  simp only [manhattan, Fin.sum_univ_one] at he
  change ((i.val : ℤ) - j.val).natAbs ≤ w at he
  omega

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
