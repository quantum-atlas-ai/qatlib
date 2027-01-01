/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReverseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A support obstruction to exact preparation by reversing the bare walk

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable (γ : ℝ) (w : V n d)

/-- The marked Hamiltonian column can have support only in this set. -/
def closedStar := insert w ((univ.image fun i : Fin d => w + step n i) ∪
  (univ.image fun i : Fin d => w - step n i))

omit [NeZero n] in
theorem closedStar_size : #(closedStar w) ≤ 2*d+1 := by
  unfold closedStar
  have h := card_insert_le w ((univ.image fun i : Fin d => w + step n i) ∪
    (univ.image fun i : Fin d => w - step n i))
  refine h.trans (Nat.add_le_add_right ?_ 1)
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  simp [two_mul]

theorem marked_column_outside {x : V n d} (hx : x ∉ closedStar w) :
    (H γ w *ᵥ Ket w) x = 0 := by
  have h : x ≠ w := fun he => hx (by rw [he];exact mem_insert_self _ _)
  have hp (i : Fin d) : x + step n i ≠ w := by
    intro he
    exact hx (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨i,mem_univ _,(eq_sub_iff_add_eq.mpr he).symm⟩)))
  have hm (i : Fin d) : x - step n i ≠ w := by
    intro he
    exact hx (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨i,mem_univ _,(sub_eq_iff_eq_add.mp he).symm⟩)))
  rw [H_apply,Pi.sub_apply,Pi.smul_apply,periodicLap_apply]
  simp [Ket,h,hp,hm]

/-- With a marked-site start, no time and no global phase make the
unmodified search evolution an exact uniform preparation on a sparse lattice.
This does not rule out nonzero fidelity or additional reflections. -/
theorem no_exact_reverse (hs : 2*d+1 < n^d) (t : ℝ) (p : ℂ) :
    HamiltonianEvolution (H γ w) t *ᵥ Ket w ≠ p • Uniform (V n d) := by
  intro he
  have hh : univ ⊆ closedStar w := by
    intro x _
    by_contra hx
    exact transfer_column γ w t he x (marked_column_outside γ w hx)
  have hu := card_le_card hh
  rw [card_univ,volume] at hu
  exact hs.not_ge (hu.trans (closedStar_size w))

omit [NeZero n] in
theorem sparse_lattice_size (hn : 4 ≤ n) (hd : 0 < d) : 2*d+1 < n^d := by
  have hd' : 1 ≤ d := hd
  clear hd
  induction d, hd' using Nat.le_induction with
  | base => rw [pow_one];omega
  | succ d _ ih =>
    rw [pow_succ]
    nlinarith

/-- In particular the obstruction holds at every sufficiently large side
length in every positive dimension. -/
theorem bare_reverse_lattice (hn : 4 ≤ n) (hd : 0 < d) (t : ℝ) (p : ℂ) :
    HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w ≠ p • Uniform (V n d) := by
  exact no_exact_reverse γ w (sparse_lattice_size hn hd) (-t) p

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
