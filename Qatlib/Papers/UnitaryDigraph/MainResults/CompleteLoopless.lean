/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Operator.Matrices.CirculantMath.FourierDiag.CyclicSpectrum
public import Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
public import Qatlib.Papers.UnitaryDigraph.MainResults.Permutation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
# Unitary support of a loopless complete graph

[Severini2003], p. 5, discusses disjoint unions of loopless complete graphs
immediately before Remark 6. In dimension at least four a Fourier-diagonal
unitary can have trace zero and every off-diagonal entry nonzero. Two variable
opposite phases leave the trace fixed and allow each forbidden zero to exclude
just one choice of phase. With the paper’s restrictions `r, m > 1`,
the resulting disjoint union is strongly quadrangular precisely for clique
sizes two and at least four. See the [fixed paper](https://arxiv.org/abs/math/0205187v2).
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.CirculantMath.FourierDiag
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular

namespace Qatlib.Papers.UnitaryDigraph.MainResults.CompleteLoopless

/-- The complete digraph with every diagonal arc removed. -/
def clique (m : ℕ) : Digraph (Fin m) := ⟨fun i j => i ≠ j⟩

/-- There are more roots of unity than elements of any prescribed finite exceptional set. -/
private theorem exists_phase_avoiding (s : Finset ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z ∉ s := by
  classical
  let χ : ZMod (s.card + 1) → ℂ := ZMod.stdAddChar
  have hinj : Function.Injective χ := ZMod.injective_stdAddChar
  have hc : (Finset.univ.image χ).card = s.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  obtain ⟨z, hz, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := s) (t := Finset.univ.image χ)
    (by omega)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨χ j, by simp [χ, ZMod.stdAddChar_apply], hs⟩

/-- Unit-modulus diagonal phases give a unitary Fourier conjugate. -/
private theorem phase_conjugate_unitary {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (h : ∀ k, ‖u k‖ = 1) :
    cyclicFourier n * diagonal u * (cyclicFourier n)ᴴ ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  have hd : diagonal u ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_eq_one]
    funext k
    change u k * star (u k) = 1
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, h]; norm_num
  have hF := cyclic_fourier_mem_unitary (n := n)
  exact mul_mem (mul_mem hF hd) (Unitary.star_mem hF)

/-- Each Fourier-conjugated entry is a character sum at the difference of its indices. -/
private theorem phase_conjugate_entry {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (i j : ZMod n) :
    (cyclicFourier n * diagonal u * (cyclicFourier n)ᴴ) i j =
      (Real.sqrt (n : ℝ) : ℂ)⁻¹ ^ 2 * ∑ k, u k * ZMod.stdAddChar ((j - i) * k) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, cyclicFourier, Matrix.of_apply,
    star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) (ZMod.stdAddChar (-(j * k))) = ZMod.stdAddChar (j * k) from
    (star_cyclic_character (-(j * k))).trans (by rw [neg_neg])]
  rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- A zero-sum unit-modulus spectrum whose Fourier sums avoid zero at all nonzero frequencies. -/
private theorem exists_hollow_spectrum (m : ℕ) :
    ∃ u : ZMod (m + 4) → ℂ, (∀ k, ‖u k‖ = 1) ∧
      ∀ d : ZMod (m + 4), (∑ k, u k * ZMod.stdAddChar (d * k)) = 0 ↔ d = 0 := by
  classical
  let tail : Fin (m + 2) → ℂ := fun k => ZMod.stdAddChar (ZMod.finEquiv (m + 2) k)
  have htail : ∑ k, tail k = 0 := by
    let : Fact (1 < m + 2) := ⟨by omega⟩
    calc
      _ = ∑ k : ZMod (m + 2), ZMod.stdAddChar k :=
        Fintype.sum_equiv (ZMod.finEquiv (m + 2)).toEquiv _ _ (fun _ => rfl)
      _ = 0 := by simpa using (sum_cyclic_character (1 : ZMod (m + 2)))
  let weight (z : ℂ) : Fin (m + 4) → ℂ := Fin.cons z (Fin.cons (-z) tail)
  let e := (ZMod.finEquiv (m + 4)).toEquiv
  let term (d : ZMod (m + 4)) (k : Fin (m + 4)) := ZMod.stdAddChar (d * e k)
  let rest (d : ZMod (m + 4)) := ∑ k : Fin (m + 2), tail k * term d k.succ.succ
  let bad (d : ZMod (m + 4)) := -(rest d) / (1 - ZMod.stdAddChar d)
  obtain ⟨z, hz, havoid⟩ := exists_phase_avoiding (Finset.univ.image bad)
  let u (k : ZMod (m + 4)) := weight z (e.symm k)
  refine ⟨u, ?_, ?_⟩
  · intro k
    change ‖weight z (e.symm k)‖ = 1
    generalize e.symm k = a
    refine Fin.cases hz (fun i => ?_) a
    refine Fin.cases (by simpa [weight] using hz) (fun j => ?_) i
    simp [weight, tail, ZMod.stdAddChar_apply]
  · intro d
    have h1 : e (0 : Fin (m + 3)).succ = (1 : ZMod (m + 4)) := by
      change ZMod.finEquiv (m + 4) 1 = 1
      exact map_one _
    have h0 : e 0 = 0 := (ZMod.finEquiv (m + 4)).map_zero
    have heq : (∑ k, u k * ZMod.stdAddChar (d * k)) = z * (1 - ZMod.stdAddChar d) + rest d := by
      calc
        _ = ∑ k : Fin (m + 4), weight z k * term d k :=
          Fintype.sum_equiv e.symm _ _ (fun k => by simp [u, term])
        _ = _ := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [weight, Fin.cons_zero, Fin.cons_succ, term, h0, h1, mul_zero, mul_one,
            AddChar.map_zero_eq_one, rest]
          ring
    rw [heq]
    constructor
    · intro h
      by_contra hd
      have hn : 1 - ZMod.stdAddChar d ≠ 0 := by
        intro hc
        apply hd
        apply ZMod.injective_stdAddChar
        rw [AddChar.map_zero_eq_one]
        exact (sub_eq_zero.mp hc).symm
      have hzbad : z = bad d := (eq_div_iff hn).mpr (by linear_combination h)
      exact havoid (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, hzbad.symm⟩)
    · rintro rfl
      simpa [rest, term] using htail

/-- Every loopless complete graph on at least four vertices supports a unitary matrix. -/
theorem clique_succ_four_unitary (m : ℕ) : IsUnitaryDigraph (clique (m + 4)) := by
  obtain ⟨u, hnorm, hzero⟩ := exists_hollow_spectrum m
  let e := (ZMod.finEquiv (m + 4)).toEquiv
  let G : Digraph (ZMod (m + 4)) := ⟨fun a b => a ≠ b⟩
  have hG : IsUnitaryDigraph G := by
    refine ⟨_, phase_conjugate_unitary u hnorm, ?_⟩
    intro i j
    rw [phase_conjugate_entry]
    have hs : (Real.sqrt ((m + 4 : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < ((m + 4 : ℕ) : ℝ)))
    change _ ≠ 0 ↔ i ≠ j
    rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero 2 (inv_ne_zero hs))]
    exact (not_congr (hzero (j - i))).trans ((not_congr sub_eq_zero).trans ne_comm)
  exact (Qatlib.Papers.UnitaryDigraph.MainResults.Permutation.lemma2 (D := G) (D' := clique (m + 4))
    ⟨e.symm, e.symm, fun _ _ => not_congr e.symm.injective.eq_iff⟩).mp hG

/-- The two-vertex clique is the support of the transposition matrix. -/
private theorem clique_two_unitary : IsUnitaryDigraph (clique 2) := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [clique]

/-- A loopless complete graph supports a unitary exactly in the empty dimension,
dimension two, and every dimension at least four. -/
theorem clique_unitary_iff (m : ℕ) : IsUnitaryDigraph (clique m) ↔ m = 0 ∨ m = 2 ∨ 4 ≤ m := by
  constructor
  · intro hu
    by_contra! h
    have hm : m = 1 ∨ m = 3 := by omega
    rcases hm with rfl | rfl
    · obtain ⟨v, hv⟩ := outNbrs_nonempty_of_isUnitaryDigraph _ hu 0
      exact (mem_outNbrs.mp hv) (Subsingleton.elim _ _)
    · have hq := outQuadrangular_of_isUnitaryDigraph _ hu 0 1 (by decide)
      have he : (clique 3).outNbrs 0 ∩ (clique 3).outNbrs 1 = {(2 : Fin 3)} := by
        ext x
        simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff]
        change (0 ≠ x ∧ 1 ≠ x) ↔ x = 2
        fin_cases x <;> decide
      rw [he, Set.ncard_singleton] at hq
      exact hq rfl
  · rintro (rfl | rfl | hm)
    · exact ⟨1, one_mem _, fun i => Fin.elim0 i⟩
    · exact clique_two_unitary
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      exact clique_succ_four_unitary k

/-- Disjoint loopless cliques, with a vertex index followed by a component index. -/
def cliqueUnion (r m : ℕ) : Digraph (Fin m × Fin r) :=
  ⟨fun i j => i.2 = j.2 ∧ i.1 ≠ j.1⟩

/-- Every vertex in a clique of size at least two has a neighbor in both directions,
as required by the standing assumptions in §2. -/
theorem clique_union_incident {r m : ℕ} (hm : 1 < m) (v : Fin m × Fin r) :
    ∃ w, (cliqueUnion r m).Adj v w ∧ (cliqueUnion r m).Adj w v := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, hm⟩
  have hab : a ≠ b := by intro h; have hval := congrArg Fin.val h; simp [a, b] at hval
  by_cases hv : v.1 = a
  · exact ⟨(b, v.2), ⟨rfl, hv ▸ hab⟩, ⟨rfl, hv ▸ hab.symm⟩⟩
  · exact ⟨(a, v.2), ⟨rfl, hv⟩, ⟨rfl, Ne.symm hv⟩⟩

/-- Walks preserve their component index, so two or more nonempty cliques are disconnected. -/
theorem clique_union_disconnected {r m : ℕ} (hr : 1 < r) (hm : 0 < m) :
    ¬ StronglyConnected (cliqueUnion r m) := by
  have closed {v w : Fin m × Fin r} (path : Reachable (cliqueUnion r m) v w) : v.2 = w.2 := by
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans edge.1
  intro hc
  let i : Fin m := ⟨0, hm⟩
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, hr⟩
  have h : a = b := closed (hc (i, a) (i, b))
  have hval := congrArg Fin.val h
  simp [a, b] at hval

/-- Repeating a support on diagonal blocks realizes its disjoint union. -/
private theorem copies_of_unitary {m : ℕ} (r : ℕ) (hu : IsUnitaryDigraph (clique m)) :
    IsUnitaryDigraph (cliqueUnion r m) := by
  obtain ⟨U, hU, hpat⟩ := hu
  refine ⟨blockDiagonal (fun _ : Fin r => U), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul]
    have he : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
    have hblocks : (fun _ : Fin r => U * Uᴴ) = (1 : Fin r → Matrix (Fin m) (Fin m) ℂ) := by
      funext k
      exact he
    rw [hblocks]
    exact blockDiagonal_one
  · intro i j
    rw [blockDiagonal_apply]
    by_cases h : i.2 = j.2 <;> simp [cliqueUnion, clique, h, hpat]

/-- A component of a block-supported unitary is itself unitary. -/
private theorem clique_of_copies {r m : ℕ} (a : Fin r) (hu : IsUnitaryDigraph (cliqueUnion r m)) :
    IsUnitaryDigraph (clique m) := by
  obtain ⟨U, hU, hpat⟩ := hu
  let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => U (i, a) (j, a)
  refine ⟨B, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hrow := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) (i, a)) (j, a)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Prod.mk.injEq, and_true] at hrow
    simp only [Matrix.mul_apply, Matrix.star_apply, B, Matrix.of_apply, Matrix.one_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) hrow
    symm
    apply Finset.sum_eq_single a
    · intro b _ hba
      have hn : U (i, a) (k, b) = 0 := by
        by_contra hn
        exact hba ((hpat _ _).mp hn).1.symm
      simp [hn]
    · simp
  · intro i j
    simpa [B, cliqueUnion, clique] using hpat (i, a) (j, a)

/-- Complete support classification for disjoint loopless cliques, including empty unions. -/
theorem clique_union_unitary_iff (r m : ℕ) :
    IsUnitaryDigraph (cliqueUnion r m) ↔ r = 0 ∨ m = 0 ∨ m = 2 ∨ 4 ≤ m := by
  by_cases hr : r = 0
  · subst r
    exact iff_of_true ⟨1, one_mem _, fun v => Fin.elim0 v.2⟩ (Or.inl rfl)
  · simp only [hr, false_or]
    exact ⟨fun h => (clique_unitary_iff m).mp (clique_of_copies ⟨0, Nat.pos_of_ne_zero hr⟩ h),
      fun h => copies_of_unitary r ((clique_unitary_iff m).mpr h)⟩

/-- In a union of triangles, two vertices of one component have the same unique
common neighbor in both orientations, violating strong quadrangularity. -/
private theorem triangles_not_strong {r : ℕ} (a : Fin r) :
    ¬ StronglyQuadrangular (cliqueUnion r 3) := by
  let G := cliqueUnion r 3
  have hin (v : Fin 3 × Fin r) : G.inNbrs v = G.outNbrs v := by
    ext w
    simp only [mem_inNbrs, mem_outNbrs]
    exact and_congr eq_comm ne_comm
  intro hs
  have hout : OutStronglyQuadrangular G := by
    rintro ⟨S, T, hc, ho, hsub⟩
    apply hs
    refine ⟨S, T, T, hc, hc, ho, hsub, ?_, ?_⟩
    · intro i hi
      change (G.inNbrs i ∩ G.inNbrsOthers S i).Nonempty
      simpa only [inNbrsOthers, outNbrsOthers, hin] using ho i hi
    · intro i hi j hj hij
      change G.inNbrs i ∩ G.inNbrs j ⊆ T
      simpa only [hin] using hsub i hi j hj hij
  have hq := outQuadrangular_of_outSQ G hout (0, a) (1, a) (by simp)
  have he : G.outNbrs (0, a) ∩ G.outNbrs (1, a) = {((2 : Fin 3), a)} := by
    ext ⟨x, b⟩
    simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff, Prod.mk.injEq]
    change ((a = b ∧ 0 ≠ x) ∧ (a = b ∧ 1 ≠ x)) ↔ x = 2 ∧ b = a
    fin_cases x <;> simp [eq_comm]
  rw [he, Set.ncard_singleton] at hq
  exact hq rfl

/-- For the parameters of the disconnected strongly regular family on p. 5,
strong quadrangularity is equivalent to exactly the admissible clique sizes. -/
theorem clique_union_strong_iff {r m : ℕ} (hr : 1 < r) (hm : 1 < m) :
    StronglyQuadrangular (cliqueUnion r m) ↔ m = 2 ∨ 4 ≤ m := by
  constructor
  · intro hs
    by_contra! h
    have he : m = 3 := by omega
    subst m
    exact triangles_not_strong ⟨0, by omega⟩ hs
  · intro h
    exact lemma1 _ ((clique_union_unitary_iff r m).mpr (Or.inr (Or.inr h)))

/-- The conclusion of Remark 6 holds for permutations of the strongly quadrangular
members of the disconnected strongly regular family discussed immediately above it. -/
theorem permuted_cliques_unitary {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V)
    {r m : ℕ} (hr : 1 < r) (hm : 1 < m) (h : PermEquivalentTo D (cliqueUnion r m))
    (hs : StronglyQuadrangular (cliqueUnion r m)) : IsUnitaryDigraph D :=
  (Qatlib.Papers.UnitaryDigraph.MainResults.Permutation.lemma2 h).mpr
    ((clique_union_unitary_iff r m).mpr (Or.inr (Or.inr ((clique_union_strong_iff hr hm).mp hs))))

end Qatlib.Papers.UnitaryDigraph.MainResults.CompleteLoopless
