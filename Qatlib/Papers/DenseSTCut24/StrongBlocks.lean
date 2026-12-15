/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Flows.TerminalFlow.Residual
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong-component contraction for an exact s–t minimum cut

[ApersAuzaLee24], Claims 12–13, contracts blocks of the graph left after
subtracting a maximum flow on a cut sparsifier. Every original minimum shore
has too little remaining capacity to split a strong block. The contraction
therefore retains the optimum and lets a contracted minimum shore lift back.
In the [locked paper](https://arxiv.org/pdf/2110.15587v2), the sparsifier and
flow are constructed externally and the strong partition requires no more
input queries once the sparsifier is explicit. Their construction and the
noncircular-flow bound of Lemma 1 are separate inputs here.
-/

open scoped BigOperators
open Qatlib.Foundations.TerminalFlow.Residual

namespace Qatlib.Papers.DenseSTCut24.StrongBlocks

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]

/-- The lower and upper cut-sparsifier inequalities hold on every original shore. -/
def CutApprox (G H : V → V → ℝ) (ε : ℝ) : Prop :=
  ∀ S, (1 - ε) * cut G S ≤ cut H S ∧ cut H S ≤ (1 + ε) * cut G S

/-- Each induced cut splitting a partition block has at least the required threshold weight. -/
def StrongAt (w : V → V → ℝ) (tag : V → P) (k : ℝ) : Prop :=
  ∀ (S : Finset V) (p : P), (∃ u ∈ S, tag u = p) → (∃ v ∉ S, tag v = p) →
    k ≤ cross w (S.filter fun u => tag u = p) (Sᶜ.filter fun v => tag v = p)

/-- A shore keeps entire blocks together. -/
def KeepsBlocks (tag : V → P) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v, tag u = tag v → v ∈ S

/-- On a simple pair-indexed graph, the source singleton cut bounds the minimum by `nW`. -/
theorem minimum_cut_le_card_mul_weight (G : V → V → ℝ) {s t : V} (hst : s ≠ t)
    (S : Finset V) (hmin : MinimumShore G s t S) (W : ℝ) (hW : 0 ≤ W)
    (hcap : ∀ u v, G u v ≤ W) : cut G S ≤ (Fintype.card V : ℝ) * W := by
  calc
    _ ≤ cut G {s} := hmin.2 _ (by simpa [TerminalShore] using hst.symm)
    _ = ∑ v ∈ ({s} : Finset V)ᶜ, G s v := by simp [cut, cross]
    _ ≤ ∑ _v ∈ ({s} : Finset V)ᶜ, W := Finset.sum_le_sum fun v _ => hcap s v
    _ = ((({s} : Finset V)ᶜ).card : ℝ) * W := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hW

/-- An induced block cut is bounded by the full cut of a nonnegative graph. -/
private theorem block_cut_le (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (tag : V → P) (S : Finset V) (p : P) :
    cross w (S.filter fun u => tag u = p) (Sᶜ.filter fun v => tag v = p) ≤ cut w S := by
  unfold cross cut
  calc
    _ ≤ ∑ u ∈ S.filter (fun u => tag u = p), ∑ v ∈ Sᶜ, w u v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun v _ _ => hw u v)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun u _ _ => Finset.sum_nonneg fun v _ => hw u v)

/-- Claim 12 of [ApersAuzaLee24]. A supplied optimal flow and cut approximation
make every original minimum shore keep the blocks at strength `3 * ε * nW`. -/
theorem min_shore_keeps_strong_blocks (G H : V → V → ℝ) {s t : V}
    (F : Flow H s t) (S Q : Finset V) (hS : MinimumShore G s t S) (hQ : TerminalShore s t Q)
    (hopt : F.value = cut H Q) {ε nW : ℝ} (he : 0 < ε) (he' : ε < 1 / 3)
    (hnW : 0 < nW) (hbound : cut G S ≤ nW) (happrox : CutApprox G H ε)
    (tag : V → P) (hstrong : StrongAt F.remaining tag (3 * ε * nW)) : KeepsBlocks tag S := by
  have hlo : (1 - ε) * cut G S ≤ F.value := by
    rw [hopt]
    exact (mul_le_mul_of_nonneg_left (hS.2 Q hQ) (by linarith only [he'])).trans (happrox Q).1
  have hup : cut F.remaining S ≤ 2 * ε * cut G S := by
    have hres := F.remaining_cut_le S hS.1
    nlinarith only [hres, hlo, (happrox S).2]
  have hlt : cut F.remaining S < 3 * ε * nW := by
    nlinarith only [hup, mul_le_mul_of_nonneg_left hbound he.le, mul_pos he hnW]
  intro u hu v huv
  by_contra hv
  have hlower := hstrong S (tag u) ⟨u, hu, rfl⟩ ⟨v, hv, huv.symm⟩
  exact (not_lt_of_ge (hlower.trans (block_cut_le _ F.remaining_nonneg tag S (tag u)))) hlt

/-- A shore of blocks lifts to the union of those blocks. -/
def pullback (tag : V → P) (B : Finset P) : Finset V :=
  Finset.univ.filter fun v => tag v ∈ B

omit [DecidableEq V] in
/-- Keeping blocks intact makes the original shore the lift of its image. -/
theorem pullback_image (tag : V → P) (S : Finset V) (h : KeepsBlocks tag S) :
    pullback tag (S.image tag) = S := by
  ext v
  simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨u, hu, huv⟩ => h u hu v huv, fun hv => ⟨v, hv, rfl⟩⟩

/-- Claim 13 of [ApersAuzaLee24]. The projected minimum shore attains the original value,
and every minimizing terminal block shore lifts to an original minimum shore. -/
theorem minimum_cut_contracts (G : V → V → ℝ) (s t : V) (tag : V → P) (S : Finset V)
    (hmin : MinimumShore G s t S) (hkeep : KeepsBlocks tag S) :
    TerminalShore (tag s) (tag t) (S.image tag) ∧
      cut G (pullback tag (S.image tag)) = cut G S ∧
      ∀ B, TerminalShore (tag s) (tag t) B → cut G (pullback tag B) ≤ cut G S →
        MinimumShore G s t (pullback tag B) := by
  have he := pullback_image tag S hkeep
  refine ⟨?_, congrArg (cut G) he, ?_⟩
  · have hsource := hmin.1
    rw [← he] at hsource
    simpa [TerminalShore, pullback] using hsource
  · intro B hB hle
    refine ⟨?_, fun T hT => hle.trans (hmin.2 T hT)⟩
    simpa [TerminalShore, pullback] using hB

/-- One addressed adjacency-list response determines the crossing bit for that slot. -/
def crossingSlot (tag : V → P) (source : V) (response : V × ℕ) : Bool :=
  decide (tag source ≠ tag response.1)

/-- The two leading query terms of Theorem 15 are equal when `ε³ * n * W = 1`. -/
theorem balanced_query_terms (m n W ε : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hW : 0 ≤ W)
    (he : 0 < ε) (hbal : ε ^ 3 * (n * W) = 1) :
    Real.sqrt (m * n) / ε = n * Real.sqrt (m * ε * W) := by
  have hs : 0 ≤ m * ε * W := mul_nonneg (mul_nonneg hm he.le) hW
  have hleft : 0 ≤ Real.sqrt (m * n) / ε := div_nonneg (Real.sqrt_nonneg _) he.le
  have hright : 0 ≤ n * Real.sqrt (m * ε * W) := mul_nonneg hn (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt (m * n) / ε) ^ 2 = (n * Real.sqrt (m * ε * W)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm hn), Real.sq_sqrt hs]
    field_simp
    nlinarith only [congrArg (fun x => (m * n) * x) hbal]
  exact le_antisymm ((sq_le_sq₀ hleft hright).mp hsq.le) ((sq_le_sq₀ hright hleft).mp hsq.ge)

/-- The balanced precision is below one third once the capacity scale `nW` exceeds 27. -/
theorem balanced_precision_lt_one_third (nW ε : ℝ) (hnW : 27 < nW)
    (hbal : ε ^ 3 * nW = 1) : ε < 1 / 3 := by
  by_contra! h
  have hc : (1 / 3 : ℝ) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  have hs := mul_le_mul_of_nonneg_right hc (by linarith only [hnW] : 0 ≤ nW)
  rw [hbal] at hs
  norm_num at hs
  linarith only [hs, hnW]

/-- For unit capacities and density `m ≥ c*n²`, the enumeration term divided by the
input size is at most `sqrt (ε/c)`. -/
theorem dense_query_ratio_bound (m n c ε : ℝ) (hm : 0 < m) (hn : 0 ≤ n) (hc : 0 < c)
    (he : 0 ≤ ε) (hd : c * n ^ 2 ≤ m) :
    n * Real.sqrt (m * ε) / m ≤ Real.sqrt (ε / c) := by
  have hleft : 0 ≤ n * Real.sqrt (m * ε) / m :=
    div_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) hm.le
  apply (sq_le_sq₀ hleft (Real.sqrt_nonneg _)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm.le he),
    Real.sq_sqrt (div_nonneg he hc.le)]
  apply (div_le_iff₀ (pow_pos hm 2)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hm.le he)]

end Qatlib.Papers.DenseSTCut24.StrongBlocks
