/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.SearchAlgorithm.Algorithm3SuccessQuan

/-!
# Query cost along the collision-isolation tree

[Ambainis2007ElementDistinctness], Theorem 9(a)–(b), sums costs along the shrinking
frames of Algorithm 3 and uses isolation to bound the success probability. The query
count here is the native tree's maximum over seed branches. For memory at least
`sqrt N`, validity rules out Grover leaves. A local bound on each native call's
charged queries gives a geometric bound on the same tree whose success is analyzed.
Construction of the native calls and the effective dynamic data structure is outside
this theorem.

[Fixed preprint](https://arxiv.org/abs/quant-ph/0311001v9)
-/

@[expose] public section

namespace Qatlib.Papers.QWalkAmbainis03.Algorithm3.GeometricQueryCost

open Qatlib.Concepts.WalkFind.SearchAlgorithm Qatlib.Concepts.WalkFind.UniqueCollision
open scoped Classical

/-- Each native walk call charges at most the same coefficient times the square root
of its frame size. The per-seed ceiling includes the framed oracle simulation
and output verification charged by the native call. -/
def WalkChargeLE {N M k : ℕ} [NeZero M] (B : ℝ) : Algorithm3Tree N M k → Prop
  | .readAll _ _ | .grover _ _ => True
  | .walk f memory A _ children =>
    ((2 * (memory + 2 * A.clock * jwT2 k memory) + 2 * k : ℕ) : ℝ) ≤
      B * Real.sqrt f.size ∧ ∀ s, WalkChargeLE B (children s)

/-- A uniform real bound on the child queries also bounds their finite maximum. -/
private theorem maximumFinite_cast_le {R : ℕ} (f : Fin R → ℕ) {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ s, (f s : ℝ) ≤ L) : (maximumFinite R f : ℝ) ≤ L := by
  unfold maximumFinite
  by_cases hR : Nonempty (Fin R)
  · let _ := hR
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
    rw [hs]
    exact h s
  · have he : (Finset.univ : Finset (Fin R)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun s _ => hR ⟨s⟩
    rw [he]
    simpa using hL

/-- For a contracting tree, the square-root costs sum geometrically along every branch.
The terminal call costs at most the user-selected memory parameter when `sqrt N ≤ r`. -/
theorem tree_queries_le {N M k r : ℕ} [NeZero M] (P : Algorithm3Tree N M k)
    {C a B : ℝ} (hvalid : algorithm3Valid r C P) (hshrink : algorithm3Shrinks a P)
    (ha : 0 ≤ a) (ha1 : a < 1) (hB : 0 ≤ B) (hr : Real.sqrt N ≤ r)
    (hcharge : WalkChargeLE B P) :
    (treeQueries P : ℝ) ≤ r + (B / (1 - Real.sqrt a)) * Real.sqrt (treeFrame P).size := by
  have hs : Real.sqrt a < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt ha ha1
  have hden : 0 < 1 - Real.sqrt a := sub_pos.mpr hs
  let K := B / (1 - Real.sqrt a)
  have hK : 0 ≤ K := div_nonneg hB hden.le
  have hK_eq : B + K * Real.sqrt a = K := by
    have h := div_mul_cancel₀ B hden.ne'
    change K * (1 - Real.sqrt a) = B at h
    linarith
  change (treeQueries P : ℝ) ≤ r + K * Real.sqrt (treeFrame P).size
  induction P with
  | readAll f A =>
    change (callQueries A : ℝ) ≤ r + K * Real.sqrt f.size
    have hq : (callQueries A : ℝ) ≤ r := by exact_mod_cast hvalid.2.2.2.1.trans hvalid.2.1
    exact hq.trans (le_add_of_nonneg_right (mul_nonneg hK (Real.sqrt_nonneg _)))
  | grover f A =>
    have hsize : (r : ℝ) < f.size := by exact_mod_cast hvalid.2.1
    exact (not_lt_of_ge (hvalid.2.2.1.trans hr) hsize).elim
  | walk f memory A plan children ih =>
    change ((callQueries A.actual + maximumFinite plan.seeds
      (fun s => treeQueries (children s)) : ℕ) : ℝ) ≤ r + K * Real.sqrt f.size
    rw [Nat.cast_add]
    have hmax : (maximumFinite plan.seeds (fun s => treeQueries (children s)) : ℝ) ≤
        r + K * (Real.sqrt a * Real.sqrt f.size) := by
      apply maximumFinite_cast_le _ (by positivity)
      intro s
      apply (ih s (hvalid.2.2.2.2.2.2 s).2 (hshrink s).2 (hcharge.2 s)).trans
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← Real.sqrt_mul ha]
      exact Real.sqrt_le_sqrt (hshrink s).1
    have hcall : (callQueries A.actual : ℝ) ≤ B * Real.sqrt f.size := by
      apply maximumFinite_cast_le _ (mul_nonneg hB (Real.sqrt_nonneg _))
      intro s
      have h := A.paidQueries s
      exact le_trans (by exact_mod_cast h) hcharge.1
    calc
      _ ≤ B * Real.sqrt f.size + (r + K * (Real.sqrt a * Real.sqrt f.size)) :=
        add_le_add hcall hmax
      _ = r + (B + K * Real.sqrt a) * Real.sqrt f.size := by ring
      _ = _ := by rw [hK_eq]

/-- For a native Algorithm 3 tree, the source contraction controls the query charge
of the same execution that has one-sided error on arbitrary original data. The
walk charge follows from the clock and the framed query simulation fee.
The theorem assumes the tree, its valid isolation plans, and its unique-call guarantee. -/
theorem collision_search_queries_and_success (k : ℕ) (hk : 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N M r : ℕ} [NeZero M], N₀ ≤ N →
      ∀ (C p B : ℝ) (P : Algorithm3Tree N M k),
      0 < C → 0 ≤ p → p ≤ 1 → 0 ≤ B → k ≤ r → r ≤ N → Real.sqrt N ≤ r →
      treeFrame P = initialFrame N → algorithm3Valid r C P →
      uniqueCallProbability p P → WalkChargeLE B P →
      (treeQueries P : ℝ) ≤ r + (B / (1 - Real.sqrt (1 - 1 / (10 * (k : ℝ))))) * Real.sqrt N ∧
        ∀ x : Fin N → ZMod M,
          (HasCollision k x → (1 - ε) * p / 2 ≤ treeProbability x P) ∧
          (¬ HasCollision k x → treeProbability x P = 0) := by
  obtain ⟨n, hsuccess⟩ := algorithm3Success_answer k hk ε hε
  refine ⟨max n ((8*k*k)^2), ?_⟩
  intro N M r _ hN C p B P hC hp hp1 hB hkr hrN hr hroot hvalid hunique hcharge
  have hscale : (8*k*k : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg N)).mpr
    exact_mod_cast (Nat.le_max_right n ((8*k*k)^2)).trans hN
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < 10 * (k : ℝ) := by linarith
  have hρ : 0 ≤ 1 - 1 / (10 * (k : ℝ)) := by
    exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have hρ' : 1 - 1 / (10 * (k : ℝ)) < 1 := by
    linarith [one_div_pos.mpr hpos]
  constructor
  · have hq := tree_queries_le P hvalid (algorithm3Shrinks_valid hk hscale C P hvalid)
      hρ hρ' hB hr hcharge
    simpa [hroot, initialFrame] using hq
  · intro x
    exact hsuccess N M r ((Nat.le_max_left n _).trans hN)
      (Nat.pos_of_ne_zero (NeZero.ne M)) hkr hrN
      C p P hC hp hp1 hroot hvalid hunique x

end Qatlib.Papers.QWalkAmbainis03.Algorithm3.GeometricQueryCost
