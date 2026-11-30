/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CheatSheet15.MainResults.SourceModel.Measures
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Deterministic queries, certificates, and exact degree for cheat sheets

For [CheatSheet15], Lemmas 17–20, we verify the deterministic upper
bound, the projection of accepting verifier certificates, and the verifier
restriction for deterministic complexity. For exact degree, a sum of products
selects the sheet using guards on the certificate output bits. The input and certificate coordinates
of the verifier are disjoint. The bounds count Boolean oracle calls and keep
the number of copies explicit. They apply to partial outer functions.

[arXiv:1511.01937v2](https://arxiv.org/abs/1511.01937v2)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.CheatSheet15

open Qatlib.Papers.CheatSheet15.BornBaseline
open Qatlib.Papers.CheatSheet15.MainResults.SourceModel
open Qatlib.Concepts.QueryComplexity.DegreeMethod

/-- The verifier as a total Boolean function with independent input and certificate bits. -/
def verifierFunction {M κ : ℕ} (φ : (Fin M → Bool) → (Fin κ → Bool) → Bool) :
    PartialBitFun (Fin M ⊕ Fin κ) :=
  PartialBitFun.total fun w => φ (w ∘ Sum.inl) (w ∘ Sum.inr)

section

variable {I J A B : Type}

/-- Replace each query coordinate by a coordinate in the new oracle. -/
private def relabelTree (e : I → J) : BoolQueryTree I A → BoolQueryTree J A
  | .halt a => .halt a
  | .ask i l r => .ask (e i) (relabelTree e l) (relabelTree e r)

/-- Relabelling a tree preserves its depth, even if some queries become identical. -/
private theorem relabel_depth (e : I → J) (T : BoolQueryTree I A) :
    (relabelTree e T).MaxQueries = T.MaxQueries := by
  induction T <;> simp_all [relabelTree, BoolQueryTree.MaxQueries]

/-- A relabelled tree runs against the corresponding pullback of the oracle. -/
private theorem relabel_run (e : I → J) (T : BoolQueryTree I A) (z : J → Bool) :
    (relabelTree e T).Run z = T.Run (z ∘ e) := by
  induction T <;> simp_all [relabelTree, BoolQueryTree.Run, Function.comp_def]

/-- Attach a continuation to each leaf of a query tree. -/
private def continueTree : BoolQueryTree I A → (A → BoolQueryTree I B) → BoolQueryTree I B
  | .halt a, next => next a
  | .ask i l r, next => .ask i (continueTree l next) (continueTree r next)

/-- The depth of a tree followed by a continuation is bounded by the sum of the depths. -/
private theorem continue_depth (T : BoolQueryTree I A) (next : A → BoolQueryTree I B)
    {d : ℕ} (h : ∀ a, (next a).MaxQueries ≤ d) :
    (continueTree T next).MaxQueries ≤ T.MaxQueries + d := by
  induction T with
  | halt a => simpa [continueTree, BoolQueryTree.MaxQueries] using h a
  | ask i l r hl hr =>
    simp only [continueTree, BoolQueryTree.MaxQueries]
    omega

/-- The output of a continued tree is the output of the continuation chosen by its first run. -/
private theorem continue_run (T : BoolQueryTree I A) (next : A → BoolQueryTree I B) (z : I → Bool) :
    ((continueTree T next).Run z).1 = ((next (T.Run z).1).Run z).1 := by
  induction T with
  | halt a => rfl
  | ask i l r hl hr =>
    cases h : z i
    · simpa [continueTree, BoolQueryTree.Run, h] using hl
    · simpa [continueTree, BoolQueryTree.Run, h] using hr

/-- Execute one query tree for each element of a finite index, returning the vector of outputs. -/
private def collectTrees : {c : ℕ} → (Fin c → BoolQueryTree I Bool) → BoolQueryTree I (Fin c → Bool)
  | 0, _ => .halt Fin.elim0
  | c + 1, T => continueTree (T 0) fun b =>
      continueTree (collectTrees (T ∘ Fin.succ)) fun bs =>
        .halt (@Fin.cons c (fun _ => Bool) b bs)

/-- Executing a vector of trees of depth at most `d` costs at most `c * d` queries. -/
private theorem collect_depth {c d : ℕ} (T : Fin c → BoolQueryTree I Bool)
    (h : ∀ i, (T i).MaxQueries ≤ d) : (collectTrees T).MaxQueries ≤ c * d := by
  induction c with
  | zero => simp [collectTrees, BoolQueryTree.MaxQueries]
  | succ c ih =>
    rw [collectTrees, Nat.succ_mul, Nat.add_comm (c * d)]
    refine (continue_depth _ _ (d := c * d) ?_).trans (Nat.add_le_add_right (h 0) _)
    intro b
    simpa using (continue_depth (collectTrees (T ∘ Fin.succ))
      (fun bs => .halt (@Fin.cons c (fun _ => Bool) b bs)) (d := 0) (fun _ => Nat.zero_le _)).trans
        (by simpa using ih (T ∘ Fin.succ) (fun i => h i.succ))

/-- Each component of the collected output is the result of the corresponding tree. -/
private theorem collect_run {c : ℕ} (T : Fin c → BoolQueryTree I Bool) (z : I → Bool) :
    ((collectTrees T).Run z).1 = fun i => ((T i).Run z).1 := by
  induction c with
  | zero => exact Subsingleton.elim _ _
  | succ c ih =>
    rw [collectTrees, continue_run, continue_run]
    change @Fin.cons c (fun _ => Bool) ((T 0).Run z).1 ((collectTrees (T ∘ Fin.succ)).Run z).1 = _
    rw [ih]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- Read a list of coordinates, updating a record of the answers. -/
private def readCoordinates [DecidableEq I] (g : (I → Bool) → Bool) :
    List I → (I → Bool) → BoolQueryTree I Bool
  | [], x => .halt (g x)
  | i :: is, x => .ask i (readCoordinates g is (Function.update x i false))
      (readCoordinates g is (Function.update x i true))

/-- Reading a list costs at most its length. -/
private theorem read_depth [DecidableEq I] (g : (I → Bool) → Bool) (is : List I) (x : I → Bool) :
    (readCoordinates g is x).MaxQueries ≤ is.length := by
  induction is generalizing x with
  | nil => simp [readCoordinates, BoolQueryTree.MaxQueries]
  | cons i is ih =>
    simp only [readCoordinates, BoolQueryTree.MaxQueries, List.length_cons]
    have h₀ := ih (Function.update x i false)
    have h₁ := ih (Function.update x i true)
    omega

/-- Reading the coordinates on which two inputs may differ recovers the actual input. -/
private theorem read_run [DecidableEq I] (g : (I → Bool) → Bool) (is : List I) (x z : I → Bool)
    (h : ∀ i, i ∉ is → x i = z i) : ((readCoordinates g is x).Run z).1 = g z := by
  induction is generalizing x with
  | nil =>
    have hx : x = z := funext fun i => h i (by simp)
    subst x
    rfl
  | cons i is ih =>
    have hupdate : ∀ j, j ∉ is → Function.update x i (z i) j = z j := by
      intro j hj
      by_cases he : j = i
      · subst j
        simp
      · rw [Function.update_of_ne he]
        exact h j (by simp [he, hj])
    cases hz : z i <;>
      simpa [readCoordinates, BoolQueryTree.Run, hz] using ih _ hupdate

/-- A finite partial Boolean function has a tree at its optimal deterministic query budget. -/
private theorem optimal_tree [Fintype I] [DecidableEq I] (f : PartialBitFun I) :
    ∃ T : BoolQueryTree I Bool, T.MaxQueries ≤ D f ∧
      ∀ x (hx : x ∈ f.dom), (T.Run x).1 = f.val x hx := by
  classical
  let is := (Finset.univ : Finset I).toList
  let T := readCoordinates f.totalize is (fun _ => false)
  have hT : ∀ x (hx : x ∈ f.dom), (T.Run x).1 = f.val x hx := by
    intro x hx
    rw [read_run _ _ _ _ (by simp [is]), f.totalize_of_mem hx]
  apply Nat.sInf_mem (s := {t : ℕ | ∃ U : BoolQueryTree I Bool,
    U.MaxQueries ≤ t ∧ ∀ x (hx : x ∈ f.dom), (U.Run x).1 = f.val x hx})
  exact ⟨is.length, T, read_depth _ _ _, hT⟩

/-- The input and certificate coordinates used by one verifier call in a given cell. -/
private def verifierCoordinates {c M κ : ℕ} (ℓ : Fin (2 ^ c)) (i : Fin c) :
    (Fin M ⊕ Fin κ) → CheatSheetIndex c M κ :=
  Sum.elim (fun j => Sum.inl (i, j)) (fun j => Sum.inr (ℓ, i, j))

end

/-- Evaluate all outer blocks, then all verifiers in the selected cell. A rejecting
verifier also handles inputs on which the outer query tree ran outside its promise. -/
theorem deterministic_cheat_sheet_upper {c M κ : ℕ} (hκ : 0 < κ)
    (f : PartialBitFun (Fin M)) (φ : (Fin M → Bool) → (Fin κ → Bool) → Bool)
    (hφ : IsCertifyingFun M κ hκ f φ) :
    D (PartialBitFun.total (cheatSheet (c := c) hκ f φ)) ≤
      c * (D f + D (verifierFunction φ)) := by
  classical
  obtain ⟨T, hT, hrunT⟩ := optimal_tree f
  obtain ⟨V, hV, hrunV⟩ := optimal_tree (verifierFunction φ)
  let read : BoolQueryTree (CheatSheetIndex c M κ) (Fin c → Bool) :=
    collectTrees (fun i : Fin c => relabelTree (fun j => Sum.inl (i, j)) T)
  let check := fun a : Fin c → Bool =>
    collectTrees (fun i => relabelTree (verifierCoordinates (sheetIndex a) i) V)
  let solve := continueTree read fun a =>
    continueTree (check a) fun b => .halt (decide (∀ i, b i = true))
  refine Nat.sInf_le ⟨solve, ?_, ?_⟩
  · rw [Nat.mul_add]
    refine (continue_depth read _ (d := c * D (verifierFunction φ)) ?_).trans ?_
    · intro a
      exact (continue_depth (check a) _ (d := 0) (fun _ => Nat.zero_le _)).trans (by
        simpa [check] using
          (collect_depth (fun i => relabelTree (verifierCoordinates (sheetIndex a) i) V)
            (d := D (verifierFunction φ)) (fun i => by
              rw [relabel_depth]
              exact hV)))
    · have hread : read.MaxQueries ≤ c * D f :=
        collect_depth _ fun i => by
          rw [relabel_depth]
          exact hT
      exact Nat.add_le_add_right hread _
  · intro z _
    change (solve.Run z).1 = cheatSheet hκ f φ z
    rw [show solve = continueTree read (fun a =>
      continueTree (check a) fun b => .halt (decide (∀ i, b i = true))) from rfl,
      continue_run, continue_run]
    let a := (read.Run z).1
    have ha (i : Fin c) : a i = (T.Run (cheatBlock z i)).1 := by
      change (read.Run z).1 i = (T.Run (z ∘ fun j => Sum.inl (i, j))).1
      simp only [read, collect_run, relabel_run]
    have hv (i : Fin c) : ((check a).Run z).1 i =
        φ (cheatBlock z i) (cheatCert z (sheetIndex a) i) := by
      rw [show ((check a).Run z).1 i =
          (V.Run (z ∘ verifierCoordinates (sheetIndex a) i)).1 by
        simp [check, collect_run, relabel_run]]
      exact hrunV _ (Set.mem_univ _)
    have haddress (hdom : ∀ i, cheatBlock z i ∈ f.dom) :
        a = fun i => f.totalize (cheatBlock z i) := by
      funext i
      rw [ha, hrunT _ (hdom i), f.totalize_of_mem (hdom i)]
    apply Bool.eq_iff_iff.mpr
    change (decide (∀ i, ((check a).Run z).1 i = true) = true) ↔ _
    simp only [decide_eq_true_eq, hv, cheatSheet_eq_true_iff]
    constructor
    · intro h
      have hdom (i : Fin c) := (isCertifying_sound hφ (h i)).1
      simpa only [← haddress hdom] using h
    · intro h
      have hdom (i : Fin c) := (isCertifying_sound hφ (h i)).1
      simpa only [haddress hdom] using h

section

/-- Restrict a tree by assigning each query either a constant bit or a new coordinate. -/
private def restrictTree {I J A : Type} (ρ : I → Bool ⊕ J) :
    BoolQueryTree I A → BoolQueryTree J A
  | .halt a => .halt a
  | .ask i l r =>
    match ρ i with
    | .inl false => restrictTree ρ l
    | .inl true => restrictTree ρ r
    | .inr j => .ask j (restrictTree ρ l) (restrictTree ρ r)

/-- Fixing or identifying input bits cannot increase the depth of a decision tree. -/
private theorem restrict_depth {I J A : Type} (ρ : I → Bool ⊕ J) (T : BoolQueryTree I A) :
    (restrictTree ρ T).MaxQueries ≤ T.MaxQueries := by
  induction T with
  | halt a => rfl
  | ask i l r hl hr =>
    cases h : ρ i with
    | inl b => cases b <;> simp only [restrictTree, h, BoolQueryTree.MaxQueries] <;> omega
    | inr j => simp only [restrictTree, h, BoolQueryTree.MaxQueries]; omega

/-- The restricted tree returns the original answer on the expanded oracle. -/
private theorem restrict_run {I J A : Type} (ρ : I → Bool ⊕ J) (T : BoolQueryTree I A)
    (w : J → Bool) :
    ((restrictTree ρ T).Run w).1 = (T.Run (Sum.elim id w ∘ ρ)).1 := by
  induction T with
  | halt a => rfl
  | ask i l r hl hr =>
    cases h : ρ i with
    | inl b =>
      cases b
      · simpa [restrictTree, h, BoolQueryTree.Run, Function.comp_def] using hl
      · simpa [restrictTree, h, BoolQueryTree.Run, Function.comp_def] using hr
    | inr j =>
      cases hw : w j
      · simpa [restrictTree, h, BoolQueryTree.Run, Function.comp_def, hw] using hl
      · simpa [restrictTree, h, BoolQueryTree.Run, Function.comp_def, hw] using hr

end

/-- With at least one copy and one accepting verifier input, the verifier reduces to
the cheat-sheet function by making the cells identical and filling all but one
block with the accepting input. This reduction preserves deterministic query budgets. -/
theorem deterministic_verifier_le_cheat_sheet {c M κ : ℕ} (i₀ : Fin c) (hκ : 0 < κ)
    (f : PartialBitFun (Fin M)) (φ : (Fin M → Bool) → (Fin κ → Bool) → Bool)
    (hgood : ∃ x y, φ x y = true) :
    D (verifierFunction φ) ≤ D (PartialBitFun.total (cheatSheet (c := c) hκ f φ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := hgood
  obtain ⟨T, hT, hrun⟩ := optimal_tree (PartialBitFun.total (cheatSheet (c := c) hκ f φ))
  let ρ : CheatSheetIndex c M κ → Bool ⊕ (Fin M ⊕ Fin κ) :=
    Sum.elim (fun p => if p.1 = i₀ then .inr (.inl p.2) else .inl (x p.2))
      (fun p => if p.2.1 = i₀ then .inr (.inr p.2.2) else .inl (y p.2.2))
  refine Nat.sInf_le ⟨restrictTree ρ T, (restrict_depth _ _).trans hT, ?_⟩
  intro w _
  let z := Sum.elim id w ∘ ρ
  change ((restrictTree ρ T).Run w).1 = φ (w ∘ Sum.inl) (w ∘ Sum.inr)
  rw [restrict_run]
  change (T.Run z).1 = _
  rw [hrun z (Set.mem_univ _)]
  change cheatSheet hκ f φ z = _
  apply Bool.eq_iff_iff.mpr
  rw [cheatSheet_eq_true_iff]
  have hcell (ℓ : Fin (2 ^ c)) (i : Fin c) :
      φ (cheatBlock z i) (cheatCert z ℓ i) =
        if i = i₀ then φ (w ∘ Sum.inl) (w ∘ Sum.inr) else true := by
    change φ (fun j => z (.inl (i, j))) (fun j => z (.inr (ℓ, i, j))) = _
    by_cases hi : i = i₀
    · simp [z, ρ, hi, Function.comp_def]
    · simpa [z, ρ, hi, Function.comp_def] using hxy
  simp only [hcell]
  constructor
  · intro h
    simpa using h i₀
  · intro h i
    simp [h]

/-- An accepting verifier certificate projects to a certificate for the outer function.
The upper bound counts only independent Boolean coordinates of the verifier. -/
theorem certificate_le_accepting_verifier {M κ : ℕ} (hκ : 0 < κ)
    (f : PartialBitFun (Fin M)) (φ : (Fin M → Bool) → (Fin κ → Bool) → Bool)
    (hφ : IsCertifyingFun M κ hκ f φ) :
    C f ≤ C1 (verifierFunction φ) := by
  classical
  unfold C
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
  by_cases hx : x ∈ f.dom
  · obtain ⟨y, hy⟩ := isCertifying_complete hφ hx
    let v := verifierFunction φ
    let w : (Fin M ⊕ Fin κ) → Bool := Sum.elim x y
    have hw : w ∈ v.dom := Set.mem_univ _
    let good := (Finset.univ.filter fun S : Finset (Fin M ⊕ Fin κ) => IsCertFor v w hw S)
    have hgood : ((good.image Finset.card : Finset ℕ) : Set ℕ).Nonempty := by
      refine ⟨Finset.univ.card, Finset.mem_image.mpr ⟨Finset.univ, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro w' _ h
      have : w' = w := funext fun i => h i (Finset.mem_univ _)
      subst w'
      rfl
    have hmin := Nat.sInf_mem hgood
    obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp (show sInf _ ∈ good.image Finset.card from hmin)
    have hcert := (Finset.mem_filter.mp hS).2
    let P := (Finset.univ : Finset (Fin M)).filter (fun i => Sum.inl i ∈ S)
    have hP : IsCertFor f x hx P := by
      intro x' hx' hagree
      let w' : (Fin M ⊕ Fin κ) → Bool := Sum.elim x' y
      have hagree' (i : Fin M ⊕ Fin κ) (hi : i ∈ S) : w' i = w i := by
        cases i with
        | inl j => exact hagree j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        | inr j => rfl
      have hy' : φ x' y = true := (hcert w' (Set.mem_univ _) hagree').trans hy
      exact (isCertifying_sound_val hφ hy').symm.trans (isCertifying_sound_val hφ hy)
    have hcardP : P.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    calc
      certSizeAt f x ≤ P.card := by
        rw [certSizeAt_of_mem f hx]
        exact Nat.sInf_le (Finset.mem_image.mpr
          ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩)
      _ ≤ S.card := hcardP
      _ = certSizeAt v w := hcard.trans (certSizeAt_of_mem v hw).symm
      _ ≤ C1 v := by
        have hval : v.valueOf w = some true := by
          rw [PartialBitFun.valueOf_eq_some hw]
          exact congrArg some hy
        exact Finset.le_sup (f := id) (Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl⟩)
  · simp [certSizeAt_of_not_mem f hx]

section

open MvPolynomial

/-- A single Boolean coordinate test, written as a real polynomial. -/
private noncomputable def bitLiteral {I : Type} (i : I) (b : Bool) : MvPolynomial I ℝ :=
  if b then X i else MvPolynomial.C 1 - X i

/-- A literal is the indicator that the specified bit agrees with the input. -/
private theorem eval_literal {I : Type} (x : I → Bool) (i : I) (b : Bool) :
    boolEval (bitLiteral i b) x = if x i = b then 1 else 0 := by
  cases b <;> cases h : x i <;> simp [boolEval, bitLiteral, h]

/-- Every Boolean literal has total degree at most one. -/
private theorem literal_degree {I : Type} (i : I) (b : Bool) : (bitLiteral i b).totalDegree ≤ 1 := by
  cases b
  · exact (totalDegree_sub _ _).trans (by simp)
  · change (X i : MvPolynomial I ℝ).totalDegree ≤ 1
    simp

/-- Evaluation at the real point corresponding to a bit vector is Boolean evaluation. -/
private theorem eval_at_bits {I : Type} (x : I → Bool) (p : MvPolynomial I ℝ) :
    eval (fun i => if x i then 1 else 0) p = boolEval p x := rfl

/-- Evaluation preserves the two constant polynomials representing Boolean values. -/
private theorem eval_bool_constant {I : Type} (x : I → Bool) (b : Bool) :
    boolEval (if b then 1 else 0) x = if b then 1 else 0 := by
  cases b <;> simp [boolEval]

/-- Every total Boolean function on a finite cube is exactly represented by a real polynomial. -/
private theorem exists_interpolant {I : Type} [Fintype I] (g : (I → Bool) → Bool) :
    ∃ p : MvPolynomial I ℝ, ∀ x, boolEval p x = if g x then 1 else 0 := by
  classical
  refine ⟨∑ y : I → Bool, (if g y then 1 else 0) * ∏ i, bitLiteral i (y i), ?_⟩
  intro x
  have hindicator (y : I → Bool) :
      boolEval (∏ i, bitLiteral i (y i)) x = if y = x then 1 else 0 := by
    by_cases h : y = x
    · subst y
      change eval _ (∏ i, bitLiteral i (x i)) = _
      rw [map_prod]
      simp only [eval_at_bits, eval_literal, ite_true, Finset.prod_const_one]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! he
        exact h (funext fun i => (he i).symm)
      rw [ite_eq_right h]
      change eval _ (∏ i, bitLiteral i (y i)) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eval_at_bits, eval_literal, hi])
  change eval _ (∑ y : I → Bool, (if g y then 1 else 0) * ∏ i, bitLiteral i (y i)) = _
  rw [map_sum, Finset.sum_eq_single x]
  · rw [map_mul, eval_at_bits, eval_at_bits, eval_bool_constant, hindicator, ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [map_mul, eval_at_bits, eval_at_bits, hindicator, ite_eq_right hy, mul_zero]
  · simp

end

/-- The exact polynomial degree of the total cheat-sheet function is at most
`c * (deg φ + 1)`. Each verifier factor uses one extra literal to enforce the
claimed output bit of its cell address. -/
theorem exact_degree_cheat_sheet_upper {c M κ : ℕ} (hκ : 0 < κ)
    (f : PartialBitFun (Fin M)) (φ : (Fin M → Bool) → (Fin κ → Bool) → Bool)
    (hφ : IsCertifyingFun M κ hκ f φ) :
    deg (PartialBitFun.total (cheatSheet (c := c) hκ f φ)) ≤
      c * (deg (verifierFunction φ) + 1) := by
  classical
  let v := verifierFunction φ
  let good := {p : MvPolynomial (Fin M ⊕ Fin κ) ℝ |
    ∀ x (hx : x ∈ v.dom), boolEval p x = if v.val x hx then 1 else 0}
  have hgood : (MvPolynomial.totalDegree '' good).Nonempty := by
    obtain ⟨p, hp⟩ := exists_interpolant (fun w => φ (w ∘ Sum.inl) (w ∘ Sum.inr))
    exact ⟨_, p, fun w _ => hp w, rfl⟩
  obtain ⟨p, hp, hdeg⟩ := Nat.sInf_mem hgood
  let factor (a : Fin c → Bool) (i : Fin c) : MvPolynomial (CheatSheetIndex c M κ) ℝ :=
    MvPolynomial.rename (verifierCoordinates (sheetIndex a) i) p *
      bitLiteral (Sum.inr (sheetIndex a, i, ⟨0, hκ⟩)) (a i)
  let q := ∑ a : Fin c → Bool, ∏ i, factor a i
  have hq (z : CheatSheetIndex c M κ → Bool) :
      boolEval q z = if cheatSheet hκ f φ z then 1 else 0 := by
    let a₀ : Fin c → Bool := fun i => f.totalize (cheatBlock z i)
    have hfactor (a : Fin c → Bool) (i : Fin c) : boolEval (factor a i) z =
        if φ (cheatBlock z i) (cheatCert z (sheetIndex a) i) = true ∧
          cheatCert z (sheetIndex a) i ⟨0, hκ⟩ = a i then 1 else 0 := by
      have hrename : boolEval (MvPolynomial.rename (verifierCoordinates (sheetIndex a) i) p) z =
          if φ (cheatBlock z i) (cheatCert z (sheetIndex a) i) then 1 else 0 := by
        rw [boolEval, MvPolynomial.eval_rename]
        exact hp (z ∘ verifierCoordinates (sheetIndex a) i) (Set.mem_univ _)
      change MvPolynomial.eval _ (_ * _) = _
      rw [map_mul]
      change boolEval _ z * boolEval _ z = _
      rw [hrename, eval_literal]
      change (if φ (cheatBlock z i) (cheatCert z (sheetIndex a) i) = true then (1 : ℝ) else 0) *
        (if cheatCert z (sheetIndex a) i ⟨0, hκ⟩ = a i then 1 else 0) = _
      split_ifs <;> simp_all
    have hprod (a : Fin c → Bool) :
        boolEval (∏ i, factor a i) z =
          if ∀ i, φ (cheatBlock z i) (cheatCert z (sheetIndex a) i) = true ∧
            cheatCert z (sheetIndex a) i ⟨0, hκ⟩ = a i then 1 else 0 := by
      change MvPolynomial.eval _ (∏ i, factor a i) = _
      rw [map_prod]
      split
      · rename_i h
        simp [eval_at_bits, hfactor, h]
      · rename_i h
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eval_at_bits, hfactor, hi])
    change MvPolynomial.eval _ (∑ a : Fin c → Bool, ∏ i, factor a i) =
      if cheatSheet hκ f φ z then 1 else 0
    rw [map_sum, Finset.sum_eq_single a₀]
    · change boolEval _ z = _
      have ha₀ : (∀ i, φ (cheatBlock z i) (cheatCert z (sheetIndex a₀) i) = true ∧
          cheatCert z (sheetIndex a₀) i ⟨0, hκ⟩ = a₀ i) ↔ cheatSheet hκ f φ z = true := by
        rw [cheatSheet_eq_true_iff]
        exact ⟨fun h i => (h i).1, fun h i => ⟨h i, (isCertifying_sound hφ (h i)).2⟩⟩
      rw [hprod]
      simp only [ha₀]
    · intro a _ ha
      change boolEval _ z = 0
      rw [hprod, ite_eq_right]
      intro h
      exact ha (funext fun i => (h i).2.symm.trans (isCertifying_sound hφ (h i).1).2)
    · simp
  have hbound : q.totalDegree ≤ c * (deg v + 1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin c, (factor a i).totalDegree ≤ ∑ _ : Fin c, (p.totalDegree + 1) :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (MvPolynomial.totalDegree_rename_le _ _) (literal_degree _ _))
      _ = c * (deg v + 1) := by
        change p.totalDegree = deg v at hdeg
        simp [hdeg]
  let sheet := PartialBitFun.total (cheatSheet (c := c) hκ f φ)
  have hle : deg sheet ≤ q.totalDegree := by
    apply Nat.sInf_le (s := MvPolynomial.totalDegree '' {p : MvPolynomial (CheatSheetIndex c M κ) ℝ |
      ∀ z (hz : z ∈ sheet.dom), boolEval p z = if sheet.val z hz then 1 else 0})
    exact ⟨q, fun z _ => hq z, rfl⟩
  exact hle.trans hbound

end Qatlib.Papers.CheatSheet15
