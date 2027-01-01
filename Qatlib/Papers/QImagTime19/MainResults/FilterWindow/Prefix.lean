/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWindow.Geometry

@[expose] public section

/-!
# A uniform high-temperature window for every ordered Trotter prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWindow

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Away)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord (supports updates path keep)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Load schedule touches)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {s : Fin L → Finset (Fin N)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

/-- Keep only the terms acting entirely inside the chosen physical region. -/
def restrict (F : Fin m → Finset (Fin N)) (T : Finset (Fin N))
    (H : Fin m → Op N) : Fin m → Op N :=
  fun i => if F i ⊆ T then H i else 0

variable [NeZero m] {F : Fin m → Finset (Fin N)} {H : Fin m → Op N}

/-- Expand a cyclic schedule into individual time labels. -/
def terms (H : Fin m → Op N) (L : ℕ) : Fin L → Op N := fun i => H (index m i.val)

theorem path_eq (H : Fin m → Op N) (τ : ℝ) (ψ : State (Bits N)) (L : ℕ) :
    path (terms H L) τ (List.finRange L) ψ = trotterSeq H τ ψ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [path,List.finRange_succ_last,List.foldl_append,List.foldl_map,trotterSeq]
    change imaginaryStep (trotterFactor H L) τ (path (terms H L) τ (List.finRange L) ψ) = _
    rw [ih]

theorem kept_terms (F : Fin m → Finset (Fin N)) (T : Finset (Fin N))
    (H : Fin m → Op N) (L : ℕ) :
    keep (terms H L) (updates L \ dropped (schedule F L) T) =
      terms (restrict F T H) L := by
  funext i
  simp only [keep,kept]
  rfl

/-- The estimate holds at every individual prefix, in any dimension,
without a spatial cut or any commutation hypothesis. The high-temperature
condition is independent of the sweep count. -/
theorem prefix_bound (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (ht : 192*k*r*|β| ≤ 1) (hF : Incidence F r) (hL : L ≤ n*m)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    (hs : ∀ i, Supported (F i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (ha : Supported S A) (hA : ‖A‖ ≤ 1) (v : ℕ) :
    let T := block p S v w
    2^v * ‖mean (trotterSeq H (β/n) ψ L) A -
      mean (trotterSeq (restrict F T H) (β/n) ψ L) A‖ ≤ 2*2^S.card := by
  intro T
  have hv := CutContraction.schedule_load hF hL
  have hc : ∀ i, ((schedule F L) i).card ≤ k := fun i => hf (index m i.val)
  have he : ∀ i, Diameter p ((schedule F L) i) w := fun i => hd (index m i.val)
  have hx := FilterWord.localized (show 0 < k*(n*r) by positivity) (physical_time hn ht)
    (fun i => hs (index m i.val)) ha (fun i => hH (index m i.val)) hA hψ hp
    (term_degree hv hc S) (root_degree hv hk S) (protected_region he S v)
    (H:=terms H L) (s:=schedule F L)
  rw [kept_terms,path_eq,path_eq] at hx
  exact hx

end Qatlib.Papers.QImagTime19.MainResults.FilterWindow
