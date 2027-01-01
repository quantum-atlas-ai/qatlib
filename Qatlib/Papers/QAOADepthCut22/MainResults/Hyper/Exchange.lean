/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resumming an arbitrary block of path indices

The one-site weights are complex and have mass one. Exchanging
a block with a separate tuple of paths therefore preserves the
full weighted sum. This is used to eliminate a whole hyperedge
at once, without a positivity or independence assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {V : Type} {p k : ℕ} {S : Finset V} (e : Fin k ≃ S)

/-- Enumerate all members of an actual set with a given cardinality. -/
def enumerate (h : S.card = k) : Fin k ≃ S :=
  (Fintype.equivFinOfCardEq (by simpa using h)).symm

/-- Reindex a product by the chosen numbering of its sites. -/
theorem enumerate_prod {A : Type} [CommMonoid A] (g : V → A) :
    ∏ v ∈ S, g v = ∏ i, g (e i) := by
  rw [← Finset.prod_coe_sort S g]
  exact (e.prod_comp (fun v => g v)).symm

variable [DecidableEq V]

/-- Replace the paths on a set, leaving the others untouched. -/
def put (z : V → Bits p) (b : Paths p k) (v : V) : Bits p :=
  if hv : v ∈ S then b (e.symm ⟨v,hv⟩) else z v

/-- Read back one of the replaced paths. -/
theorem put_at (z : V → Bits p) (b : Paths p k) (i : Fin k) :
    put e z b (e i) = b i := by
  simp [put,(e i).property]

/-- Read back a path outside the chosen sites. -/
theorem put_out {v : V} (hv : v ∉ S) (z : V → Bits p) (b : Paths p k) :
    put e z b v = z v := by simp [put,hv]

/-- Exchange the numbered sites with an additional tuple. -/
def exchange : ((V → Bits p) × Paths p k) ≃ ((V → Bits p) × Paths p k) :=
  let σ := fun a : (V → Bits p) × Paths p k => (put e a.1 a.2,fun i => a.1 (e i))
  have hσ : Function.Involutive σ := by
    rintro ⟨z,b⟩
    apply Prod.ext
    · funext v
      by_cases hv : v ∈ S
      · simp [σ,put,hv]
      · simp [σ,put,hv]
    · exact funext (put_at e z b)
  ⟨σ,σ,hσ,hσ⟩

variable [Fintype V] (β : Fin p → ℝ)

/-- Full path sum, including the factors from all sites. -/
def integral (F : (V → Bits p) → ℂ) := ∑ z, (∏ v, f β (z v)) * F z

/-- The pointwise product weights are conserved by the exchange. -/
theorem exchange_mass (z : V → Bits p) (b : Paths p k) :
    (∏ v, f β (put e z b v)) * (∏ i, f β (z (e i))) =
    (∏ v, f β (z v)) * (∏ i, f β (b i)) := by
  have hout : ∏ v ∈ Finset.univ \ S, f β (put e z b v) =
      ∏ v ∈ Finset.univ \ S, f β (z v) := by
    exact Finset.prod_congr rfl fun v hv => by rw [put_out e (Finset.mem_sdiff.mp hv).2]
  rw [← Finset.prod_sdiff (Finset.subset_univ S) (f := fun v => f β (put e z b v)),
    ← Finset.prod_sdiff (Finset.subset_univ S) (f := fun v => f β (z v)),hout,
    enumerate_prod e (fun v => f β (put e z b v)),enumerate_prod e (fun v => f β (z v))]
  simp only [put_at]
  ring

/-- An additional tuple of paths has total weight one. -/
theorem tuple_total (k : ℕ) :
    ∑ b : Paths p k, ∏ i, f β (b i) = 1 := by
  rw [factor_sum k (f β),total,one_pow]

/-- The full sum equals the sum in which the sites in S are
recomputed using a separate path tuple. -/
theorem resample (F : (V → Bits p) → ℂ) :
    integral β (fun z => ∑ b : Paths p k, (∏ i, f β (b i)) * F (put e z b)) =
    integral β F := by
  let W (a : (V → Bits p) × Paths p k) :=
    (∏ v, f β (a.1 v)) * ((∏ i, f β (a.2 i)) * F a.1)
  have h : ∑ a, W a = integral β F := by
    rw [Fintype.sum_prod_type]
    simp only [W,← Finset.mul_sum,← Finset.sum_mul,tuple_total,one_mul,integral]
  rw [← h,← (exchange e).sum_comp W,Fintype.sum_prod_type]
  simp only [integral,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => ?_
  change _ = (∏ v, f β (put e z b v)) * ((∏ i, f β (z (e i))) * F (put e z b))
  rw [← mul_assoc,← mul_assoc,exchange_mass]

/-- Integrating a constant leaves that constant unchanged, including
in the presence of isolated sites. -/
theorem integral_const (c : ℂ) : integral β (fun _ : V → Bits p => c) = c := by
  unfold integral
  rw [← Finset.sum_mul,← Fintype.prod_sum (fun _ : V => f β)]
  simp [total]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
