/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LocalClusters.LatticeCommutators
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers

/-!
# Volume-linear error for recursive Suzuki words

Each slot of the recursive word inherits the support of its original generator. At level k,
each term contributes 2·5^k slots, each scaled by a real coefficient of modulus at most one.
Consequently bounded range, site occupancy, and cutoff operator norms give an extensive
commutator budget for the actual order-2(k+1) word. The positive segment choice controls
operator-norm error and counts exponential macros, including negative-time macros.
This model treats finite-dimensional skew-Hermitian generators, such as −i times bounded
Hamiltonian terms. Local exponential synthesis and estimates from mean energy alone are
outside its scope.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped Classical BigOperators Finset Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

namespace Qatlib.Concepts.TrotterFormula.LocalClusters

variable {S I : Type} [DecidableEq S] [Fintype I] [DecidableEq I] {m : ℕ}

/-- The number of uncompressed exponential slots per original term in one Suzuki segment. -/
def slotsPerTerm (k : ℕ) : ℕ := 2 * 5 ^ k

/-- Each slot carries its coefficient and original term label, in execution order. -/
private noncomputable def suzukiSlots (m : ℕ) : ℕ → List (ℝ × Fin m)
  | 0 =>
    let base := (List.finRange m).map (fun i => ((1 / 2 : ℝ), i))
    base ++ base.reverse
  | k + 1 =>
    let slots := suzukiSlots m k
    let u := recursiveSuzukiScale k
    let a := slots.map (fun x => (u * x.1, x.2))
    let b := slots.map (fun x => ((1 - 4 * u) * x.1, x.2))
    a ++ a ++ b ++ a ++ a

/-- The annotated slots evaluate to the generators of the published recursive Suzuki word. -/
private theorem suzuki_slots_map (H : Fin m → Matrix I I ℂ) (k : ℕ) :
    (suzukiSlots m k).map (fun x => x.1 • H x.2) =
      recursiveSuzukiGenerators ((List.finRange m).map H) k := by
  induction k with
  | zero => simp [suzukiSlots, recursiveSuzukiGenerators, List.map_reverse, Function.comp_def]
  | succ k ih =>
    rw [recursiveSuzukiGenerators, ← ih]
    simp only [suzukiSlots, List.map_append, List.map_map,
      Function.comp_def, mul_smul]

/-- Every annotated slot coefficient has modulus at most one, including the central block. -/
private theorem suzuki_slots_abs_le_one (m k : ℕ) :
    ∀ x ∈ suzukiSlots m k, |x.1| ≤ 1 := by
  induction k with
  | zero =>
    intro x hx
    simp only [suzukiSlots, List.mem_append, List.mem_reverse, or_self, List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    norm_num
  | succ k ih =>
    let u := recursiveSuzukiScale k
    have hu : 1/4 < u ∧ u < 1/2 := recursiveSuzukiScale_bounds k
    have ha : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb : |1 - 4 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    intro x hx
    simp only [suzukiSlots, List.mem_append, List.mem_map] at hx
    have hscale (c : ℝ) (hc : |c| ≤ 1)
        (hm : ∃ y ∈ suzukiSlots m k, (c * y.1, y.2) = x) : |x.1| ≤ 1 := by
      obtain ⟨y, hy, rfl⟩ := hm
      rw [abs_mul]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by simpa using ih y hy)
    rcases hx with ((((h | h) | h) | h) | h)
    all_goals first | exact hscale u ha h | exact hscale (1 - 4 * u) hb h

/-- Predicates on original labels hold in the expanded word with the same slot multiplicity. -/
private theorem suzuki_slots_count (keep : Fin m → Bool) (k : ℕ) :
    (suzukiSlots m k).countP (fun x => keep x.2) =
      slotsPerTerm k * (List.finRange m).countP keep := by
  induction k with
  | zero => simp [suzukiSlots, slotsPerTerm, Function.comp_def, two_mul]
  | succ k ih =>
    simp only [suzukiSlots, List.countP_append, List.countP_map, Function.comp_def, ih,
      slotsPerTerm, pow_succ]
    ring

/-- Counting a predicate through a list's indices counts all of its occurrences. -/
private theorem countP_finRange {A : Type} (q : ℕ) (f : Fin q → A) (P : A → Prop)
    [DecidablePred P] :
    ((List.finRange q).map f).countP (fun a => decide (P a)) =
      #{j ∈ Finset.univ | P (f j)} := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      List.countP_cons, Finset.card_filter, Fin.sum_univ_succ]
    split <;> simp_all [Nat.add_comm]

/-- The published full-word budget is the tuple budget on its list positions. -/
private theorem alpha_eq_tuple_sum (xs : List (Matrix I I ℂ)) (p : ℕ) :
    pfCommAlphaSelf xs (p + 1) =
      ∑ w : Fin (p + 1) → Fin xs.length, ‖tupleCommutator (fun j => xs[j.val]) w‖ := by
  unfold pfCommAlphaSelf
  apply Finset.sum_congr rfl
  intro w _
  simp only [tupleCommutator, pfChosenList, List.ofFn_eq_map]
  congr 2
  apply List.map_congr_left
  intro j _
  exact List.getD_eq_getElem xs 0 (w j).isLt

/-- The volume-independent commutator coefficient, with order, support size, occupancy and
the cutoff norm bound as its only inputs. -/
noncomputable def localSuzukiPrefactor (k d occ : ℕ) (J : ℝ) : ℝ :=
  let p := 2 * (k + 1)
  let q := (slotsPerTerm k : ℝ) * occ
  q * p.factorial * (d * q + 1) ^ p * ((2 * J) ^ p * J)

/-- The full commutator budget of the actual recursive word is bounded by a fixed coefficient
times the number of lattice sites. -/
theorem recursive_suzuki_commutator_budget_le [Fintype S]
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    (k d occ : ℕ) (hne : ∀ i, (support i).Nonempty) (hsize : ∀ i, (support i).card ≤ d)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ)
    (J : ℝ) (hJ : 0 ≤ J) (hH : ∀ i, ‖H i‖ ≤ J) :
    pfCommAlphaSelf (recursiveSuzukiGenerators ((List.finRange m).map H) k) (2 * (k + 1) + 1)
      ≤ (Fintype.card S : ℝ) * localSuzukiPrefactor k d occ J := by
  let slots := suzukiSlots m k
  let get := fun j : Fin slots.length => slots[j.val]
  let G := fun j => (get j).1 • H (get j).2
  let supp := fun j => support (get j).2
  let q := slotsPerTerm k * occ
  have hget : (List.finRange slots.length).map get = slots := by
    apply List.ext_getElem <;> simp [get]
  have hocc' (s : S) : #{j ∈ Finset.univ | s ∈ supp j} ≤ q := by
    rw [← countP_finRange _ get (fun x => s ∈ support x.2), hget]
    change slots.countP (fun x => decide (s ∈ support x.2)) ≤ q
    rw [suzuki_slots_count (fun i => decide (s ∈ support i))]
    have hc := countP_finRange m id (fun i => s ∈ support i)
    simp only [List.map_id_fun, id_eq] at hc
    rw [hc]
    exact Nat.mul_le_mul_left _ (hocc s)
  have hnorm (j : Fin slots.length) : ‖G j‖ ≤ J := by
    change ‖(get j).1 • H (get j).2‖ ≤ J
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (suzuki_slots_abs_le_one m k _ (List.getElem_mem _)) (norm_nonneg _)).trans
      (by simpa using! hH (get j).2)
  have hcomm (i j : Fin slots.length) (hij : Disjoint (supp i) (supp j)) :
      G i * G j = G j * G i := by
    simp only [G, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hlocal _ _ hij, mul_comm (get i).1 (get j).1]
  have hterm : slots.length ≤ Fintype.card S * q :=
    term_count_le_volume_mul supp q (fun j => hne (get j).2) hocc'
  rw [← suzuki_slots_map]
  have hbudget := tuple_commutator_sum_le supp G hcomm d q (2 * (k + 1))
    (fun j => hsize (get j).2) hocc' J hJ hnorm
  rw [alpha_eq_tuple_sum]
  -- Reindex the published tuple sum along the length-preserving map from annotated slots.
  let e : Fin ((slots.map (fun x => x.1 • H x.2)).length) ≃ Fin slots.length :=
    finCongr (List.length_map _)
  rw [← (Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin (2 * (k + 1) + 1) => e.symm)) _)]
  refine (le_of_eq ?_).trans (hbudget.trans ?_)
  · apply Finset.sum_congr rfl
    intro w _
    simp only [tupleCommutator, List.getElem_map, G, get]
    rfl
  · have hq : (slots.length : ℝ) ≤ (Fintype.card S : ℝ) * q := by exact_mod_cast hterm
    unfold localSuzukiPrefactor
    have hcast : (q : ℝ) = (slotsPerTerm k : ℝ) * occ := by simp [q]
    rw [← hcast]
    calc
      _ ≤ (Fintype.card S * (q : ℝ)) * (2 * (k + 1)).factorial *
          (d * (q : ℝ) + 1) ^ (2 * (k + 1)) * ((2 * J) ^ (2 * (k + 1)) * J) := by
        gcongr
      _ = _ := by ring

/-- The numerator of the segmented error bound before division by the segment count
raised to the order of the formula. -/
noncomputable def localSuzukiErrorNumerator (volume k d occ : ℕ) (J t : ℝ) : ℝ :=
  let p := 2 * (k + 1)
  (p.factorial : ℝ) * (volume * localSuzukiPrefactor k d occ J) * |t| ^ (p + 1) /
    ((p + 1).factorial : ℝ)

/-- For any positive segment count, the actual recursive Suzuki error is bounded by a
volume-linear numerator divided by the segment count to the order of the formula. -/
theorem recursive_suzuki_error_le_of_locality [Fintype S]
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    (hskew : ∀ i, (H i)ᴴ = -H i)
    (k d occ : ℕ) (hne : ∀ i, (support i).Nonempty) (hsize : ∀ i, (support i).card ≤ d)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ)
    (J : ℝ) (hJ : 0 ≤ J) (hH : ∀ i, ‖H i‖ ≤ J)
    (t : ℝ) (r : ℕ) (hr : 0 < r) :
    ‖(recursiveSuzukiWord ((List.finRange m).map H) k t r).prod -
        NormedSpace.exp (t • ((List.finRange m).map H).sum)‖ ≤
      localSuzukiErrorNumerator (Fintype.card S) k d occ J t / (r : ℝ) ^ (2 * (k + 1)) := by
  let hs := (List.finRange m).map H
  have hall : ∀ X ∈ hs, Xᴴ = -X := by
    intro X hX
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX
    exact hskew i
  have hsum : hs.sumᴴ = -hs.sum := by
    revert hall
    generalize hs = xs
    induction xs with
    | nil => simp
    | cons X xs ih =>
      intro h
      simp [h X (by simp), ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY)), add_comm]
  change ‖(recursiveSuzukiWord hs k t r).prod - NormedSpace.exp (t • hs.sum)‖ ≤ _
  rw [show (recursiveSuzukiWord hs k t r).prod =
      _ from pf_segment_word_prod (recursiveSuzukiGenerators hs k) t r]
  refine (pf_matched_word_segmented_skew (recursiveSuzukiGenerators hs k) hs.sum
    (2 * (k + 1)) r t (by omega) hr
    (recursive_suzuki_all_even_order_coefficients I hs k)
    (recursiveSuzukiGenerators_antiHermitian hs k hall) hsum).trans ?_
  unfold localSuzukiErrorNumerator
  rw [div_div]
  gcongr
  exact recursive_suzuki_commutator_budget_le support H hlocal k d occ hne hsize hocc J hJ hH

/-- A ceiling of the positive-order root, with a floor of one segment. -/
noncomputable def localSuzukiSegments (volume k d occ : ℕ) (J t ε : ℝ) : ℕ :=
  max 1 ⌈(localSuzukiErrorNumerator volume k d occ J t / ε) ^
    (1 / ((2 * (k + 1) : ℕ) : ℝ))⌉₊

/-- At the chosen segment count, the actual Suzuki product is accurate to ε and its
uncompressed exponential count is exactly the segment count times the per-segment length.
The segment count is at most one plus the root of the normalized error numerator. -/
theorem recursive_suzuki_selected_error_and_cost [Fintype S]
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    (hskew : ∀ i, (H i)ᴴ = -H i)
    (k d occ : ℕ) (hne : ∀ i, (support i).Nonempty) (hsize : ∀ i, (support i).card ≤ d)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ)
    (J : ℝ) (hJ : 0 ≤ J) (hH : ∀ i, ‖H i‖ ≤ J) (t ε : ℝ) (hε : 0 < ε) :
    let V := Fintype.card S
    let r := localSuzukiSegments V k d occ J t ε
    let word := recursiveSuzukiWord ((List.finRange m).map H) k t r
    0 < r ∧
      ‖word.prod - NormedSpace.exp (t • ((List.finRange m).map H).sum)‖ ≤ ε ∧
      word.length = r * (m * slotsPerTerm k) ∧
      word.length ≤ r * (V * (occ * slotsPerTerm k)) ∧
      (r : ℝ) ≤ 1 + (localSuzukiErrorNumerator V k d occ J t / ε) ^
        (1 / ((2 * (k + 1) : ℕ) : ℝ)) := by
  dsimp only
  let p := 2 * (k + 1)
  let B := localSuzukiErrorNumerator (Fintype.card S) k d occ J t
  let root : ℝ := (B / ε) ^ (1 / (p : ℝ))
  let r := localSuzukiSegments (Fintype.card S) k d occ J t ε
  have hp : (p : ℝ) ≠ 0 := by positivity
  have hB : 0 ≤ B := by unfold B localSuzukiErrorNumerator localSuzukiPrefactor; positivity
  have hratio := div_nonneg hB hε.le
  have hroot : 0 ≤ root := Real.rpow_nonneg hratio _
  have hr : 0 < r := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hroot_r : root ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈root⌉₊))
  have hroot_pow : root ^ p = B / ε := by
    change ((B / ε) ^ (1 / (p : ℝ))) ^ p = B / ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio, show 1 / (p : ℝ) * p = 1 by
      field_simp, Real.rpow_one]
  have hratio_r : B / ε ≤ (r : ℝ) ^ p :=
    hroot_pow ▸ pow_le_pow_left₀ hroot hroot_r p
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have herror : B / (r : ℝ) ^ p ≤ ε := by
    rw [div_le_iff₀ (pow_pos hrR _)]
    simpa [mul_comm] using (div_le_iff₀ hε).mp hratio_r
  have hcost :
      (recursiveSuzukiWord ((List.finRange m).map H) k t r).length =
        r * (m * slotsPerTerm k) := by
    unfold recursiveSuzukiWord
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
      (recursive_suzuki_length_and_mass I ((List.finRange m).map H) k).1]
    simp only [List.length_map, List.length_finRange, slotsPerTerm, Nat.nsmul_eq_mul]
    ring
  refine ⟨hr, (recursive_suzuki_error_le_of_locality support H hlocal hskew k d occ
    hne hsize hocc J hJ hH t r hr).trans herror, hcost, ?_, ?_⟩
  · rw [hcost]
    calc
      _ ≤ r * ((Fintype.card S * occ) * slotsPerTerm k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (term_count_le_volume_mul support occ hne hocc))
      _ = _ := by rw [Nat.mul_assoc]
  · change ((max 1 ⌈root⌉₊ : ℕ) : ℝ) ≤ 1 + root
    rw [Nat.cast_max, max_le_iff, Nat.cast_one]
    exact ⟨by linarith, by linarith [Nat.ceil_lt_add_one hroot]⟩

end Qatlib.Concepts.TrotterFormula.LocalClusters
