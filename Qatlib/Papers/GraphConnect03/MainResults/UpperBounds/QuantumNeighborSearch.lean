/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.RandomizedDFS
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.SearchBudget
import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeCountingConsumers

/-!
# Quantum neighbor search for depth-first traversal

One quantum search round uses uniform preparation on a row's addresses and checks measured
candidates. A row-width-dependent window gives constant failure probability when the row has
an unvisited neighbor. Repetition handles each adaptive call of DFS in [DurrMhallaLei2003],
Section 3. In the list model a coherent neighbor lookup and its inverse implement a phase
query. The final classical lookup reads the returned neighbor. Visited-set access is local.
-/

@[expose] public section

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

open scoped ENNReal
open Matrix
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

/-- A single verified amplitude amplification round, with its actual marking counter. -/
noncomputable def rowSearchRound {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (l : ℕ) :
    CostedLaw (Option (Fin N)) :=
  (sourceQSearchRound (QFTMatrix N) (qftMatrix_unitary hN) ⟨0, hN⟩ S l).map
    (fun out => (out.1, out.2.2))

/-- The width determines a window suitable for every nonempty marked set on the row. -/
theorem row_search_window {N : ℕ} (hN : 0 < N) :
    ∃ l : ℕ, (qSearchWindow l : ℝ) ≤ (12 / 5) * Real.sqrt N ∧
      ∀ S : Finset (Fin N), S.Nonempty →
        event (rowSearchRound hN S l) (fun out => out.1 = none) ≤ ENNReal.ofReal (3 / 4) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hs1 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hn
  obtain ⟨l, hl, hbound, hcross⟩ :=
    sourceExists_crossing (inv_pos.mpr hs) (inv_le_one_of_one_le₀ hs1)
  refine ⟨l, (sourceWindow_le l).trans ?_, ?_⟩
  · have hpow : (6 / 5 : ℝ) ^ l ≤ (6 / 5 : ℝ) * Real.sqrt N :=
      (div_le_iff₀ hs).mp (by simpa [div_eq_mul_inv] using hbound)
    linarith
  · intro S hS
    let A := QFTMatrix N
    let j : Fin N := ⟨0, hN⟩
    let a := (S.card : ℝ) / N
    have hA := qftMatrix_unitary hN
    have hm := prepared_qft_mark_mass N hN S
    change _ = a at hm
    have ht : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
    have ha : 0 < a := by dsimp [a]; positivity
    rw [rowSearchRound, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
    change event (sourceQSearchRound A hA j S l) (fun out => out.1 = none) ≤ _
    rcases le_or_gt (3 / 4 : ℝ) a with hd | hd
    · refine (sourceRound_fail_mass_le A hA j S l).trans ?_
      rw [hm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · let θ := Real.arcsin (Real.sqrt a)
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsa1 : Real.sqrt a < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow]
        linarith
      have hsin : Real.sin θ = Real.sqrt a :=
        Real.sin_arcsin (by linarith) hsa1.le
      have hθ0 : 0 < θ := Real.arcsin_pos.mpr hsa
      have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsa1
      have hangle : Real.sin (2 * θ) = 2 * Real.sqrt a * Real.sqrt (1 - a) := by
        rw [Real.sin_two_mul, hsin]
        change _ * Real.cos (Real.arcsin (Real.sqrt a)) = _
        rw [Real.cos_arcsin, Real.sq_sqrt ha.le]
      have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - a) := by
        rw [Real.le_sqrt (by norm_num)] <;> linarith
      have hsin2 : (Real.sqrt N)⁻¹ ≤ Real.sin (2 * θ) := by
        rw [hangle]
        calc
          _ = Real.sqrt ((N : ℝ)⁻¹) := (Real.sqrt_inv _).symm
          _ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by
            dsimp [a]
            rw [← one_div]
            exact div_le_div_of_nonneg_right ht hNR.le)
          _ ≤ _ := by nlinarith [mul_nonneg hsa.le (sub_nonneg.mpr hhalf)]
      apply sourceFailMass_le_three_quarters A hA j S θ l hθ0 hθ1
      · rw [hm, hsin, Real.sq_sqrt ha.le]
      · calc
          1 ≤ (6 / 5 : ℝ) ^ l * (Real.sqrt N)⁻¹ := hcross l le_rfl
          _ ≤ (6 / 5 : ℝ) ^ l * Real.sin (2 * θ) :=
            mul_le_mul_of_nonneg_left hsin2 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((sourceWindow_ge l).trans (by push_cast; linarith))
            ((inv_pos.mpr hs).le.trans hsin2)

/-- Each supported search result is a marked address and its cost fits within the window. -/
theorem row_search_round_support {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (l : ℕ)
    (out : Option (Fin N) × ℕ) (hout : out ∈ (rowSearchRound hN S l).support) :
    (∀ i, out.1 = some i → i ∈ S) ∧ out.2 ≤ 2 + qSearchWindow l := by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
  exact ⟨windowRound_shape _ _ _ _ _ (qSearchWindow_pos l) _ _ x hx,
    (sourceRound_ledger_shape _ _ _ _ l x hx).2⟩

/-- Retry the same verified quantum search, stopping at the first returned address. -/
noncomputable def rowSearch {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (l : ℕ) :
    ℕ → CostedLaw (Option (Fin N))
  | 0 => ret none
  | r + 1 => bind (rowSearchRound hN S l) fun a =>
    match a with
    | some i => ret (some i)
    | none => rowSearch hN S l r

/-- Each extra repetition multiplies the false-exhaustion probability by at most the
one-round error bound. -/
theorem row_search_failure {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (l : ℕ)
    (η : ℝ≥0∞) (hη : event (rowSearchRound hN S l) (fun out => out.1 = none) ≤ η) :
    ∀ r, event (rowSearch hN S l r) (fun out => out.1 = none) ≤ η ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    simpa [rowSearch] using
      Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one
        (ret (none : Option (Fin N))) (fun out => out.1 = none)
  | succ r ih =>
    rw [rowSearch, event_on_bind _ _ (fun a => a = none), pow_succ]
    have hh (out : Option (Fin N) × ℕ) :
        event (match out.1 with | some i => ret (some i) | none => rowSearch hN S l r)
          (fun o => o.1 = none) ≤ if out.1 = none then η ^ r else 0 := by
      cases h : out.1 with
      | none => simpa [h] using ih
      | some i => simp [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_ret_zero]
    exact (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall hh)
      |>.trans (by rw [expectation_indicator_mul']; exact mul_le_mul' le_rfl hη)

/-- Repetition preserves verified outputs and adds at most one window's marking budget per
executed round. -/
theorem row_search_support {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (l : ℕ) :
    ∀ r out, out ∈ (rowSearch hN S l r).support →
      (∀ i, out.1 = some i → i ∈ S) ∧ out.2 ≤ r * (2 + qSearchWindow l) := by
  intro r
  induction r with
  | zero =>
    intro out ho
    have h : out = (none, 0) := (PMF.mem_support_pure_iff _ _).mp ho
    subst out
    simp
  | succ r ih =>
    intro out ho
    rw [rowSearch, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind] at ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    have hr := row_search_round_support hN S l a ha
    rw [Nat.succ_mul]
    cases ha₁ : a.1 with
    | none =>
      rw [ha₁] at hb
      exact ⟨(ih b hb).1, by have := (ih b hb).2; dsimp; omega⟩
    | some i =>
      have h : b = (some i, 0) := (PMF.mem_support_pure_iff _ _).mp (by
        simpa only [ha₁, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret] using hb)
      subst b
      exact ⟨fun j hj => hr.1 j (ha₁.trans hj), by dsimp; omega⟩

/-- Unvisited valid neighbors are the marked addresses of the current row. -/
noncomputable def neighborMarks {n N : ℕ} (row : Fin N → Option (Vertex n)) (st : DFSState n) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => ∃ v, row i = some v ∧ v ∉ st.visited)

/-- Select from the row at the stack top. The factor on marking costs accounts for the
graph oracle implementation, and the final lookup charge is paid only on success. -/
noncomputable def quantumNeighbor {n N : ℕ} (hN : 0 < N)
    (row : Vertex n → Fin N → Option (Vertex n)) (l reps multiplier read : ℕ)
    (st : DFSState n) : CostedLaw (Option (Vertex n)) :=
  match st.stack with
  | [] => ret none
  | u :: _ =>
    (rowSearch hN (neighborMarks (row u) st) l reps).map fun out =>
      (out.1.bind (row u), multiplier * out.2 + if out.1.isSome then read else 0)

/-- Sound search outputs give a valid push. An invalid pop requires a nonempty marked row and
exhausted quantum retries. The same selector's query register has a uniform support bound. -/
theorem quantum_neighbor_step {n N : ℕ} (G : Digraph n) (hN : 0 < N)
    (row : Vertex n → Fin N → Option (Vertex n))
    (hrow : ∀ u v, G.adj u v = true ↔ ∃ i, row u i = some v)
    (l reps multiplier read : ℕ)
    (hround : ∀ S : Finset (Fin N), S.Nonempty →
      event (rowSearchRound hN S l) (fun out => out.1 = none) ≤ ENNReal.ofReal (3 / 4))
    (st : DFSState n) (hs : st.stack ≠ []) :
    let select := quantumNeighbor hN row l reps multiplier read st
    event select (fun out => ¬ StepOk G (fun _ => out.1) st) ≤ ENNReal.ofReal (3 / 4) ^ reps ∧
      BoundedBy select (multiplier * (reps * (2 + qSearchWindow l)) + read) := by
  classical
  cases he : st.stack with
  | nil => exact (hs he).elim
  | cons u us =>
    simp only [quantumNeighbor, he]
    let S := neighborMarks (row u) st
    have hmarked (i : Fin N) : i ∈ S ↔ ∃ v, row u i = some v ∧ v ∉ st.visited := by
      simp [S, neighborMarks]
    constructor
    · rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
      let p := rowSearch hN S l reps
      by_cases hn : S.Nonempty
      · refine le_trans ?_ (row_search_failure hN S l _ (hround S hn) reps)
        change event p _ ≤ event p _
        simp only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq, expectation]
        apply ENNReal.tsum_le_tsum
        intro out
        by_cases hp : p out = 0
        · rw [hp, zero_mul, zero_mul]
        · have hv := (row_search_support hN S l reps out ((PMF.mem_support_iff _ _).mpr hp)).1
          cases hi : out.1 with
          | none => simp; split_ifs <;> simp
          | some i =>
            obtain ⟨v, hv, hnew⟩ := (hmarked i).mp (hv i hi)
            have hEdge := (hrow u v).mpr ⟨i, hv⟩
            simp [StepOk, he, hv, hnew, hEdge]
      · have hemp : ∀ v, G.adj u v = true → v ∈ st.visited := by
          intro v hv
          by_contra hv'
          obtain ⟨i, hi⟩ := (hrow u v).mp hv
          exact hn ⟨i, (hmarked i).mpr ⟨v, hi, hv'⟩⟩
        change event p _ ≤ _
        have hz : event p (fun out => ¬ StepOk G (fun _ => out.1.bind (row u)) st) = 0 := by
          rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq, expectation]
          apply ENNReal.tsum_eq_zero.mpr
          intro out
          by_cases hp : p out = 0
          · rw [hp, zero_mul]
          · have hv := (row_search_support hN S l reps out ((PMF.mem_support_iff _ _).mpr hp)).1
            cases hi : out.1 with
            | none =>
              have hpop : StepOk G (fun _ => none) st := by simpa [StepOk, he] using hemp
              simp [hpop]
            | some i => exact (hn ⟨i, hv i hi⟩).elim
        simp [hz]
    · intro out ho
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      have hc := (row_search_support hN S l reps x hx).2
      dsimp
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (by split_ifs <;> omega)

/-- The matrix algorithm uses one graph query per marking access and counts at most one
final lookup per search. The same run has query and connectivity guarantees. -/
theorem matrix_quantum_dfs {n : ℕ} (M : UndirectedMatrix n) (root : Vertex n) (r : ℕ) :
    ∃ l : ℕ, (qSearchWindow l : ℝ) ≤ (12 / 5) * Real.sqrt n ∧
      let row := fun u v => if M.adj u v then some v else none
      let run := randomizedDFS (quantumNeighbor (Nat.zero_lt_of_lt root.isLt) row l r 1 1)
        (2 * n) (initState root)
      event run (fun out => ¬ (out.1.visited = Finset.univ ↔ M.Connected)) ≤
        ((2 * n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ r ∧
      BoundedBy run (2 * n * (r * (2 + qSearchWindow l) + 1)) := by
  classical
  let hN := Nat.zero_lt_of_lt root.isLt
  obtain ⟨l, hl, hround⟩ := row_search_window hN
  let row : Vertex n → Fin n → Option (Vertex n) :=
    fun u v => if M.adj u v then some v else none
  have hrow (u v : Vertex n) : M.toDigraph.adj u v = true ↔ ∃ i, row u i = some v := by
    constructor
    · intro h
      exact ⟨v, by simp [row, show M.adj u v = true from h]⟩
    · rintro ⟨i, hi⟩
      by_cases h : M.adj u i = true
      · have he : i = v := by simpa [row, h] using hi
        exact he ▸ h
      · simp [row, h] at hi
  have hs (st : DFSState n) (hne : st.stack ≠ []) :=
    quantum_neighbor_step M.toDigraph hN row hrow l r 1 1 hround st hne
  have hc := randomized_dfs_reachability_and_queries M.toDigraph root
    (quantumNeighbor hN row l r 1 1) _ _ (fun st h => (hs st h).1) (fun st h => (hs st h).2)
  refine ⟨l, hl, ?_, by simpa using hc.2⟩
  refine le_trans ?_ hc.1
  simp only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro out
  by_cases he : ∀ v, v ∈ out.1.visited ↔ M.toDigraph.Reach root v
  · have hc' : out.1.visited = Finset.univ ↔ M.Connected := by
      constructor
      · intro hall u v
        have h₁ := (he u).mp (by rw [hall]; simp)
        have h₂ := (he v).mp (by rw [hall]; simp)
        exact (M.reach_symm h₁).trans h₂
      · intro h
        exact Finset.eq_univ_of_forall (fun v => (he v).mpr (h root v))
    simp [he, hc']
  · simp only [ite_eq_left he]
    split_ifs <;> simp

/-- The list oracle needs two neighbor accesses per marking macro and at most one final
neighbor read. The one-pass traversal returns the directed reachable set. -/
theorem list_quantum_dfs {n k : ℕ} (L : ListInstance n k) (hk : 0 < k)
    (root : Vertex n) (r : ℕ) :
    ∃ l : ℕ, (qSearchWindow l : ℝ) ≤ (12 / 5) * Real.sqrt k ∧
      let run := randomizedDFS (quantumNeighbor hk (fun u i => some (L.nbr u i)) l r 2 1)
        (2 * n) (initState root)
      event run (fun out => ¬ ∀ v, v ∈ out.1.visited ↔ L.Reach root v) ≤
        ((2 * n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ r ∧
      BoundedBy run (2 * n * (2 * (r * (2 + qSearchWindow l)) + 1)) := by
  classical
  obtain ⟨l, hl, hround⟩ := row_search_window hk
  let row : Vertex n → Fin k → Option (Vertex n) := fun u i => some (L.nbr u i)
  let G : Digraph n := ⟨fun u v => decide (L.HasEdge u v)⟩
  have hrow (u v : Vertex n) : G.adj u v = true ↔ ∃ i, row u i = some v := by
    change decide (L.HasEdge u v) = true ↔ _
    rw [decide_eq_true_eq]
    simp [row, ListInstance.HasEdge]
  have hreach (u v : Vertex n) : G.Reach u v ↔ L.Reach u v := by
    constructor
    · intro hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.tail (of_decide_eq_true h)
    · intro hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih => exact ih.tail (decide_eq_true h)
  have hs (st : DFSState n) (hne : st.stack ≠ []) :=
    quantum_neighbor_step G hk row hrow l r 2 1 hround st hne
  have hc := randomized_dfs_reachability_and_queries G root
    (quantumNeighbor hk row l r 2 1) _ _ (fun st h => (hs st h).1) (fun st h => (hs st h).2)
  refine ⟨l, hl, ?_, hc.2⟩
  simpa only [hreach] using hc.1

/-- Four retries per binary scale suffice for total DFS error at most one third. -/
theorem dfs_logarithmic_retries (n : ℕ) (hn : 0 < n) :
    let r := 4 * ((6 * n).log2 + 1)
    ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 / 4) ^ r ≤ ENNReal.ofReal (1 / 3) := by
  let t := (6 * n).log2 + 1
  have ht : 6 * n < 2 ^ t :=
    (Nat.log2_lt (by omega : 6 * n ≠ 0)).mp (Nat.lt_succ_self _)
  have htR : (6 : ℝ) * n ≤ 2 ^ t := by exact_mod_cast ht.le
  have hp : (3 / 4 : ℝ) ^ (4 * t) ≤ (1 / 2 : ℝ) ^ t := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hb : (2 * (n : ℝ)) * (3 / 4 : ℝ) ^ (4 * t) ≤ 1 / 3 := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have he := ENNReal.ofReal_le_ofReal hb
  have hcast : (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)] at he
  exact he


/-- With the logarithmic retry count, the matrix traversal decides undirected connectivity
with error at most one third and a worst-branch graph query bound. -/
theorem matrix_connectivity_with_error {n : ℕ} (M : UndirectedMatrix n) (root : Vertex n) :
    ∃ l : ℕ, (qSearchWindow l : ℝ) ≤ (12 / 5) * Real.sqrt n ∧
      let r := 4 * ((6 * n).log2 + 1)
      let row := fun u v => if M.adj u v then some v else none
      let run := randomizedDFS (quantumNeighbor (Nat.zero_lt_of_lt root.isLt) row l r 1 1)
        (2 * n) (initState root)
      event run (fun out => ¬ (out.1.visited = Finset.univ ↔ M.Connected)) ≤
        ENNReal.ofReal (1 / 3) ∧
      BoundedBy run (2 * n * (r * (2 + qSearchWindow l) + 1)) := by
  obtain ⟨l, hw, he, hq⟩ := matrix_quantum_dfs M root (4 * ((6 * n).log2 + 1))
  exact ⟨l, hw, he.trans (dfs_logarithmic_retries n (Nat.zero_lt_of_lt root.isLt)), hq⟩

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
