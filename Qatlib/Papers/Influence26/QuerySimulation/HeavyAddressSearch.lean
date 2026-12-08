/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A uniform binary-address heavy-coordinate search

[BlancDocterStrassleTan2026], Proposition 10.6. The estimator answers a dyadic interval
specified by its binary prefix and the number of remaining address bits. An outer cap
makes the bound on calls unconditional, including on bad estimator randomness. Inputs to
the executable routine are a rational threshold, a list-size cap, an interval estimator,
and the address length. The true weights occur only in the specification.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.HeavySearch

/-- Mass of a binary prefix with `h` address bits still unspecified. -/
noncomputable def mass (w : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0,p => w p
  | h+1,p => mass w h (p++[false])+mass w h (p++[true])

/-- Disjoint halves of the intervals in a frontier, in their original order. -/
def children : List (List Bool) → List (List Bool)
  | [] => []
  | p::ps => (p++[false])::(p++[true])::children ps

/-- Every retained prefix defers exactly two interval queries to the next layer. -/
theorem children_length (ps : List (List Bool)) : (children ps).length=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [children,List.length_cons,ih]; omega

/-- A listed prefix has both children in the next frontier. -/
private theorem child_mem {p : List Bool} {ps : List (List Bool)} (hp : p∈ps) (b : Bool) :
    p++[b] ∈ children ps := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rcases List.mem_cons.mp hp with h|h
    · subst a
      cases b <;> simp [children]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

/-- Keep the intervals whose computed rational weight reaches three quarters of the threshold. -/
def keep (est : ℕ → List Bool → ℚ) (τ : ℚ) (h : ℕ) (ps : List (List Bool)) : List (List Bool) :=
  ps.filter fun p => decide (3*τ/4 ≤ est h p)

/-- Inspect the current frontier and recurse on its surviving children. The second result is
the exact sequence of interval prefixes inspected, including those that were discarded. -/
def search (est : ℕ → List Bool → ℚ) (τ : ℚ) (cap : ℕ) :
    ℕ → List (List Bool) → List (List Bool) × List (List Bool)
  | 0,ps =>
    let live := keep est τ 0 ps
    (if live.length ≤ cap then live else [],ps)
  | h+1,ps =>
    let live := keep est τ (h+1) ps
    if live.length ≤ cap then
      let r := search est τ cap h (children live)
      (r.1,ps++r.2)
    else ([],ps)

/-- Even arbitrary replies cause at most the initial number of calls plus two per retained
prefix per remaining bit. -/
theorem call_bound (est : ℕ → List Bool → ℚ) (τ : ℚ) (cap h : ℕ) (ps : List (List Bool)) :
    (search est τ cap h ps).2.length ≤ ps.length+2*cap*h := by
  induction h generalizing ps with
  | zero => simp [search]
  | succ h ih =>
    let a := keep est τ (h+1) ps
    by_cases ha : a.length≤cap
    · have hh := ih (children a)
      rw [children_length] at hh
      simp only [search,show (keep est τ (h+1) ps).length≤cap from ha,ite_true,List.length_append]
      change ps.length + (search est τ cap h (children a)).2.length ≤ ps.length + 2*cap*(h+1)
      rw [Nat.mul_succ]
      omega
    · simp [search,show ¬(keep est τ (h+1) ps).length≤cap from ha]

/-- Prefix extension increases the stored address length by exactly one bit. -/
theorem children_width (ls : List (List Bool)) (l : ℕ) (ok : ∀ p∈ls, p.length=l) :
    ∀ p∈children ls, p.length=l+1 := by
  induction ls with
  | nil => simp [children]
  | cons q qs ih =>
    intro p hp
    simp only [children,List.mem_cons] at hp
    rcases hp with rfl|rfl|hp
    · simp [ok q (by simp)]
    · simp [ok q (by simp)]
    · exact ih (fun r hr => ok r (List.mem_cons_of_mem _ hr)) p hp

/-- All prefixes charged to the estimator have length at most the advertised address width. -/
theorem width_bound (est : ℕ → List Bool → ℚ) (τ : ℚ) (cap h l : ℕ) (ps : List (List Bool))
    (hlen : ∀ p∈ps, p.length=l) :
    ∀ p∈(search est τ cap h ps).2, p.length≤l+h := by
  induction h generalizing ps l with
  | zero => simpa [search] using fun p hp => (hlen p hp).le
  | succ h ih =>
    let a := keep est τ (h+1) ps
    have hlive (p : List Bool) (hp : p∈a) := hlen p (List.mem_filter.mp hp).1
    have hc := children_width a l hlive
    intro p hp
    by_cases ha : a.length≤cap
    · simp only [search,show (keep est τ (h+1) ps).length≤cap from ha,ite_true,List.mem_append] at hp
      rcases hp with hp|hp
      · rw [hlen _ hp]; omega
      · have hl := ih (l+1) (children a) hc p hp
        omega
    · have hm : p∈ps := by simpa [search,a,show ¬(keep est τ (h+1) ps).length≤cap from ha] using hp
      rw [hlen _ hm]; omega

/-- Total true mass carried by a list of intervals. -/
private noncomputable def total (w : List Bool → ℝ) (h : ℕ) : List (List Bool) → ℝ
  | [] => 0
  | p::ps => mass w h p+total w h ps

/-- Refining a list into its children conserves its true total mass exactly. -/
private theorem total_children (w : List Bool → ℝ) (h : ℕ) (ps : List (List Bool)) :
    total w h (children ps)=total w (h+1) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [children,total,mass,ih]; ring

/-- Every prefix mass is nonnegative for nonnegative leaf weights. -/
private theorem mass_nonneg {w : List Bool → ℝ} (hw : ∀ p, 0≤w p) (h : ℕ) (p : List Bool) :
    0≤mass w h p := by
  induction h generalizing p with
  | zero => exact hw p
  | succ h ih => exact add_nonneg (ih _) (ih _)

/-- A single descendant's weight is bounded by the mass of its prefix. -/
private theorem descendant_le {w : List Bool → ℝ} (hw : ∀ p, 0≤w p) (p bits : List Bool) :
    w (p++bits) ≤ mass w bits.length p := by
  induction bits generalizing p with
  | nil => simp [mass]
  | cons b bs ih =>
    have h := ih (p++[b])
    cases b <;> simp only [List.length_cons,mass] <;>
      simp only [List.append_assoc,List.singleton_append] at h
    · linarith [mass_nonneg hw bs.length (p++[true])]
    · linarith [mass_nonneg hw bs.length (p++[false])]

/-- Discarding intervals cannot increase the mass of the frontier. -/
private theorem total_keep_le {w : List Bool → ℝ} (hw : ∀ p, 0≤w p)
    (est : ℕ → List Bool → ℚ) (τ : ℚ) (h : ℕ) (ps : List (List Bool)) :
    total w h (keep est τ h ps)≤total w h ps := by
  induction ps with
  | nil => simp [keep,total]
  | cons p ps ih =>
    by_cases hz : 3*τ/4 ≤ est h p
    · simpa [keep,total,hz] using add_le_add_left ih (mass w h p)
    · simpa [keep,total,hz] using ih.trans (le_add_of_nonneg_left (mass_nonneg hw h p))

/-- A surviving interval has true mass at least half the requested threshold. -/
private theorem keep_sound {w : List Bool → ℝ} {est : ℕ → List Bool → ℚ} {τ : ℚ}
    (he : ∀ h p, |(est h p : ℝ)-mass w h p|≤(τ:ℝ)/4)
    {h : ℕ} {p : List Bool} {ps : List (List Bool)} (hp : p∈keep est τ h ps) :
    (τ:ℝ)/2≤mass w h p := by
  have q : 3*τ/4 ≤ est h p := of_decide_eq_true (List.mem_filter.mp hp).2
  have r : 3*(τ:ℝ)/4 ≤ (est h p :ℝ) := by exact_mod_cast q
  linarith [(abs_le.mp (he h p)).2]

/-- An interval of mass at least the threshold survives a successful estimate. -/
private theorem keep_complete {w : List Bool → ℝ} {est : ℕ → List Bool → ℚ} {τ : ℚ}
    (he : ∀ h p, |(est h p : ℝ)-mass w h p|≤(τ:ℝ)/4) {h : ℕ} {p : List Bool}
    {ps : List (List Bool)} (hp : p∈ps) (hz : (τ:ℝ)≤mass w h p) :
    p∈keep est τ h ps := by
  apply List.mem_filter.mpr
  refine ⟨hp,decide_eq_true ?_⟩
  have r : 3*(τ:ℝ)/4≤(est h p:ℝ) := by linarith [(abs_le.mp (he h p)).1]
  exact_mod_cast r

/-- A uniform lower bound on the weight of the listed intervals gives a lower bound on
their combined mass. -/
private theorem count_le_mass (w : List Bool → ℝ) (h : ℕ) (q : ℝ) (ps : List (List Bool))
    (hw : ∀ p∈ps, q≤mass w h p) : (ps.length:ℝ)*q≤total w h ps := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have hu := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    simp only [total,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [hw p (by simp)]

/-- With accurate replies the returned list contains every genuinely heavy descendant
of the frontier, and every returned address has at least half the threshold weight. -/
private theorem search_spec {w : List Bool → ℝ} {est : ℕ → List Bool → ℚ} {τ : ℚ}
    (hw : ∀ p, 0≤w p) (hτ : 0<(τ:ℝ))
    (he : ∀ h p, |(est h p : ℝ)-mass w h p|≤(τ:ℝ)/4)
    (cap h : ℕ) (ps : List (List Bool)) (hb : total w h ps≤cap*((τ:ℝ)/2)) :
    (∀ j∈(search est τ cap h ps).1, (τ:ℝ)/2≤w j) ∧
    (∀ p∈ps, ∀ bs : List Bool, bs.length=h → (τ:ℝ)≤w (p++bs) →
      p++bs ∈ (search est τ cap h ps).1) := by
  have goodcap (k : ℕ) (ls : List (List Bool)) (hls : total w k ls≤cap*((τ:ℝ)/2)) :
      (keep est τ k ls).length≤cap := by
    have m := (count_le_mass w k ((τ:ℝ)/2) (keep est τ k ls) (fun _ hp => keep_sound he hp)).trans
      ((total_keep_le hw est τ k ls).trans hls)
    exact_mod_cast (le_of_mul_le_mul_right m (by linarith : 0<(τ:ℝ)/2))
  induction h generalizing ps with
  | zero =>
    have hcap : (keep est τ 0 ps).length≤cap := goodcap 0 ps hb
    simp only [search,ite_eq_left hcap]
    refine ⟨fun j hj => keep_sound he hj, ?_⟩
    intro p hp bs hbs hz
    have be : bs=[] := List.length_eq_zero_iff.mp hbs
    subst bs
    simpa using keep_complete he hp (by simpa [mass] using hz : (τ:ℝ)≤mass w 0 p)
  | succ h ih =>
    let a := keep est τ (h+1) ps
    have hcap : a.length≤cap := goodcap (h+1) ps hb
    have ht : total w h (children a)≤cap*((τ:ℝ)/2) := by
      rw [total_children]
      exact (total_keep_le hw est τ (h+1) ps).trans hb
    obtain ⟨hs,hm⟩ := ih (children a) ht
    simp only [search,show (keep est τ (h+1) ps).length≤cap from hcap,ite_true]
    refine ⟨hs,?_⟩
    intro p hp bs hbs hz
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have bl : bs.length=h := by simpa using hbs
      have hmass := descendant_le hw p (b::bs)
      rw [hbs] at hmass
      have hp' : p∈a := keep_complete he hp (hz.trans hmass)
      have result := hm (p++[b]) (child_mem hp' b) bs bl (by simpa using hz)
      simpa using result

/-- Scanning all m-bit addresses uses at most `1+2 cap m` interval requests of width at
most m. If each reply is τ/4-accurate and the nonnegative total mass is at most cap·τ/2,
every address of weight ≥τ is included and each address returned has weight ≥τ/2. -/
theorem find_heavy_addresses (est : ℕ → List Bool → ℚ) (τ : ℚ) (m cap : ℕ)
    (w : List Bool → ℝ) (hτ : 0<(τ:ℝ)) (hw : ∀ p, 0≤w p)
    (hm : mass w m []≤cap*((τ:ℝ)/2))
    (he : ∀ h p, |(est h p:ℝ)-mass w h p|≤(τ:ℝ)/4) :
    let r := search est τ cap m [[]]
    r.2.length≤1+2*cap*m ∧ (∀ p∈r.2,p.length≤m) ∧
      (∀ j∈r.1,(τ:ℝ)/2≤w j) ∧ (∀ j : List Bool, j.length=m → (τ:ℝ)≤w j → j∈r.1) := by
  have hb : total w m [[]]≤cap*((τ:ℝ)/2) := by simpa [total] using hm
  obtain ⟨h1,h2⟩ := search_spec hw hτ he cap m [[]] hb
  refine ⟨call_bound est τ cap m [[]],?_,h1,?_⟩
  · simpa using width_bound est τ cap m 0 [[]] (by simp)
  · intro j hj hz
    simpa using h2 [] (by simp) j hj (by simpa using hz)

/-- Changing any unqueried replies leaves both the answer list and the complete audit trace
unchanged. The remaining height at a prefix is fixed by its length. -/
theorem trace_congr (E F : ℕ → List Bool → ℚ) (τ : ℚ) (cap M h : ℕ) (ps : List (List Bool))
    (width : ∀ p∈ps, p.length+h=M)
    (agree : ∀ p∈(search E τ cap h ps).2, E (M-p.length) p = F (M-p.length) p) :
    search E τ cap h ps=search F τ cap h ps := by
  have self (k : ℕ) (ls : List (List Bool)) (p) (hp : p∈ls) : p∈(search E τ cap k ls).2 := by
    cases k with
    | zero => exact hp
    | succ k => by_cases e : (keep E τ (k+1) ls).length≤cap <;> simp [search,e,hp]
  have sameKeep (k : ℕ) (ls : List (List Bool)) (hw : ∀ p∈ls, p.length+k=M)
      (he : ∀ p∈(search E τ cap k ls).2, E (M-p.length) p=F (M-p.length) p) :
      keep E τ k ls=keep F τ k ls := by
    apply List.filter_congr
    intro p hp
    have e := he p (self k ls p hp)
    rw [show M-p.length=k by have hh := hw p hp; omega] at e
    rw [e]
  induction h generalizing ps with
  | zero => simp only [search,sameKeep 0 ps width agree]
  | succ h ih =>
    have keq := sameKeep (h+1) ps width agree
    by_cases ha : (keep E τ (h+1) ps).length≤cap
    · let a := keep E τ (h+1) ps
      have len (p : List Bool) (hp : p∈a) : p.length=M-(h+1) := by
        have e := width p (List.mem_filter.mp hp).1
        omega
      have hc (p : List Bool) (hp : p∈children a) : p.length+h=M := by
        have hh := children_width a (M-(h+1)) len p hp
        have hm : h+1≤M := by
          cases hp' : a with
          | nil => simp [hp',children] at hp
          | cons q qs =>
            have hq : q∈a := by simp [hp']
            have e := width q (List.mem_filter.mp hq).1
            omega
        omega
      have hagree (p : List Bool) (hp : p∈(search E τ cap h (children a)).2) :
          E (M-p.length) p=F (M-p.length) p := by
        apply agree
        simp only [search,ite_eq_left ha,List.mem_append]
        exact Or.inr hp
      have hr := ih (children a) hc hagree
      simp only [search,←keq,ite_eq_left ha]
      rw [hr]
    · simp only [search,←keq,ite_eq_right ha]

/-- Accuracy is required only on the intervals actually queried. This is the deterministic
event to which one can apply a randomized oracle's adaptive per-call error guarantees. -/
theorem find_heavy_on_trace (est : ℕ → List Bool → ℚ) (τ : ℚ) (m cap : ℕ)
    (w : List Bool → ℝ) (hτ : 0<(τ:ℝ)) (hw : ∀ p, 0≤w p)
    (hm : mass w m []≤cap*((τ:ℝ)/2))
    (he : ∀ p∈(search est τ cap m [[]]).2,
      |(est (m-p.length) p:ℝ)-mass w (m-p.length) p|≤(τ:ℝ)/4) :
    let r := search est τ cap m [[]]
    r.2.length≤1+2*cap*m ∧ (∀ p∈r.2,p.length≤m) ∧
      (∀ j∈r.1,(τ:ℝ)/2≤w j) ∧ (∀ j : List Bool, j.length=m → (τ:ℝ)≤w j → j∈r.1) := by
  classical
  have existsApprox (x : ℝ) : ∃ q : ℚ, |(q:ℝ)-x| ≤ (τ:ℝ)/4 := by
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show x-(τ:ℝ)/4<x+(τ:ℝ)/4 by linarith)
    exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  choose approx good using existsApprox
  let reference (h : ℕ) (p : List Bool) :=
    if h=m-p.length ∧ p∈(search est τ cap m [[]]).2 then est h p else approx (mass w h p)
  have valid (h : ℕ) (p : List Bool) : |(reference h p:ℝ)-mass w h p|≤(τ:ℝ)/4 := by
    dsimp only [reference]
    split <;> rename_i hz
    · obtain ⟨rfl,hp⟩ := hz
      exact he p hp
    · exact good _
  have same := trace_congr est reference τ cap m m [[]] (by simp) (fun p hp => by simp [reference,hp])
  rw [same]
  exact find_heavy_addresses reference τ m cap w hτ hw hm valid

end Qatlib.Papers.Influence26.OracleCompletion.HeavySearch
