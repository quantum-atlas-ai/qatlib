/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFramedMachine

@[expose] public section

/-!
# Run the complete endpoint description on standard input and output tapes

Each boundary preserves the original stage data. The final machine
halts with one self-describing address and matrix-entry stream.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame

/-- A tape state specified by its named words, with other tapes empty. -/
private def words {K A : Type} [DecidableEq K] : List (K × List A) → K → List A
  | [] => fun _ => []
  | (p, w) :: ws => fun k => (if k = p then w else []) ++ words ws k

/-- Concatenated tape assignments concatenate their words pointwise. -/
private theorem words_append {K A : Type} [DecidableEq K] (xs ys : List (K × List A)) (k : K) :
    words (xs ++ ys) k = words xs k ++ words ys k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p, w⟩
    simp [words, ih, List.append_assoc]

/-- Assignment order is immaterial at two distinct ports. -/
private theorem words_swap {K A : Type} [DecidableEq K] {p q : K}
    (hpq : p ≠ q) (v w : List A) (tail : List (K × List A)) :
    words ((p, v) :: (q, w) :: tail) = words ((q, w) :: (p, v) :: tail) := by
  funext k
  by_cases h₀ : k = p
  · subst k
    simp [words, hpq]
  by_cases h₁ : k = q
  · subst k
    simp [words, Ne.symm hpq]
  · simp [words, h₀, h₁]

/-- The unused raw tape layout retains the original decidable wire-stack equality. -/
private instance : DecidableEq (RawCoeffCompiler.RawExtra ⊕ Bool) := by
  letI : DecidableEq NativeNorm.Stack := NativeNorm.machine.kDecidableEq
  change DecidableEq ((NativeNorm.Stack ⊕ (Fin 4 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Unit))) ⊕ Bool)
  infer_instance

/-- A boundary configuration with the original reset memory. -/
private def flat {g : ℕ} (l : Option Label) (ws : List (Tape × List (Symbol g))) : (machine g).Cfg :=
  ⟨l, reset, words ws⟩

/-- In an input configuration the binary word occupies its designated tape. -/
private theorem raw_init_words (b : List Bool) :
    (initList RawCompiler.machine b).stk = words [⟨RawCompiler.machine.k₀, b⟩] := by
  funext k
  by_cases hk : k = RawCompiler.machine.k₀
  · subst k
    simp [initList, words]
  · simp [initList, words, hk]

/-- In a terminal configuration the binary word occupies the designated output tape. -/
private theorem raw_halt_words (b : List Bool) :
    (haltList RawCompiler.machine b).stk = words [⟨RawCompiler.machine.k₁, b⟩] := by
  funext k
  by_cases hk : k = RawCompiler.machine.k₁
  · subst k
    simp [haltList, words]
  · simp [haltList, words, hk]

/-- An embedding relabels and encodes each populated tape word. -/
private theorem embed_words {K J E A B : Type} [DecidableEq K] [DecidableEq J] [DecidableEq E]
    (encode : A → B) (order : J ≃ K ⊕ E) (localWords : List (K × List A))
    (extraWords : List (E × List B)) :
    ClockTape.tapes encode order (words localWords) (words extraWords) =
      words ((localWords.map fun (k, w) => (order.symm (.inl k), w.map encode)) ++
        (extraWords.map fun (k, w) => (order.symm (.inr k), w))) := by
  funext j
  have heq (x : K ⊕ E) : (j = order.symm x) ↔ order j = x := by
    constructor
    · intro h
      rw [h, order.apply_symm_apply]
    · intro h
      exact order.injective (h.trans (order.apply_symm_apply x).symm)
  cases h : order j with
  | inl k =>
    have hlocal : ((words localWords k).map encode) =
        words (localWords.map fun (i, w) => (order.symm (.inl i), w.map encode)) j := by
      induction localWords with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨p,w⟩
        by_cases hp : k = p <;> simp [words, heq, h, hp] at ih ⊢ <;> simp [ih]
    have hextra : words (extraWords.map fun (i, w) => (order.symm (.inr i), w)) j = [] := by
      induction extraWords with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨p,w⟩
        simpa [words, heq, h] using ih
    simp only [ClockTape.tapes, h, Sum.elim_inl]
    rw [words_append, ← hlocal, hextra, List.append_nil]
  | inr k =>
    have hlocal : words (localWords.map fun (i, w) => (order.symm (.inl i), w.map encode)) j = [] := by
      induction localWords with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨p,w⟩
        simpa [words, heq, h] using ih
    have hextra : words extraWords k =
        words (extraWords.map fun (i, w) => (order.symm (.inr i), w)) j := by
      induction extraWords with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨p,w⟩
        by_cases hp : k = p <;> simp [words, heq, h, hp] at ih ⊢ <;> simp [ih]
    simp only [ClockTape.tapes, h, Sum.elim_inr]
    rw [words_append, hlocal, ← hextra, List.nil_append]

/-- The original tags are the sole populated auxiliary wire-stage tape. -/
private theorem raw_spectator_words {g : ℕ} (tags : List (Fin g)) :
    rawSpectators tags =
      words [((.inl .tags : RawCoeffCompiler.StencilExtra ⊕ Bool), tags.map tagSymbol)] := by
  funext k
  rcases k with k | b
  · cases k <;> simp [rawSpectators, words]
  · cases b <;> rfl

/-- The saved address copy is the sole populated auxiliary stencil-stage tape. -/
private theorem stencil_spectator_words {g : ℕ} (address : List Bool) :
    stencilSpectators (g := g) address =
      words [((.inr true : RawCoeffCompiler.RawExtra ⊕ Bool), address.map RawCoeffCompiler.rawEncode)] := by
  funext k
  rcases k with k | b
  · rfl
  · cases b <;> simp [stencilSpectators, words]

/-- The raw initial phase sees exactly the wire and gate-label inputs. -/
private theorem raw_initial {g : ℕ} (b : List Bool) (tags : List (Fin g)) :
    rawCfg (initList RawCompiler.machine b) tags =
      flat (some (.inl RawCompiler.machine.main))
        [(inputTape, b.map RawCoeffCompiler.rawEncode), (labelTape, tags.map tagSymbol)] := by
  unfold rawCfg ClockTape.configuration liftMemCfg flat
  congr 1
  rw [raw_init_words, raw_spectator_words, embed_words]
  rfl

/-- The raw stage hands off its exact output and the untouched gate labels. -/
private theorem raw_terminal {g : ℕ} (b : List Bool) (tags : List (Fin g)) :
    rawCfg (haltList RawCompiler.machine b) tags =
      flat (some (transferLabel .copy false))
        [(addressTape, b.map RawCoeffCompiler.rawEncode), (labelTape, tags.map tagSymbol)] := by
  unfold rawCfg ClockTape.configuration liftMemCfg flat
  congr 1
  rw [raw_halt_words, raw_spectator_words, embed_words]
  rfl

/-- The stencil stage starts with its original compiled bits and gate labels. -/
private theorem stencil_input_words {g : ℕ} (b : List Bool) (tags : List (Fin g)) :
    (StencilCompiler.scanCfg (StencilMachine.cfg (some (StencilMachine.reading true 0))
      (b.map Sum.inl) (tags.map StencilMachine.tag) [] [])).stk =
      words [((.inl .bits : StencilCompiler.Tape), b.map RawCoeffCompiler.rawEncode),
        (.inl .tags, tags.map tagSymbol)] := by
  funext k
  rcases k with k | k
  · cases k <;> simp [words, StencilCompiler.scanCfg, ClockTape.configuration,
      ClockTape.tapes, liftMemCfg, StencilMachine.cfg, StencilMachine.contents,
      List.map_map, Function.comp_def, RawCoeffCompiler.rawEncode, tagSymbol]
  · cases k <;> rfl

/-- The stencil emitter leaves only its coefficient output word when halted. -/
private theorem stencil_halt_words {g : ℕ} (cs : List (ClockCoefficient (Fin g))) :
    (haltList (StencilCompiler.machine g) (cs.map Sum.inr)).stk =
      words [((.inr true : StencilCompiler.Tape), cs.map Sum.inr)] := by
  funext k
  by_cases hk : k = (.inr true : StencilCompiler.Tape)
  · subst k
    simp [haltList, words]
  · simp [haltList, words, hk]

/-- Address copying leaves both the scanner's original bits and the output copy intact. -/
private theorem stencil_initial {g : ℕ} (b : List Bool) (tags : List (Fin g)) :
    stencilCfg (StencilCompiler.scanCfg (StencilMachine.cfg (some (StencilMachine.reading true 0))
      (b.map Sum.inl) (tags.map StencilMachine.tag) [] [])) b =
    flat (some (transferDone .copy))
      [(addressTape, b.map RawCoeffCompiler.rawEncode), (labelTape, tags.map tagSymbol),
        (savedTape, b.map RawCoeffCompiler.rawEncode)] := by
  unfold stencilCfg ClockTape.configuration liftMemCfg flat
  congr 1
  rw [stencil_input_words, stencil_spectator_words, embed_words]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_id]
  rfl

/-- The terminal frame phase receives the saved addresses and the emitted coefficients. -/
private theorem stencil_terminal {g : ℕ} (b : List Bool) (cs : List (ClockCoefficient (Fin g))) :
    stencilCfg (haltList (StencilCompiler.machine g) (cs.map Sum.inr)) b =
    flat (some (transferLabel .frame false))
      [(savedTape, b.map RawCoeffCompiler.rawEncode), (outputTape, cs.map Sum.inr)] := by
  unfold stencilCfg ClockTape.configuration liftMemCfg flat
  congr 1
  rw [stencil_halt_words, stencil_spectator_words, embed_words]
  funext k
  change words [(outputTape, (cs.map Sum.inr).map id), (savedTape, b.map RawCoeffCompiler.rawEncode)] k = _
  have h := words_swap (by decide : outputTape ≠ savedTape) (cs.map Sum.inr)
    (b.map RawCoeffCompiler.rawEncode) []
  simpa only [List.map_id] using congrFun h k

/-- The transfer's three local stack words appear at their named physical tapes. -/
private theorem transfer_view {g : ℕ} (p : Transfer) (ext : Tape → List (Symbol g))
    (l : Option Bool) (s q d : List (Symbol g)) :
    transferCfg p ext (ClockPrefix.cfg l s q d) =
      ⟨some (l.elim (transferDone p) (transferLabel p)), reset,
        ClockTape.overlay (transferTapes p) (ClockPrefix.tapes s q d) ext⟩ := by
  unfold transferCfg ClockTape.configuration liftMemCfg ClockPrefix.cfg
  congr 1
  exact ClockTape.tapes_three (transferTapes p) (transfer_injective p) _ _

/-- Tape assignments outside the selected transfer ports survive unchanged. -/
private theorem transfer_flat {g : ℕ} (p : Transfer) (other : List (Tape × List (Symbol g)))
    (hother : ∀ w ∈ other, ∀ i, w.1 ≠ transferTapes p i)
    (l : Option Bool) (s q d : List (Symbol g)) :
    transferCfg p (words other) (ClockPrefix.cfg l s q d) =
      flat (some (l.elim (transferDone p) (transferLabel p)))
        ([(transferTapes p 0, s), (transferTapes p 1, q), (transferTapes p 2, d)] ++ other) := by
  rw [transfer_view]
  unfold flat
  congr 1
  have he (i : Fin 3) : words other (transferTapes p i) = [] := by
    induction other with
    | nil => rfl
    | cons a as ih =>
      have hn := (hother a List.mem_cons_self i).symm
      have ha := ih (fun w hw => hother w (List.mem_cons_of_mem a hw))
      rcases a with ⟨port, word⟩
      simpa [words, hn] using ha
  have h₀₁ : transferTapes p 0 ≠ transferTapes p 1 :=
    fun h => (by decide : (0 : Fin 3) ≠ 1) (transfer_injective p h)
  have h₀₂ : transferTapes p 0 ≠ transferTapes p 2 :=
    fun h => (by decide : (0 : Fin 3) ≠ 2) (transfer_injective p h)
  have h₁₂ : transferTapes p 1 ≠ transferTapes p 2 :=
    fun h => (by decide : (1 : Fin 3) ≠ 2) (transfer_injective p h)
  have ht₀ : ClockPrefix.tapes s q d 0 = s := rfl
  have ht₁ : ClockPrefix.tapes s q d 1 = q := rfl
  have ht₂ : ClockPrefix.tapes s q d 2 = d := rfl
  funext k
  rw [words_append]
  by_cases h₀ : k = transferTapes p 0
  · subst k
    rw [he 0]
    simp [ClockTape.overlay, words, ht₀, h₀₁, h₀₂]
  by_cases h₁ : k = transferTapes p 1
  · subst k
    rw [he 1]
    simp [ClockTape.overlay, words, ht₁, h₀₁.symm, h₁₂]
  by_cases h₂ : k = transferTapes p 2
  · subst k
    rw [he 2]
    simp [ClockTape.overlay, words, ht₂, h₀₂.symm, h₁₂.symm]
  · simp [ClockTape.overlay, words, h₀, h₁, h₂]

/-- The tape-copy configuration has the same words as the generic transfer view. -/
private theorem copy_cfg {g : ℕ} (l : Option Bool) (s q d : List (Symbol g)) :
    ClockCopy.cfg l s q d = ClockPrefix.cfg l s q d := rfl

/-- The source input and final framed output occupy exactly one native tape each. -/
private theorem input_at {g : ℕ} (s : List (Symbol g)) :
    initList (machine g) s = flat (some (transferLabel .load false)) [(inputTape,s)] := by
  unfold initList flat
  congr 1
  funext k
  by_cases hk : k = inputTape
  · subst k
    simp [words]
  · simp [words, hk]

/-- The framed output configuration leaves exactly the designated output tape populated. -/
private theorem output_at {g : ℕ} (s : List (Symbol g)) :
    haltList (machine g) s = flat none [(outputTape, s)] := by
  unfold haltList flat
  congr 1
  funext k
  by_cases hk : k = outputTape
  · subst k
    simp [words]
  · simp [words, hk]

/-- On valid input the loader moves exactly the symbol-tag prefix into the label tape. -/
theorem load_stage {g : ℕ} (keys : List WirePair) (tags : List (Fin g)) :
    At (2 * tags.length + 2) (initList (machine g) (inputWord keys tags))
      (rawCfg (initList RawCompiler.machine (inputCode keys)) tags) := by
  have hp : ∀ x ∈ tags.map tagSymbol, isTag x = true := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have hs : ((inputCode keys).map (RawCoeffCompiler.rawEncode (g := g))).head?.any isTag = false := by
    cases inputCode keys <;> rfl
  have hrest : ∀ w ∈ ([] : List (Tape × List (Symbol g))),
      ∀ i, w.1 ≠ transferTapes .load i := by simp
  have h := transfer_stage .load (words [])
    (ClockPrefix.runs fallback isTag (tags.map tagSymbol)
      ((inputCode keys).map RawCoeffCompiler.rawEncode) [] hp hs)
  rw [List.length_map, List.append_nil, transfer_flat .load [] hrest, transfer_flat .load [] hrest] at h
  rw [input_at, raw_initial]
  simpa [inputWord, flat, words, transferTapes, transferDone] using h

/-- The address copy runs at its actual raw-to-stencil phase boundary. -/
theorem duplicate_stage {g : ℕ} (b : List Bool) (tags : List (Fin g)) :
    At (2 * b.length + 2) (rawCfg (haltList RawCompiler.machine b) tags)
      (stencilCfg (StencilCompiler.scanCfg (StencilMachine.cfg (some (StencilMachine.reading true 0))
        (b.map Sum.inl) (tags.map StencilMachine.tag) [] [])) b) := by
  let external : List (Tape × List (Symbol g)) := [(labelTape, tags.map tagSymbol)]
  have hrest : ∀ w ∈ external, ∀ i, w.1 ≠ transferTapes .copy i := by
    intro w hw i
    have hw' : w = (labelTape, tags.map tagSymbol) := by simpa [external] using hw
    subst w
    change labelTape ≠ transferTapes .copy i
    fin_cases i <;> decide
  have h := transfer_stage .copy (words external)
    (ClockCopy.runs fallback (b.map RawCoeffCompiler.rawEncode) [])
  rw [List.length_map, List.append_nil, copy_cfg, copy_cfg,
    transfer_flat .copy external hrest, transfer_flat .copy external hrest] at h
  rw [raw_terminal, stencil_initial]
  let bits := b.map (RawCoeffCompiler.rawEncode (g := g))
  let labels := tags.map tagSymbol
  have h' : At (2 * b.length + 2)
      (flat (some (transferLabel .copy false)) [(addressTape, bits), (labelTape, labels)])
      (flat (some (transferDone .copy)) [(addressTape, bits), (savedTape, bits), (labelTape, labels)]) := by
    simpa [flat, words, transferTapes, external, bits, labels] using h
  have hswap : flat (some (transferDone .copy)) [(addressTape, bits), (savedTape, bits), (labelTape, labels)] =
      flat (some (transferDone .copy)) [(addressTape, bits), (labelTape, labels), (savedTape, bits)] := by
    unfold flat
    congr 1
    funext k
    have hword := congrFun (words_swap (by decide : savedTape ≠ labelTape) bits labels []) k
    exact congrArg (fun w => (if k = addressTape then bits else []) ++ w) hword
  exact hswap ▸ h'

/-- Merge the saved addresses and coefficients, then halt with the standard single output tape. -/
theorem frame_stage {g : ℕ} (b : List Bool) (cs : List (ClockCoefficient (Fin g))) :
    At (2 * b.length + 3) (stencilCfg (haltList (StencilCompiler.machine g) (cs.map Sum.inr)) b)
      (haltList (machine g) (outputWord b cs)) := by
  have hrest : ∀ w ∈ ([] : List (Tape × List (Symbol g))),
      ∀ i, w.1 ≠ transferTapes .frame i := by simp
  have h := transfer_stage .frame (words [])
    (ClockPrefix.runs fallback (fun _ => true) (b.map RawCoeffCompiler.rawEncode)
      [] (cs.map Sum.inr) (fun _ _ => rfl) rfl)
  rw [List.length_map, List.append_nil, transfer_flat .frame [] hrest, transfer_flat .frame [] hrest] at h
  rw [stencil_terminal, output_at]
  have h' : At (2 * b.length + 2)
      (flat (some (transferLabel .frame false))
        [(savedTape, b.map RawCoeffCompiler.rawEncode), (outputTape, cs.map Sum.inr)])
      (flat (some (transferDone .frame)) [(outputTape, outputWord b cs)]) := by
    simpa [flat, words, transferTapes, outputWord] using h
  have stop : At 1 (flat (some (transferDone .frame)) [(outputTape, outputWord b cs)])
      (flat none [(outputTape, outputWord b cs)]) := rfl
  exact h'.append stop

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
