/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf380
public import Cryptids.Semantics.Zf393.Backend

/-!
# Root-entry characterisation for `zf_380`

`zf_380` started at `main().0` (`State 97`) on any canonical root tape
`1 · 0^slot · encodeRegs pre · regsTape (0^11)` (with `pre ≠ []` and `slot ≥ 19`) halts iff the
11-register call-stack machine `Zf393RegHalts` halts. This is the bootstrap-independent part of
`zf_380`'s semantics: any machine whose bootstrap reaches such a configuration and then runs the
`zf_380` post-boot states is halting-equivalent to `zf_380`.
-/

@[expose] public section

namespace ConjectureMachines.ZfRootEntry

open Turing (Dir)
open StateTransition ConjectureMachines
open ConjectureMachines.Zf393
open ConjectureMachines.Zf393.Layer1
open ConjectureMachines.Semantics.Riemann.Layer1
  (nSteps nSteps_bind_eq nSteps_add nSteps_of_halt mem_eval_iff_nSteps encodeRegs regsTape)

set_option maxRecDepth 200000

section GenericPrefix

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]

/-- `Zf393Inv` holds for the initial register configuration in every slot `≥ 19`. -/
theorem zf393Inv_init_of_le {slot : ℕ} (hslot : 19 ≤ slot) : Zf393Inv slot zf393RegInit :=
  ⟨zf393Inv_init.1, zf393Inv_init.2.1, zf393Inv_init.2.2.1,
    le_trans zf393Inv_init.2.2.2 hslot⟩

/-- Slot-generic version of `Zf393.Layer1.halts_from_rootCfg_iff`. -/
theorem halts_from_rootCfg_slot_iff {slot₀ : ℕ} (hslot : 19 ≤ slot₀) :
    (∃ ch T, nSteps zf393 T (rootCfg pre slot₀ [] (List.replicate 11 0)) = some ch ∧
      step zf393 ch = none) ↔ Zf393RegHalts := by
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf393RegHalts ∨ ∃ slot s c, n ≤ s ∧
        zf393RegNSteps n zf393RegInit = some c ∧ Zf393Inv slot c ∧
        nSteps zf393 s (rootCfg pre slot₀ [] (List.replicate 11 0)) =
          some (rootCfg pre slot c.ip c.regs) := by
      intro n
      induction n with
      | zero =>
        exact Or.inr ⟨slot₀, 0, zf393RegInit, le_refl 0, rfl, zf393Inv_init_of_le hslot, rfl⟩
      | succ n ih =>
        rcases ih with hReg | ⟨slot, s, c, hns, hreg, hinv, hsteps⟩
        · exact Or.inl hReg
        · have hsim := tm_simulates_zf393RegStep (pre := pre) hinv
          rcases hst : zf393RegStep c with _ | c'
          · exact Or.inl ⟨n, c, hreg, hst⟩
          · rw [hst] at hsim
            obtain ⟨slot', ds, hds1, hinv', hds⟩ := hsim
            exact Or.inr ⟨slot', s + ds, c', by omega,
              zf393RegNSteps_snoc n zf393RegInit c c' hreg hst,
              hinv', nSteps_bind_eq hsteps hds⟩
    rcases hinf (T + 1) with hReg | ⟨slot, s, c, hTs, _, _, hsteps⟩
    · exact hReg
    · have hsplit : s = T + (s - T) := by omega
      rw [hsplit, nSteps_add, hT, Option.bind_some, nSteps_of_halt hhalt (by omega)] at hsteps
      cases hsteps
  · rintro ⟨n, c, hn, hnone⟩
    obtain ⟨slot, s₁, hinv, hs₁⟩ :=
      tm_simulates_zf393RegNSteps_from (pre := pre) n slot₀ zf393RegInit c
        (zf393Inv_init_of_le hslot) hn
    have hsim := tm_simulates_zf393RegStep (pre := pre) hinv
    rw [hnone] at hsim
    obtain ⟨s₂, ch, hs₂, hch⟩ := hsim
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq hs₁ hs₂, hch⟩

end GenericPrefix

/-- The tape of the canonical root configuration with an empty instruction pointer. -/
def rootTape (pre : List ℕ) (slot : ℕ) : Tape (Fin 2) :=
  (rootCfg pre slot [] (List.replicate 11 0)).tape

theorem rootTape_eq (pre : List ℕ) (s : ℕ) :
    rootTape pre (s + 2) =
      Tape.mk' LB01 (((ListBlank.append (List.replicate s 0 ++ encodeRegs pre)
        (regsTape (List.replicate 11 0))).cons 0).cons 0) := by
  simp only [rootTape, rootCfg, List.length_nil, Nat.sub_zero, List.nil_append,
    List.replicate_succ, List.cons_append]
  rfl

/-- `zf_380` at `main().0` (`State 97`) on a canonical root tape halts iff `Zf393RegHalts`. -/
theorem zf380_halts_from_root_iff (pre : List ℕ) [Fact (pre ≠ [])] (s : ℕ) (hs : 17 ≤ s) :
    (eval (step Machines.zf380) ⟨97, rootTape pre (s + 2)⟩).Dom ↔ Zf393RegHalts := by
  have hrel : Zf380.Rel (rootCfg pre (s + 2) [] (List.replicate 11 0))
      ⟨97, rootTape pre (s + 2)⟩ := by
    have ht : (rootCfg pre (s + 2) [] (List.replicate 11 0)).tape = rootTape pre (s + 2) := rfl
    have hq : (rootCfg pre (s + 2) [] (List.replicate 11 0)).state = 99 := rfl
    refine ⟨?_, ?_⟩
    · rw [ht, hq, rootTape_eq]
      simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]
      decide
    · rw [ht, hq, rootTape_eq]
      simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]
      rfl
  rw [tr_eval_dom' Zf380.respects hrel, ← halts_from_rootCfg_slot_iff (pre := pre)
    (slot₀ := s + 2) (by omega), Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]

section Renaming

variable {n m : ℕ}

/-- Configurations related by a state renaming `σ` restricted to states satisfying `post`. -/
def RenRel (post : Fin n → Bool) (σ : Fin n → Fin m) (c : Cfg n 2) (d : Cfg m 2) : Prop :=
  post c.state = true ∧ d = ⟨σ c.state, c.tape⟩

/-- If `M₂` agrees with `M₁` up to the renaming `σ` on a `post`-closed set of states, then
`M₂` simulates `M₁` step by step on that set. -/
theorem renRel_respects (M₁ : Machine n 2) (M₂ : Machine m 2) (post : Fin n → Bool)
    (σ : Fin n → Fin m)
    (htr : ∀ q a, post q = true →
      M₂.transition (σ q) a = (M₁.transition q a).map fun x => (x.1, x.2.1, σ x.2.2))
    (hclosed : ∀ q a x, post q = true → M₁.transition q a = some x → post x.2.2 = true) :
    Respects (step M₁) (step M₂) (RenRel post σ) := by
  rintro ⟨q, T⟩ d ⟨hq, rfl⟩
  have h2 := htr q T.head hq
  rcases e : M₁.transition q T.head with _ | ⟨w, dir, q'⟩
  · simp only [step, e, Option.map_none]
    simp only [e, Option.map_none] at h2
    change (M₂.transition (σ q) T.head).map _ = none
    rw [h2]; rfl
  · have hq' : post q' = true := hclosed q T.head (w, dir, q') hq e
    simp only [step, e, Option.map_some]
    refine ⟨⟨σ q', (T.write w).move dir⟩, ⟨hq', rfl⟩, Relation.TransGen.single ?_⟩
    simp only [e, Option.map_some] at h2
    change _ ∈ (M₂.transition (σ q) T.head).map _
    rw [h2]; rfl

end Renaming

end ConjectureMachines.ZfRootEntry
