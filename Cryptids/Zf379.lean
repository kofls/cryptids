/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry

/-!
# Zf379

379-state Turing machine halting-equivalent to the 380-state ZF consistency machine `zf_380`
(and hence to Andrew Wade's 393-state machine `zf_393` and ZF inconsistency).

## Mechanism

`zf_380` dedicates 7 states (`0..4`, `65`, `66`) exclusively to bootstrapping the initial tape
and 373 states (`5..64`, `67..379`) to the post-bootstrap register machine. `zf_379` replaces
those 7 bootstrap states with a 6-state bootstrap (`0..5`) that runs for `2,264` steps and exits
into `6.break.0` (`State 62`, corresponding to `zf_380` `State 61`), which erases the 8-cell
left unary block, writes the root marker `1`, and enters `main().0` (`State 96`, corresponding
to `zf_380` `State 97`) at step `2,293` on the canonical root configuration
`rootCfg (1 :: List.replicate 16 0) 20 [] (List.replicate 11 0)`.

Because the remaining 373 states of `zf_379` (`6..378`) are an exact state renaming of the 373
post-bootstrap states of `zf_380` (`5..64`, `67..379`), halting equivalence follows directly from
the bootstrap-independent root-entry theorem `ZfRootEntry.zf380_halts_from_root_iff`.
-/

@[expose] public section

namespace ConjectureMachines.Zf379

open Turing (Dir)
open StateTransition Machines
open Zf380 (nSteps nSteps_eval_dom cfgOfFast stepFast runFast nSteps_of_runFast
  init_eq_cfgOfFast default_cons_zero)
open Zf393 (bitOfBool LB01)
open ZfRootEntry (rootTape rootTape_eq zf380_halts_from_root_iff RenRel renRel_respects)

/-- 380-state ZF consistency reference machine (`zf_380`). -/
abbrev reference : BundledMachine 2 := Machines.zf380.bundle

/-- 379-state ZF consistency candidate machine (`zf_379`). -/
abbrev candidate : BundledMachine 2 := Machines.zf379.bundle

/-- Unbundled 380-state reference machine. -/
abbrev refM : Machine 380 2 := Machines.zf380

/-- Unbundled 379-state candidate machine. -/
abbrev candM : Machine 379 2 := Machines.zf379

theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

/-!
## 1. Fast 2,293-Step Bootstrap Verification
-/

/-- The 19 states visited during the 2,293-step bootstrap (`0..5`, `62`, `65`, `52..61`, `96`). -/
inductive BootState where
  | b0 | b1 | b2 | b3 | b4 | b5
  | b52 | b53 | b54 | b55 | b56 | b57 | b58 | b59 | b60 | b61 | b62 | b65 | b96
  deriving DecidableEq, Repr

/-- Embedding of `BootState` into `Fin 379`. -/
def stateOfBoot : BootState → Fin 379
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3 | .b4 => 4 | .b5 => 5
  | .b52 => 52 | .b53 => 53 | .b54 => 54 | .b55 => 55 | .b56 => 56
  | .b57 => 57 | .b58 => 58 | .b59 => 59 | .b60 => 60 | .b61 => 61
  | .b62 => 62 | .b65 => 65 | .b96 => 96

/-- Fast right move on `Bool`-list half-tapes. -/
def stepBootR (q' : BootState) (w : Bool) (L R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match R with
  | [] => some (q', w :: L, false, [])
  | r :: rs => some (q', w :: L, r, rs)

/-- Fast left move on `Bool`-list half-tapes. -/
def stepBootL (q' : BootState) (w : Bool) (L R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match L with
  | [] => some (q', [], false, w :: R)
  | l :: ls => some (q', ls, l, w :: R)

/-- One bootstrap step for `zf_379` up to `main().0` (`State 96`). -/
def stepBoot (q : BootState) (L : List Bool) (h : Bool) (R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match q, h with
  | .b0, false  => stepBootR .b1 true L R
  | .b0, true   => stepBootL .b2 true L R
  | .b1, false  => stepBootL .b3 true L R
  | .b1, true   => stepBootR .b1 true L R
  | .b2, false  => stepBootL .b0 true L R
  | .b2, true   => stepBootR .b2 false L R
  | .b3, false  => stepBootL .b4 false L R
  | .b3, true   => stepBootL .b3 false L R
  | .b4, false  => stepBootL .b5 false L R
  | .b4, true   => stepBootL .b62 false L R
  | .b5, false  => stepBootR .b5 true L R
  | .b5, true   => stepBootR .b2 true L R
  | .b52, false => stepBootL .b53 false L R
  | .b52, true  => stepBootL .b65 true L R
  | .b53, false => stepBootL .b54 false L R
  | .b53, true  => stepBootL .b65 true L R
  | .b54, false => stepBootL .b55 false L R
  | .b54, true  => stepBootL .b65 true L R
  | .b55, false => stepBootL .b56 false L R
  | .b55, true  => stepBootL .b65 true L R
  | .b56, false => stepBootL .b57 false L R
  | .b56, true  => stepBootL .b65 true L R
  | .b57, false => stepBootL .b58 false L R
  | .b57, true  => stepBootL .b65 true L R
  | .b58, false => stepBootL .b59 false L R
  | .b58, true  => stepBootL .b65 true L R
  | .b59, false => stepBootL .b60 false L R
  | .b59, true  => stepBootL .b65 true L R
  | .b60, false => stepBootR .b61 false L R
  | .b60, true  => stepBootL .b65 true L R
  | .b61, false => stepBootR .b61 false L R
  | .b61, true  => stepBootR .b96 true L R
  | .b62, false => stepBootL .b65 true L R
  | .b62, true  => stepBootL .b62 false L R
  | .b65, false => stepBootL .b52 false L R
  | .b65, true  => stepBootL .b65 true L R
  | .b96, _     => none

/-- Iterate `stepBoot` for `n` steps. -/
def runBoot : ℕ → BootState → List Bool → Bool → List Bool →
    Option (BootState × List Bool × Bool × List Bool)
  | 0, q, L, h, R => some (q, L, h, R)
  | n + 1, q, L, h, R =>
    match stepBoot q L h R with
    | none => none
    | some (q', L', h', R') => runBoot n q' L' h' R'

theorem stepFast_of_stepBoot {q q' : BootState} {L L' : List Bool} {h h' : Bool}
    {R R' : List Bool} (hs : stepBoot q L h R = some (q', L', h', R')) :
    stepFast candM (stateOfBoot q) (L.map bitOfBool) (bitOfBool h) (R.map bitOfBool) =
      some (stateOfBoot q', L'.map bitOfBool, bitOfBool h', R'.map bitOfBool) := by
  cases q <;> cases h <;> simp only [stepBoot] at hs
  all_goals try cases hs
  all_goals
    cases L <;> cases R <;>
    simp only [stepBootR, stepBootL, Option.some.injEq, Prod.mk.injEq] at hs <;>
    rcases hs with ⟨rfl, rfl, rfl, rfl⟩ <;>
    rfl

theorem runFast_of_runBoot (n : ℕ) {q q' : BootState} {L L' : List Bool} {h h' : Bool}
    {R R' : List Bool} (hr : runBoot n q L h R = some (q', L', h', R')) :
    runFast candM n (stateOfBoot q) (L.map bitOfBool) (bitOfBool h) (R.map bitOfBool) =
      some (stateOfBoot q', L'.map bitOfBool, bitOfBool h', R'.map bitOfBool) := by
  induction n generalizing q L h R with
  | zero =>
    simp only [runBoot, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl, rfl⟩
    rw [runFast]
  | succ n ih =>
    simp only [runBoot] at hr
    rcases hst : stepBoot q L h R with _ | ⟨q1, L1, h1, R1⟩
    · rw [hst] at hr; cases hr
    · rw [hst] at hr
      rw [runFast, stepFast_of_stepBoot hst]
      exact ih hr

/-- The 17-block prefix `[1] ++ [0]^16` generated by `zf_379`'s bootstrap before the 11 zero
registers. -/
def prefix17 : List ℕ :=
  1 :: List.replicate 16 0

instance : Fact (prefix17 ≠ []) := ⟨by decide⟩

/-- Tape left-half at `t = 2293` (`1` followed by ten `0`s). -/
def bootL2293 : List Bool :=
  true :: List.replicate 10 false

/-- Tape right-half (after the head `0`) at `t = 2293` (`19` zeros followed by `encodeRegs prefix17`
and the 11 zero registers, omitting the trailing blank `0`). -/
def bootR2293 : List Bool :=
  List.replicate 19 false ++ [true, true, false] ++
    (List.replicate 26 [true, false]).flatten ++ [true]

set_option maxRecDepth 200000 in
theorem boot_2293 :
    runBoot 2293 .b0 [] false [] = some (.b96, bootL2293, false, bootR2293) := by
  rfl

theorem append_replicate_zero_default (n : ℕ) :
    ListBlank.append (List.replicate n (0 : Fin 2)) default = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, ListBlank.append, ih, default_cons_zero]

theorem bootCfg_eq_rootTape :
    cfgOfFast (96 : Fin 379) (bootL2293.map bitOfBool) 0 (bootR2293.map bitOfBool) =
      ⟨96, rootTape prefix17 20⟩ := by
  have hL : ListBlank.append (bootL2293.map bitOfBool) default = LB01 := by
    have hmap : bootL2293.map bitOfBool = 1 :: List.replicate 10 0 := by decide
    rw [hmap]
    simp only [ListBlank.append, append_replicate_zero_default]
  have hR_bits :
      bootR2293.map bitOfBool ++ [0] =
        (List.replicate 19 (0 : Fin 2) ++
          ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs prefix17) ++
          ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs (List.replicate 11 0) := by
    decide
  have hR : ListBlank.append (bootR2293.map bitOfBool) default =
      (ListBlank.append (List.replicate 18 (0 : Fin 2) ++
        ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs prefix17)
        (ConjectureMachines.Semantics.Riemann.Layer1.regsTape (List.replicate 11 0))).cons 0 := by
    have h0 : ListBlank.append (bootR2293.map bitOfBool) default =
        ListBlank.append (bootR2293.map bitOfBool ++ [0]) default := by
      rw [ListBlank.append_assoc]
      simp [ListBlank.append]
    rw [h0, hR_bits]
    simp only [ConjectureMachines.Semantics.Riemann.Layer1.regsTape,
      ← ListBlank.append_assoc, List.append_assoc, List.replicate_succ, List.cons_append]
    rfl
  simp only [cfgOfFast, rootTape_eq (s := 18), hL, hR]

theorem boot_cand :
    nSteps candM 2293 init = some ⟨96, rootTape prefix17 20⟩ := by
  rw [init_eq_cfgOfFast, nSteps_of_runFast]
  have h0 : (0 : Fin 379) = stateOfBoot .b0 := rfl
  have hL : ([] : List (Fin 2)) = [].map bitOfBool := rfl
  have hh : (0 : Fin 2) = bitOfBool false := rfl
  have hrun := runFast_of_runBoot 2293 (q := .b0) (L := []) (h := false) (R := []) boot_2293
  rw [h0, hL, hh, hrun, Option.map_some]
  exact congrArg some bootCfg_eq_rootTape

/-!
## 2. Exact Post-Bootstrap State-Renaming Bisimulation (`zf_380` ↔ `zf_379`)
-/

/-- The 373 post-bootstrap states of `zf_380` (`5..64`, `67..379`). -/
def post380 (q : Fin 380) : Bool :=
  decide (5 ≤ q.val ∧ q.val ≠ 65 ∧ q.val ≠ 66)

/-- Renaming from the 373 post-bootstrap states of `zf_380` onto `6..378` of `zf_379`. -/
def sigma380 (q : Fin 380) : Fin 379 :=
  if h : q.val ≤ 64 then ⟨q.val + 1, by omega⟩ else ⟨q.val - 1, by omega⟩

/-- Linear check that every transition in a `zf_380` row stays in `post380`. -/
def rowClosed380 (row : List (Option (Fin 2 × Dir × Fin 380))) : Bool :=
  row.all fun cell =>
    match cell with
    | none => true
    | some x => post380 x.2.2

/-- Map a `zf_380` transition row along `sigma380`. -/
def mapRow380 (row : List (Option (Fin 2 × Dir × Fin 380))) :
    List (Option (Fin 2 × Dir × Fin 379)) :=
  row.map fun cell => cell.map fun x => (x.1, x.2.1, sigma380 x.2.2)

theorem listGetD_eq_getElem_of_lt {α : Type*} :
    ∀ (l : List α) (i : ℕ) (d : α) (h : i < l.length),
      listGetD l i d = l[i]'h
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, h => listGetD_eq_getElem_of_lt xs i d (Nat.lt_of_succ_lt_succ h)

theorem listGetD_map_option {α β : Type*} (f : α → β) :
    ∀ (l : List (Option α)) (i : ℕ),
      listGetD (l.map (Option.map f)) i none = (listGetD l i none).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetD_map_option f xs i

theorem listGetD_all_true {α : Type*} {p : α → Bool} {d : α} (hd : p d = true) :
    ∀ (l : List α) (i : ℕ), l.all p = true → p (listGetD l i d) = true
  | [], _, _ => hd
  | a :: _, 0, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact h.1
  | _ :: xs, i + 1, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact listGetD_all_true hd xs i h.2

set_option maxRecDepth 200000 in
theorem zf380Rows_len : zf380Rows.length = 380 := by decide

set_option maxRecDepth 200000 in
theorem zf379Rows_len : zf379Rows.length = 379 := by decide

set_option maxRecDepth 200000 in
theorem post380_block1_closed :
    ((zf380Rows.drop 5).take 60).all rowClosed380 = true := by
  decide

set_option maxRecDepth 200000 in
theorem post380_block2_closed :
    (zf380Rows.drop 67).all rowClosed380 = true := by
  decide

set_option maxRecDepth 200000 in
theorem post380_block1_map :
    (zf379Rows.drop 6).take 60 = ((zf380Rows.drop 5).take 60).map mapRow380 := by
  decide

set_option maxRecDepth 200000 in
theorem post380_block2_map :
    zf379Rows.drop 66 = (zf380Rows.drop 67).map mapRow380 := by
  decide

theorem post380_row_closed (q : Fin 380) (hq : post380 q = true) :
    rowClosed380 (listGetD zf380Rows q.val []) = true := by
  simp only [post380, decide_eq_true_eq] at hq
  have hlen : q.val < zf380Rows.length := by rw [zf380Rows_len]; exact q.isLt
  rw [listGetD_eq_getElem_of_lt zf380Rows q.val [] hlen]
  by_cases h64 : q.val ≤ 64
  · have hmem : zf380Rows[q.val]'hlen ∈ (zf380Rows.drop 5).take 60 := by
      have hk : q.val - 5 < ((zf380Rows.drop 5).take 60).length := by
        simp [zf380Rows_len]; omega
      have heq : ((zf380Rows.drop 5).take 60)[q.val - 5]'hk = zf380Rows[q.val]'hlen := by
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hk
    exact List.all_eq_true.mp post380_block1_closed _ hmem
  · have hmem : zf380Rows[q.val]'hlen ∈ zf380Rows.drop 67 := by
      have hk : q.val - 67 < (zf380Rows.drop 67).length := by
        simp [zf380Rows_len]; omega
      have heq : (zf380Rows.drop 67)[q.val - 67]'hk = zf380Rows[q.val]'hlen := by
        simp only [List.getElem_drop]
        congr 1; omega
      rw [← heq]
      exact List.getElem_mem hk
    exact List.all_eq_true.mp post380_block2_closed _ hmem

theorem post380_row_eq (q : Fin 380) (hq : post380 q = true) :
    listGetD zf379Rows (sigma380 q).val [] = mapRow380 (listGetD zf380Rows q.val []) := by
  simp only [post380, decide_eq_true_eq] at hq
  have hlen80 : q.val < zf380Rows.length := by rw [zf380Rows_len]; exact q.isLt
  have hlen79 : (sigma380 q).val < zf379Rows.length := by
    rw [zf379Rows_len]; exact (sigma380 q).isLt
  rw [listGetD_eq_getElem_of_lt zf379Rows (sigma380 q).val [] hlen79,
      listGetD_eq_getElem_of_lt zf380Rows q.val [] hlen80]
  by_cases h64 : q.val ≤ 64
  · have hk79 : q.val - 5 < ((zf379Rows.drop 6).take 60).length := by
      simp [zf379Rows_len]; omega
    have hk80 : q.val - 5 < (((zf380Rows.drop 5).take 60).map mapRow380).length := by
      simp [zf380Rows_len]; omega
    have hidx : ((zf379Rows.drop 6).take 60)[q.val - 5]'hk79 =
        (((zf380Rows.drop 5).take 60).map mapRow380)[q.val - 5]'hk80 := by
      simp only [post380_block1_map]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map] at hidx
    have hsig : (sigma380 q).val = 6 + (q.val - 5) := by
      simp only [sigma380, h64, ↓reduceDIte]; omega
    have hqeq : 5 + (q.val - 5) = q.val := by omega
    simpa only [hsig, hqeq] using hidx
  · have hk79 : q.val - 67 < (zf379Rows.drop 66).length := by
      simp [zf379Rows_len]; omega
    have hk80 : q.val - 67 < ((zf380Rows.drop 67).map mapRow380).length := by
      simp [zf380Rows_len]; omega
    have hidx : (zf379Rows.drop 66)[q.val - 67]'hk79 =
        ((zf380Rows.drop 67).map mapRow380)[q.val - 67]'hk80 := by
      simp only [post380_block2_map]
    simp only [List.getElem_drop, List.getElem_map] at hidx
    have hsig : (sigma380 q).val = 66 + (q.val - 67) := by
      simp only [sigma380, h64, ↓reduceDIte]; omega
    have hqeq : 67 + (q.val - 67) = q.val := by omega
    simpa only [hsig, hqeq] using hidx

theorem post380_closed (q : Fin 380) (a : Fin 2) (x : Fin 2 × Dir × Fin 380)
    (hq : post380 q = true) (htr : refM.transition q a = some x) :
    post380 x.2.2 = true := by
  have hrow := post380_row_closed q hq
  unfold rowClosed380 at hrow
  have hcell := listGetD_all_true (p := fun cell => match cell with
      | none => true | some y => post380 y.2.2) (d := none) rfl
      (listGetD zf380Rows q.val []) a.val hrow
  change (match refM.transition q a with | none => true | some y => post380 y.2.2) = true at hcell
  rw [htr] at hcell
  exact hcell

theorem post380_tr (q : Fin 380) (a : Fin 2) (hq : post380 q = true) :
    candM.transition (sigma380 q) a =
      (refM.transition q a).map (fun x => (x.1, x.2.1, sigma380 x.2.2)) := by
  change listGetD (listGetD zf379Rows (sigma380 q).val []) a.val none =
    (listGetD (listGetD zf380Rows q.val []) a.val none).map _
  rw [post380_row_eq q hq, mapRow380, listGetD_map_option]

theorem post_respects : Respects (step refM) (step candM) (RenRel post380 sigma380) :=
  renRel_respects refM candM post380 sigma380 post380_tr post380_closed

/-!
## 3. Halting Equivalence (`Halts zf_379 ↔ Halts zf_380`)
-/

theorem candidate_equivalent : Halts candidate ↔ Halts reference := by
  change (eval (step candM) init).Dom ↔ (eval (step refM) init).Dom
  rw [nSteps_eval_dom boot_cand]
  have hrel : RenRel post380 sigma380 ⟨97, rootTape prefix17 20⟩ ⟨96, rootTape prefix17 20⟩ :=
    ⟨by decide, rfl⟩
  rw [tr_eval_dom' post_respects hrel]
  rw [zf380_halts_from_root_iff prefix17 18 (by decide)]
  rw [← ConjectureMachines.Zf393.Layer1.halts_zf393_iff_zf393RegHalts]
  exact Zf380.candidate_equivalent.symm

end ConjectureMachines.Zf379
