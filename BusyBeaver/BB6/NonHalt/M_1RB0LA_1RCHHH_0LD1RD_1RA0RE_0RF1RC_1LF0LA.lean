/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Bridge
import BusyBeaver.Basic
import BusyBeaver.Calculi.Compat
import BusyBeaver.Calculi.ProofKit
import BusyBeaver.Calculi.TranslatedCounter

/-!
# Non-Halting Proof for `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA`

Kernel-verified non-halting proof for the `(6, 2)` Turing machine
`1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA`
via the shared base-4 lazy-carry translated counter calculus
(`BusyBeaver.Calculi.TranslatedCounter`).

- Machine page: <https://bbchallenge.org/1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA>
- Upstream proof (`PR_TranslatedCounter.v`, `Module TM1`):
  <https://raw.githubusercontent.com/ccz181078/busycoq/BB6/verify/PR_TranslatedCounter.v>
-/

open Mathlib Relation Nat Turing BusyBeaver BusyBeaver.SixState
open BusyBeaver.Calculi.TranslatedCounter BusyBeaver.Calculi.TranslatedCounter.dg
open BusyBeaver.Calculi.TranslatedCounter.top BusyBeaver.ProofKit

namespace BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_1RA0RE_0RF1RC_1LF0LA

@[expose] public section

/-- Machine `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` (Turing machine transition table). -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RCHHH_0LD1RD_1RA0RE_0RF1RC_1LF0LA"

/-- Target machine on `Fin 2 → Fin 6`. -/
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

end
private def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)


private def EXT1 : zF := [0, 1, 1, 1]
private def EXR : zF := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ EXT1
private def MT : List dg := [D2, D0, D2, D0, D2, D2]
private def Y0 : zF :=
    [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1,
      1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
private def Y1 : zF :=
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
private def Y2 : zF :=
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
private def Y3 : zF :=
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1,
      1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def YR : zF :=
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1,
      0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1]

private theorem decode1 (d : dg) (l r : zB) (hd : d ≠ D3) :
    (l ⟪C⟫> (bt d +> ([1] +> r))) [tm]⊢* ((dec d +> l) ⟪C⟫> r) := by
  rcases d with _ | _ | _ | _ | _ <;> [skip; skip; skip; skip; contradiction] <;>
    dsimp only [bt, dec] <;> execute40

private theorem erase1 (d : dg) (l r : zB) :
    ((Rl d +> l) ⟪A⟫> ([0, 0, 0, 0] +> r)) [tm]⊢* (l ⟪A⟫> ([0] +> (Er d +> r))) := by
  cases d <;> dsimp only [Rl, Er] <;> execute40

private theorem low1 (l r : zB) :
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪A⟫> ([0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) := by execute40

private theorem turn1 (l r : zB) :
    (([0] +> l) ⟪A⟫> ([0, 0, 0, 0] +> (Er' D1 +> r))) [tm]⊢*
      (([1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] +> l) ⟪C⟫> ([1, 1] +> r)) := by
  dsimp only [Er']; execute40

private theorem turn2 (l r : zB) :
    (([0] +> l) ⟪A⟫> ([0, 0, 0, 0] +> (Er' D2 +> r))) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 0, 1, 1, 1] +> l) ⟪C⟫> ([1, 1] +> r)) := by
  dsimp only [Er']; execute40

private theorem lowexit1 (l r : zB) :
    (l ⟪C⟫> ([1, 1, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by execute40

private theorem fast (l r : zB) :
    (([1, 0, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by execute40

private theorem low3 (l r : zB) :
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪A⟫> ([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) := by execute40

private theorem exit3_0 (l r : zB) :
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by
  dsimp only [dec]; execute40

private theorem exit3_2 (l r : zB) :
    ((dec D2 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by
  dsimp only [dec]; execute40

private theorem trig_m (l r : zB) :
    ((dec Dm +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0] +> (Er D0 +> ([1, 1, 1, 1, 1, 1, 1] +> r)))) := by
  dsimp only [dec, Er]; execute40

private theorem trig_1 (l r : zB) :
    ((dec D1 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0] +> (Er D2 +> ([1, 1, 1, 1, 1, 1, 1] +> r)))) := by
  dsimp only [dec, Er]; execute40

private theorem exitT (l r : zB) :
    (l ⟪C⟫> ([1, 1, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by execute40

private theorem fire2 (l r : zB) :
    (([1, 0] +> l) ⟪C⟫> (bt D3 +> ([1] +> r))) [tm]⊢*
      ((dec Dm +> ([1, 1, 0, 1] +> l)) ⟪C⟫> r) := by
  dsimp only [bt, dec]; execute40

private theorem fire3_m (l r : zB) :
    (([1, 1, 0, 1, 1, 0] +> l) ⟪C⟫> (bt D3 +> r)) [tm]⊢*
      (l ⟪A⟫> ([0] +> (Er D0 +> ([1, 1, 1, 0] +> r)))) := by
  dsimp only [bt, Er]; execute40

private theorem fire3_1 (l r : zB) :
    (([1, 1, 0, 1, 1, 1, 0] +> l) ⟪C⟫> (bt D3 +> r)) [tm]⊢*
      (l ⟪A⟫> ([0] +> (Er D2 +> ([1, 1, 1, 0] +> r)))) := by
  dsimp only [bt, Er]; execute40

private theorem turnL (l r : zB) :
    (([1, 1, 1, 0] +> ([0] +> l)) ⟪A⟫> ([0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 1, 0, 0] +> ([1, 1, 1] +> l)) ⟪C⟫> ([1, 1] +> r)) := by execute40

private theorem detach (W r : zB) :
    (([1, 1, 0, 0] +> W) ⟪C⟫> (bt D3 +> ([1] +> r))) [tm]⊢*
      (([1, 1, 0, 0] +> (EXT +> W)) ⟪C⟫> r) := by
  dsimp only [bt, EXT]; execute40

private theorem top3 (l r : zB) :
    (([0] +> ([1] +> l)) ⟪A⟫> ([0, 0, 0, 0] +> (Er' D3 +> r))) [tm]⊢*
      (l <⟪A⟫ (OVT +> r)) := by
  dsimp only [Er', OVT]; execute40

private theorem era1 (l r : zB) :
    (([1] +> l) <⟪A⟫ r) [tm]⊢* (l <⟪A⟫ ([0] +> r)) := by execute40

private theorem exhaust (l r : zB) :
    (([1, 0] +>
      ([1, 1, 1, 0, 1, 1, 1, 1, 0] +>
        ([1, 1, 1, 0] +> ([0] +> ([1, 1] +> ([0] +> ([1, 1, 0] +> l)))))))
      ⟪C⟫> ([0, 0, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 1, 0] +> l) ⟪A⟫> ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0] +> (EXR +> r))) := by
  dsimp only [EXR, EXT1, List.append]; execute160

private theorem mark (l r : zB) :
    (([1, 1, 0, 1] +> l) ⟪A⟫> ([0, 0, 0, 0] +> r)) [tm]⊢*
      (l ⟪A⟫> ([1, 0, 1, 1, 1, 1, 1, 1] +> r)) := by execute40

private theorem absorb (l r : zB) :
    (([1, 0] +> l) ⟪C⟫> ([1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0] +> ([1, 1, 0, 1, 1, 0] +> l)) ⟪C⟫> r) := by execute40

private theorem opening (l r : zB) :
    (([1, 0] +> l) ⟪C⟫> ([0, 1, 1, 1, 1, 1, 1, 1, 0, 1] +> r)) [tm]⊢*
      (([1, 1, 0, 0] +> ([1, 1, 0, 1, 1, 1] +> ([0, 0] +> l))) ⟪C⟫> r) := by execute40

private theorem seed (r : zB) :
    ((default : zB) <⟪A⟫ ([0] +> r)) [tm]⊢* ((default : zB) ⟪A⟫> ([0, 0] +> r)) := by
  refine ⟨0, by simp⟩

private theorem rs_open (l r : zB) :
    (([1, 1, 1] +> ([0, 0] +> ([1, 1, 0] +> l))) ⟪A⟫> ([0, 0, 0, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] +> l) ⟪C⟫> r) := by execute160

private theorem low9 (l r : zB) :
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪A⟫> ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) := by execute40

private theorem trig_mg (l r : zB) :
    ((dec Dm +> l) ⟪C⟫> ([1, 1, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0] +> (Er D0 +> r))) := by
  dsimp only [dec, Er]; execute40

private theorem e2_0 (l r : zB) :
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0] +> (Er D2 +> r))) := by
  dsimp only [dec, Er]; execute40

private theorem MF : mfacts MT D0 6 ([Y1, Y2, Y3] : List zF).length A := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro s; cases s <;> decide

private theorem mg0 (l r : zB) :
    ((MLONE +> l) ⟪C⟫> (EXT1 +> (([0] : zF) ^ 6 +> r))) [tm]⊢*
      (l ⟪A⟫> ([0, 0, 0, 0] +> (Y0 +> r))) := by
  change ((MLONE +> l) ⟪C⟫> (EXT1 +> ([0, 0, 0, 0, 0, 0] +> r))) [tm]⊢*
    (l ⟪A⟫> ([0, 0, 0, 0] +> (Y0 +> r)))
  dsimp only [MLONE, EXT1, Y0]; execute480

private theorem mrec (Y : zB) :
    YR +> Y = [1, 0] +> lstack (D0 :: MT.reverse) ([1] +> Y) := rfl

private theorem mgc : mchain tm A YR Y0 [Y1, Y2, Y3] := by
  refine ⟨fun l r => by dsimp only [Y0, Y1]; execute480,
    ⟨fun l r => by dsimp only [Y1, Y2]; execute480,
    ⟨fun l r => by dsimp only [Y2, Y3]; execute480,
     fun l r => by dsimp only [Y3, YR]; execute480⟩⟩⟩


private theorem trig_1g (l r : zB) :
    ((dec D1 +> l) ⟪C⟫> ([1, 1, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0] +> (Er D2 +> r))) := by
  dsimp only [dec, Er]; execute40

private theorem e2_2 (l r : zB) :
    ((dec D2 +> l) ⟪C⟫> ([1, 1, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪A⟫> ([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] +> r)) := by
  dsimp only [dec]; execute40

private theorem e3_0 (l r : zB) :
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by
  dsimp only [dec]; execute40

private theorem e3_m2 (l r : zB) :
    (l ⟪C⟫> ([1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r) := by
  execute40


private instance spec : TranslatedCounterSpec where
  tm := tm
  SA := A
  EXT1 := EXT1
  MT := MT
  ML := D0
  MZ := 6
  MREC := YR
  MY0 := Y0
  MYs := [Y1, Y2, Y3]
  mf := MF
  decode1 := decode1
  erase1 := erase1
  low1 := low1
  turn1 := turn1
  turn2 := turn2
  lowexit1 := lowexit1
  fast := fast
  low3 := low3
  exit3_0 := exit3_0
  exit3_2 := exit3_2
  trig_m := trig_m
  trig_1 := trig_1
  exitT := exitT
  fire2 := fire2
  fire3_m := fire3_m
  fire3_1 := fire3_1
  turnL := turnL
  detach := detach
  top3 := top3
  era1 := era1
  exhaust := exhaust
  mark := mark
  absorb := absorb
  opening := opening
  seed := seed
  rs_open := rs_open
  low9 := low9
  trig_mg := trig_mg
  e2_0 := e2_0
  trig_1g := trig_1g
  e2_2 := e2_2
  e3_0 := e3_0
  e3_m2 := e3_m2
  mg0 := mg0
  mrec := mrec
  mgc := mgc

local infix:50 " ==>* " => Steps
local macro "follow " e:term : tactic => `(tactic| refine Steps_trans ($e) ?_)

private def W_lev17 : List dg := [D0, D2, D0, D2, D0, Dm, D1, D0, D0, D2, D0, D2, D0, D2, D2]

private theorem base1_check : checkBase1 tm 7002 24 96 60 [Dm, Dm, D1, D0, D2, D2] D0 = true := by
  decide +kernel

private theorem incs_step1 : incs1 50 15757 60 (TDig D1) [Dm, Dm, D1, D0, D2, D2] D0 =
    some (31569, TDig D1, [D3, Dm, Dm, Dm, Dm, D1], D1) := by decide +kernel

private theorem zeros2_eq (X : side) : (([0] : zF) ^ 2) +> X = [0, 0] +> X := rfl
private theorem zeros7_eq (X : side) : (([0] : zF) ^ 7) +> X = [0, 0, 0, 0, 0, 0, 0] +> X := rfl

private theorem run_31612 (r : side) :
    (z0inf ⟪A⟫> (([0] : zF) ^ 31612) +> r) ==>*
      (RecT (z0inf <~ (([1] : zF) ^ 31575)) (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2 r) := by
  have h31612 : (31612 : ℕ) = 96 + (2 * 15757 + 2) := by decide
  rw [h31612, zeros_split, zeros_split, zeros2_eq]
  follow (checkBase1_sound base1_check _)
  follow (incs1_sound 50 15757 60 (TDig D1) [Dm, Dm, D1, D0, D2, D2] D0
    31569 (TDig D1) [D3, Dm, Dm, Dm, Dm, D1] D1 z0inf ([0, 0] +> r) incs_step1)
  follow (top1_ovf (z0inf <~ (([1] : zF) ^ 31569)) r)
  rw [ones_join]

private theorem incs_step3 : incs1 50 16366 31575 (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2 =
    some (64308, TDig D2, [D2, D2, D2, D2, D2, D1], D0) := by decide +kernel

private theorem incs_step2_tail : incs1 50 19 64308 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 =
    some (64341, TDig D3, [Dm, Dm, Dm, Dm, Dm, D1], D3) := by decide +kernel

private theorem incs_step4 : incs1 50 16369 3 TLone [Dm, Dm, Dm, Dm, Dm, D2] D0 =
    some (32739, TLone, [D2, D2, D2, D2, D2, D2], D1) := by decide +kernel

private theorem incs_s3_0 : incs1 50 16380 9 TLone [Dm, Dm, Dm, Dm, Dm, D0, D1] D2 =
    some (32772, TLone, [D0, Dm, Dm, Dm, Dm, D0, D0], D2) := by decide +kernel

private theorem incs_s3_1 : incs1 50 4095 32772 TLone [D0, Dm, Dm, Dm, Dm, D0, D0, D2] D0 =
    some (40959, TLone, [D0, Dm, D0, Dm, Dm, D0, D0, D1], D3) := by decide +kernel

private theorem incs_s3_2 : incs1 50 1023 40959 TLone [D0, Dm, D0, Dm, Dm, D0, D0, D1, D3] D0 =
    some (43005, TLone, [D0, Dm, D0, Dm, D0, D0, D0, D1, D2], D3) := by decide +kernel

private theorem incs_s3_3 : incs1 50 255 43005 TLone [D0, Dm, D0, Dm, D0, D0, D0, D1, D2, D3] D0 =
    some (43512, TLone, [D0, Dm, D0, Dm, D0, D0, D1, D1, D2, D2], D3) := by decide +kernel

private theorem incs_s3_4 :
    incs1 50 63 43512 TLone [D0, Dm, D0, Dm, D0, D0, D1, D1, D2, D2, D3] D0 =
    some (43638, TLone, [D0, Dm, D0, Dm, D0, D0, D1, D2, Dm, D2, D2], D3) := by decide +kernel

private theorem incs_s3_5 :
    incs1 50 15 43638 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, Dm, D2, D2, D3] D0 =
    some (43668, TLone, [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D2], D3) := by decide +kernel

private theorem incs_s3_6 :
    incs1 50 3 43668 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D2, D3] D0 =
    some (43671, TLone, [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D3, Dm], D3) := by
  decide +kernel

private theorem hlS_eq (l0X : side) :
    lstack (D0 :: [D2, D2, D2, D2, D2, D1].reverse) (base (TDig D2) l0X) <~ [0, 0] <~ [0, 1, 1, 1] =
      lstack ([Dm, Dm, Dm, Dm, Dm] ++ [Dm, D2]).reverse (base TLone l0X) <~ [1, 1, 0] <~ [0, 0] <~
        [0, 1, 1, 1] := rfl

private theorem Hrun_step (l0X r : side) :
    (RecT (S2L l0X (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~
      (([1] : zF) ^ 3)) TLone [Dm, Dm, Dm, Dm, Dm, D2] D0
      ((([0] : zF) ^ (2 * 16369)) +> (([0] : zF) ^ (Z2 6)) +> [0, 0, 0, 0, 0, 0, 0] +>
        (([0] : zF) ^ 6) +> r)) ==>*
      (RecT (l0X <~ (([1] : zF) ^ 43683)) (TDig D2) W_lev17 D0 r) := by
  follow (incs1_sound 50 16369 3 TLone [Dm, Dm, Dm, Dm, Dm, D2] D0
    32739 TLone (List.replicate 6 D2) D1
    (S2L l0X (TDig D2) [D2, D2, D2, D2, D2, D1] D0) _ incs_step4)
  rw [S2L_eq]
  set lS :=
    lstack (D0 :: [D2, D2, D2, D2, D2, D1].reverse) (base (TDig D2) l0X) <~ [0, 0] <~ [0, 1, 1, 1]
  follow (s2_run 6 (by omega) lS 32739 ([0, 0, 0, 0, 0, 0, 0] +> (([0] : zF) ^ 6) +> r))
  rcases EK : KS 6 32739 with _ | ⟨k, ks⟩
  · exact False.elim (KS_nn 6 32739 (by omega) EK)
  · follow (s2end k ks lS ((([0] : zF) ^ 6) +> r))
    rw [ ← EK ]
    have hEXR : spec.EXR +> (([0] : zF) ^ 6) +> r =
      [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> spec.EXT1 +> (([0] : zF) ^ 6) +> r := rfl
    rw [hEXR, zeros6_eq, S3B_SG KS KS1 KSs 6 32739 _ (by omega)]
    have h32739 : 32739 + 3 * 6 + 9 = 6 + 2 * 16380 := by omega
    rw [h32739, zeros_split]
    unfold lS
    rw [hlS_eq l0X, glue_cfg_eq]
    follow (restart8 [Dm, Dm, Dm, Dm, Dm] l0X _ rfl)
    rw [SG_S 6 5, show 6 - 1 = 5 from rfl, SG_S 5 4, show 5 - 1 = 4 from rfl,
        SG_S 4 3, show 4 - 1 = 3 from rfl, SG_S 3 2, show 3 - 1 = 2 from rfl,
        SG_S 2 1, show 2 - 1 = 1 from rfl, SG_S 1 0]
    dsimp only [SG, listblank_append_nil]
    follow (incs1_sound 50 16380 9 TLone [Dm, Dm, Dm, Dm, Dm, D0, D1] D2
      32772 TLone [D0, Dm, Dm, Dm, Dm, D0, D0] D2 l0X _ incs_s3_0)
    follow (recT_absorb (l0X <~ (([1] : zF) ^ 32772)) TLone [D0, Dm, Dm, Dm, Dm, D0, D0] D2 _)
    follow (incs1_sound 50 4095 32772 TLone [D0, Dm, Dm, Dm, Dm, D0, D0, D2] D0
      40959 TLone [D0, Dm, D0, Dm, Dm, D0, D0, D1] D3 l0X _ incs_s3_1)
    follow (recT_absorb (l0X <~ (([1] : zF) ^ 40959)) TLone [D0, Dm, D0, Dm, Dm, D0, D0, D1] D3 _)
    follow (incs1_sound 50 1023 40959 TLone [D0, Dm, D0, Dm, Dm, D0, D0, D1, D3] D0
      43005 TLone [D0, Dm, D0, Dm, D0, D0, D0, D1, D2] D3 l0X _ incs_s3_2)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43005)) TLone [D0, Dm, D0, Dm, D0, D0, D0, D1, D2] D3 _)
    follow (incs1_sound 50 255 43005 TLone [D0, Dm, D0, Dm, D0, D0, D0, D1, D2, D3] D0
      43512 TLone [D0, Dm, D0, Dm, D0, D0, D1, D1, D2, D2] D3 l0X _ incs_s3_3)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43512)) TLone [D0, Dm, D0, Dm, D0, D0, D1, D1, D2, D2] D3 _)
    follow (incs1_sound 50 63 43512 TLone [D0, Dm, D0, Dm, D0, D0, D1, D1, D2, D2, D3] D0
      43638 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, Dm, D2, D2] D3 l0X _ incs_s3_4)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43638)) TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, Dm, D2, D2] D3 _)
    follow (incs1_sound 50 15 43638 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, Dm, D2, D2, D3] D0
      43668 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D2] D3 l0X _ incs_s3_5)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43668)) TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D2] D3 _)
    follow (incs1_sound 50 3 43668 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D2, D3] D0
      43671 TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D3, Dm] D3 l0X _ incs_s3_6)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43671)) TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D3, Dm] D3 _)
    follow (recT_absorb (l0X <~
      (([1] : zF) ^ 43671)) TLone [D0, Dm, D0, Dm, D0, D0, D1, D2, D0, Dm, Dm, D3, Dm, D3] D0 _)
    follow (merge [D0, D2, D0, D2, D0, Dm, D1, D0, D0] [D0, Dm, D0, Dm, D0, D0, D1, D2, D0]
      (l0X <~ (([1] : zF) ^ 43671)) r (by decide) rfl rfl)
    have hW : [D0, D2, D0, D2, D0, Dm, D1, D0, D0] ++ spec.MT = W_lev17 := rfl
    have hML : spec.ML = D0 := rfl
    rw [ones_join, side1_eq l0X (43671 + spec.MR) 43683 (by decide), hW, hML]

private theorem Hrun (r : side) :
    (z0inf ⟪A⟫> (([0] : zF) ^ 108059) +> r) ==>*
      (RecT (z0inf <~ (([1] : zF) ^ 107991)) (TDig D2) W_lev17 D0 r) := by
  have h108059 : (108059 : ℕ) =
    31612 + (2 * 16366 + (2 * 19 + (2 + (2 * 16369 + (Z2 6 + (7 + 6)))))) := by decide
  rw [h108059, zeros_split, zeros_split, zeros_split, zeros_split, zeros_split, zeros_split,
    zeros_split, zeros2_eq, zeros7_eq]
  set r1 :=
    (([0] : zF) ^ (2 * 16369)) +> (([0] : zF) ^ (Z2 6)) +> [0, 0, 0, 0, 0, 0, 0] +>
      (([0] : zF) ^ 6) +> r
  follow (run_31612 _)
  follow (incs1_sound 50 16366 31575 (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2
    64308 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 z0inf ((([0] : zF) ^ (2 * 19)) +> [0, 0] +>
      r1) incs_step3)
  follow (incs1_sound 50 19 64308 (TDig D2) [D2, D2, D2, D2, D2, D1] D0
    64341 (TDig D3) [Dm, Dm, Dm, Dm, Dm, D1] D3 z0inf ([0, 0] +> r1) incs_step2_tail)
  have h64341 : (64341 : ℕ) = 64340 + 1 := by decide
  rw [side1_eq z0inf 64341 (64340 + 1) h64341, ← ones_join]
  follow (recT_ovf z0inf 64340 [Dm, Dm, Dm, Dm, Dm, D1] D3 r1 (Or.inr rfl))
  have h64340 : (64340 : ℕ) = 64339 + 1 := by decide
  rw [h64340]
  follow
    (replay (fun r => RecT (z0inf <~ (([1] : zF) ^ 31575)) (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2 r)
    31612 run_31612 64339 (OVT +> Ercat [Dm, Dm, Dm, Dm, Dm, D1].reverse +> Zl D3 +> r1) (by omega))
  rw [OVT_split, zeros_shift (64339 + 2 - 31612) (2 * 16366) _ (by omega)]
  follow (incs1_sound 50 16366 31575 (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2
    64308 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 z0inf _ incs_step3)
  follow (s1_8 (z0inf <~ (([1] : zF) ^ 64308)) r1)
  follow (Hrun_step (z0inf <~ (([1] : zF) ^ 64308)) r)
  rw [ones_join, side1_eq z0inf (64308 + 43683) 107991 (by decide)]

private theorem levD17 : LevD 17 47 W_lev17 D0 108059 107991 := by
  unfold LevD
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, Hrun⟩


private theorem tm_eq_target : tm = target := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

public section

/-- The machine `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [← tm_eq_target]
  exact nonhalt_of_base W_lev17 D0 _ _ levD17

end

end BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_1RA0RE_0RF1RC_1LF0LA
