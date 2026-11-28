/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry
public import Cryptids.Semantics.Zf393.Program

/-!
# Intermediate 367-State ZF Machine (`Cryptids.Zf367`)

`zf367` is obtained from Wade's 393-state machine `zf393` by six register-level algebraic
reductions plus SLP call-tree compression:
1. `cons()` reuses `pair(scratch1, topwff, wffstack)` via `while_top_to_wff`, eliminating
   `pair(scratch2, scratch1, topwff)` and its 10 exclusive helper states.
2. `select()` reuses `node_166.0`, eliminating `unpair(topwff, scratch2, wffstack)` and
   `if_decnz(axiomcode, 64).0`.
3. All two-increment `while_decnz` loops are commuted and right-associated around the shared
   tail `S_sc1 = (0R -> 3.scratch1.inc, 1L -> 6.continue.2)`.
4. `6.break.2` is eliminated by routing `if_eq().n_097.0.2` through `while_decnz(scratch2,())`
   and `3.scratch3.inc` into the shared `6.break.1` exit.
5. `6.continue.3` is eliminated by left-associating `unpair().n_005`.
6. `main()` header clears for `param2`/`param3` are moved to reuse `cparam(param2).1` and
   `cparam(param3).1`, and the unified `A_set` binary DAG (`2,891` leaves) is compressed to
   `211` states with `max_z_walked = 8` (8-state `4.dispatch`).

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf367`
started at `main().0` (`State 366`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts.
-/

@[expose] public section

namespace ConjectureMachines.Zf367

open Turing (Dir)
open StateTransition ConjectureMachines
open ConjectureMachines.Semantics.Zf
open ConjectureMachines.Zf393
  (LB01 zf393Trans retStack trimZeros popBreakRev popContinueRev
   Zf393RegCfg zf393RegInit zf393RegStep zf393RegNSteps Zf393RegHalts
   TreeOutcome walkTape isLeafState isLeafInc leafReg)
open ConjectureMachines.Zf393.Layer1
  (rawContinueRev breakSlot zf393SelRight zf393SelRight_zero
   popBreakRev_length_le popContinueRev_length_le rawContinueRev_length_le
   popContinueRev_eq_zero_rawContinueRev popContinueRev_zero_pad popContinueRev_append_one
   popBreakRev_append_of_le popBreakRev_head_one popBreakRev_overflow
   popBreakRev_replicate_one_append breakSlot_ge breakSlot_append_ones
   popBreakRev_dropLast_prefix popContinueRev_prefix
   append_replicate_inner_cons zf393RegNSteps_snoc)
open ConjectureMachines.Zf393.Layer2
open ConjectureMachines.Semantics.Riemann.Layer1
  (nSteps nSteps_zero nSteps_succ nSteps_add nSteps_bind_eq step_nSteps step_one
   nSteps_reaches nSteps_eval_dom nSteps_of_halt mem_eval_iff_nSteps
   mk_append_replicate_zero default_eq_mk_nil
   default_cons_zero append_replicate_zero_default fin2_cases
   Tape.mkL Tape.mkL_cons Tape.mk'_cons Tape.mkL_default
   append_replicate_cons append_cons_snoc append_reverse_cons
   encodeReg encodeReg_length encodeReg_reverse append_encodeReg_reverse append_encodeReg
   encodeRegs encodeRegs_nil encodeRegs_cons encodeRegs_append
   regsTape regsTape_nil regsTape_cons regsTape_append
   list_take_cons_drop list_take_set_drop)

attribute [-simp] Nat.add_eq_right

set_option maxRecDepth 200000
set_option linter.style.longLine false
set_option linter.style.emptyLine false

/-! ## 1. Definition of `zf367` and Single-Step Lemmas -/
def zf367Trans_0 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 6 then
    if q.val < 3 then
      if q.val < 1 then
        if a == 0 then none else none
      else
        if q.val < 2 then
          if a == 0 then none else none
        else
          if a == 0 then none else none
    else
      if q.val < 4 then
        if a == 0 then none else none
      else
        if q.val < 5 then
          if a == 0 then none else none
        else
          if a == 0 then some (1, .right, 6) else some (1, .left, 10)
  else
    if q.val < 9 then
      if q.val < 7 then
        if a == 0 then some (0, .right, 6) else some (0, .right, 7)
      else
        if q.val < 8 then
          if a == 0 then some (1, .right, 8) else some (1, .right, 7)
        else
          if a == 0 then some (0, .right, 9) else some (0, .right, 7)
    else
      if q.val < 10 then
        if a == 0 then some (0, .left, 5) else some (1, .right, 9)
      else
        if q.val < 11 then
          if a == 0 then some (0, .left, 26) else some (1, .right, 11)
        else
          if a == 0 then some (1, .right, 12) else some (0, .right, 11)
def zf367Trans_1 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 18 then
    if q.val < 15 then
      if q.val < 13 then
        if a == 0 then some (0, .left, 17) else some (1, .right, 9)
      else
        if q.val < 14 then
          if a == 0 then some (1, .right, 14) else none
        else
          if a == 0 then some (0, .right, 14) else some (1, .right, 15)
    else
      if q.val < 16 then
        if a == 0 then some (0, .right, 16) else some (1, .right, 15)
      else
        if q.val < 17 then
          if a == 0 then some (1, .left, 23) else some (1, .right, 15)
        else
          if a == 0 then some (1, .right, 18) else some (0, .left, 23)
  else
    if q.val < 21 then
      if q.val < 19 then
        if a == 0 then some (0, .right, 18) else some (1, .right, 19)
      else
        if q.val < 20 then
          if a == 0 then some (0, .right, 20) else some (1, .right, 19)
        else
          if a == 0 then some (0, .left, 21) else some (1, .right, 19)
    else
      if q.val < 22 then
        if a == 0 then some (1, .left, 22) else some (0, .left, 23)
      else
        if q.val < 23 then
          if a == 0 then some (0, .right, 21) else some (1, .left, 22)
        else
          if a == 0 then some (0, .left, 24) else some (1, .left, 23)
def zf367Trans_2 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 30 then
    if q.val < 27 then
      if q.val < 25 then
        if a == 0 then some (0, .left, 25) else some (1, .left, 23)
      else
        if q.val < 26 then
          if a == 0 then some (0, .left, 25) else some (0, .left, 60)
        else
          if a == 0 then some (0, .left, 27) else some (1, .left, 26)
    else
      if q.val < 28 then
        if a == 0 then some (0, .left, 28) else some (1, .left, 26)
      else
        if q.val < 29 then
          if a == 0 then some (0, .left, 28) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 49)
  else
    if q.val < 33 then
      if q.val < 31 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 50)
      else
        if q.val < 32 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 39)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 40)
    else
      if q.val < 34 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 29)
      else
        if q.val < 35 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 30)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 33)
def zf367Trans_3 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 42 then
    if q.val < 39 then
      if q.val < 37 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 34)
      else
        if q.val < 38 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 35)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 36)
    else
      if q.val < 40 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 5)
      else
        if q.val < 41 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 13)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 37)
  else
    if q.val < 45 then
      if q.val < 43 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 38)
      else
        if q.val < 44 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 41)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 42)
    else
      if q.val < 46 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 43)
      else
        if q.val < 47 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 44)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 31)
def zf367Trans_4 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 54 then
    if q.val < 51 then
      if q.val < 49 then
        if a == 0 then some (0, .right, 17) else some (1, .right, 32)
      else
        if q.val < 50 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 47)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 48)
    else
      if q.val < 52 then
        if a == 0 then some (0, .left, 52) else some (1, .left, 62)
      else
        if q.val < 53 then
          if a == 0 then some (0, .left, 53) else some (1, .left, 62)
        else
          if a == 0 then some (0, .left, 54) else some (1, .left, 62)
  else
    if q.val < 57 then
      if q.val < 55 then
        if a == 0 then some (0, .left, 55) else some (1, .left, 62)
      else
        if q.val < 56 then
          if a == 0 then some (0, .left, 56) else some (1, .left, 62)
        else
          if a == 0 then some (0, .left, 57) else some (1, .left, 62)
    else
      if q.val < 58 then
        if a == 0 then some (0, .left, 58) else some (1, .left, 62)
      else
        if q.val < 59 then
          if a == 0 then some (0, .right, 59) else some (1, .left, 62)
        else
          if a == 0 then some (0, .right, 59) else some (1, .right, 366)
def zf367Trans_5 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 66 then
    if q.val < 63 then
      if q.val < 61 then
        if a == 0 then some (1, .left, 62) else some (0, .left, 60)
      else
        if q.val < 62 then
          if a == 0 then some (0, .left, 60) else some (0, .left, 61)
        else
          if a == 0 then some (0, .left, 51) else some (1, .left, 62)
    else
      if q.val < 64 then
        if a == 0 then some (0, .left, 63) else some (0, .left, 62)
      else
        if q.val < 65 then
          if a == 0 then some (0, .left, 64) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 42) else some (0, .left, 64)
  else
    if q.val < 69 then
      if q.val < 67 then
        if a == 0 then some (0, .right, 67) else some (0, .left, 61)
      else
        if q.val < 68 then
          if a == 0 then some (0, .right, 29) else some (1, .right, 68)
        else
          if a == 0 then some (0, .right, 69) else some (1, .right, 72)
    else
      if q.val < 70 then
        if a == 0 then some (0, .right, 29) else some (1, .right, 70)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 71) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 30) else some (1, .right, 30)
def zf367Trans_6 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 78 then
    if q.val < 75 then
      if q.val < 73 then
        if a == 0 then some (0, .right, 73) else some (0, .left, 61)
      else
        if q.val < 74 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 97)
        else
          if a == 0 then some (0, .right, 66) else some (1, .right, 75)
    else
      if q.val < 76 then
        if a == 0 then some (0, .right, 124) else some (1, .right, 138)
      else
        if q.val < 77 then
          if a == 0 then some (0, .right, 66) else some (1, .right, 77)
        else
          if a == 0 then some (0, .right, 128) else some (1, .right, 140)
  else
    if q.val < 81 then
      if q.val < 79 then
        if a == 0 then some (0, .right, 150) else some (1, .right, 143)
      else
        if q.val < 80 then
          if a == 0 then some (0, .right, 80) else some (1, .right, 84)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 81)
    else
      if q.val < 82 then
        if a == 0 then some (0, .right, 82) else some (1, .right, 83)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 45) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 145) else some (1, .right, 46)
def zf367Trans_7 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 90 then
    if q.val < 87 then
      if q.val < 85 then
        if a == 0 then some (0, .right, 45) else some (1, .right, 85)
      else
        if q.val < 86 then
          if a == 0 then some (0, .right, 149) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 79) else some (1, .right, 150)
    else
      if q.val < 88 then
        if a == 0 then some (0, .right, 79) else some (1, .right, 102)
      else
        if q.val < 89 then
          if a == 0 then some (0, .right, 89) else some (1, .right, 90)
        else
          if a == 0 then some (0, .right, 39) else some (0, .left, 61)
  else
    if q.val < 93 then
      if q.val < 91 then
        if a == 0 then some (0, .right, 119) else some (1, .right, 91)
      else
        if q.val < 92 then
          if a == 0 then some (0, .right, 134) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 93)
    else
      if q.val < 94 then
        if a == 0 then some (0, .right, 94) else none
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 95)
        else
          if a == 0 then some (0, .right, 96) else some (0, .left, 61)
def zf367Trans_8 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 102 then
    if q.val < 99 then
      if q.val < 97 then
        if a == 0 then some (0, .right, 48) else some (1, .right, 48)
      else
        if q.val < 98 then
          if a == 0 then some (0, .right, 111) else some (1, .right, 148)
        else
          if a == 0 then some (0, .right, 151) else some (1, .right, 99)
    else
      if q.val < 100 then
        if a == 0 then some (0, .right, 49) else some (1, .right, 100)
      else
        if q.val < 101 then
          if a == 0 then some (0, .right, 101) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 154)
  else
    if q.val < 105 then
      if q.val < 103 then
        if a == 0 then some (0, .right, 122) else some (1, .right, 136)
      else
        if q.val < 104 then
          if a == 0 then some (0, .right, 104) else some (1, .right, 78)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 105)
    else
      if q.val < 106 then
        if a == 0 then some (0, .right, 131) else some (0, .left, 61)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 108) else some (1, .right, 109)
def zf367Trans_9 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 114 then
    if q.val < 111 then
      if q.val < 109 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 106)
      else
        if q.val < 110 then
          if a == 0 then some (0, .right, 142) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 39) else some (1, .right, 107)
    else
      if q.val < 112 then
        if a == 0 then some (0, .right, 49) else some (1, .right, 107)
      else
        if q.val < 113 then
          if a == 0 then some (0, .right, 44) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 50) else some (0, .left, 63)
  else
    if q.val < 117 then
      if q.val < 115 then
        if a == 0 then some (0, .right, 48) else some (0, .left, 63)
      else
        if q.val < 116 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 65)
    else
      if q.val < 118 then
        if a == 0 then some (0, .right, 44) else some (1, .right, 65)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 29) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 31) else some (1, .right, 120)
def zf367Trans_10 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 126 then
    if q.val < 123 then
      if q.val < 121 then
        if a == 0 then some (0, .right, 40) else some (1, .right, 65)
      else
        if q.val < 122 then
          if a == 0 then some (0, .right, 33) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 115)
    else
      if q.val < 124 then
        if a == 0 then some (0, .right, 33) else some (1, .right, 117)
      else
        if q.val < 125 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 35) else some (1, .right, 115)
  else
    if q.val < 129 then
      if q.val < 127 then
        if a == 0 then some (0, .right, 35) else some (1, .right, 116)
      else
        if q.val < 128 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 117)
        else
          if a == 0 then some (0, .right, 37) else some (0, .left, 62)
    else
      if q.val < 130 then
        if a == 0 then some (0, .right, 37) else some (1, .right, 115)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 62)
def zf367Trans_11 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 138 then
    if q.val < 135 then
      if q.val < 133 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 133)
      else
        if q.val < 134 then
          if a == 0 then some (0, .right, 30) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 135)
    else
      if q.val < 136 then
        if a == 0 then some (0, .right, 32) else some (0, .left, 63)
      else
        if q.val < 137 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 137)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 63)
  else
    if q.val < 141 then
      if q.val < 139 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 139)
      else
        if q.val < 140 then
          if a == 0 then some (0, .right, 36) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 141)
    else
      if q.val < 142 then
        if a == 0 then some (0, .right, 38) else some (0, .left, 63)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 112)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 114)
def zf367Trans_12 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 150 then
    if q.val < 147 then
      if q.val < 145 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 113)
      else
        if q.val < 146 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 147)
    else
      if q.val < 148 then
        if a == 0 then some (0, .right, 40) else some (0, .left, 63)
      else
        if q.val < 149 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 45) else some (0, .left, 62)
  else
    if q.val < 153 then
      if q.val < 151 then
        if a == 0 then some (0, .right, 47) else some (0, .left, 62)
      else
        if q.val < 152 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 152)
        else
          if a == 0 then some (0, .right, 50) else some (1, .right, 65)
    else
      if q.val < 154 then
        if a == 0 then some (0, .right, 47) else some (1, .right, 112)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 49) else some (1, .right, 114)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 113)
def zf367Trans_13 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 162 then
    if q.val < 159 then
      if q.val < 157 then
        if a == 0 then some (0, .right, 88) else some (1, .right, 118)
      else
        if q.val < 158 then
          if a == 0 then some (0, .right, 156) else some (1, .right, 121)
        else
          if a == 0 then some (0, .right, 110) else some (1, .right, 146)
    else
      if q.val < 160 then
        if a == 0 then some (0, .right, 132) else some (1, .right, 158)
      else
        if q.val < 161 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 75)
        else
          if a == 0 then some (0, .right, 136) else some (1, .right, 160)
  else
    if q.val < 165 then
      if q.val < 163 then
        if a == 0 then some (0, .right, 159) else some (1, .right, 161)
      else
        if q.val < 164 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 77)
        else
          if a == 0 then some (0, .right, 98) else some (1, .right, 144)
    else
      if q.val < 166 then
        if a == 0 then some (0, .right, 164) else some (1, .right, 48)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 96)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 166)
def zf367Trans_14 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 174 then
    if q.val < 171 then
      if q.val < 169 then
        if a == 0 then some (0, .right, 163) else some (1, .right, 167)
      else
        if q.val < 170 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 169) else some (1, .right, 96)
    else
      if q.val < 172 then
        if a == 0 then some (0, .right, 164) else some (1, .right, 102)
      else
        if q.val < 173 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 98)
        else
          if a == 0 then some (0, .right, 172) else some (1, .right, 143)
  else
    if q.val < 177 then
      if q.val < 175 then
        if a == 0 then some (0, .right, 173) else some (1, .right, 148)
      else
        if q.val < 176 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 174)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 175)
    else
      if q.val < 178 then
        if a == 0 then some (0, .right, 164) else some (1, .right, 96)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 176) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 96) else some (1, .right, 176)
def zf367Trans_15 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 186 then
    if q.val < 183 then
      if q.val < 181 then
        if a == 0 then some (0, .right, 178) else some (1, .right, 179)
      else
        if q.val < 182 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 181)
    else
      if q.val < 184 then
        if a == 0 then some (0, .right, 170) else some (1, .right, 182)
      else
        if q.val < 185 then
          if a == 0 then some (0, .right, 168) else some (1, .right, 183)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 184)
  else
    if q.val < 189 then
      if q.val < 187 then
        if a == 0 then some (0, .right, 165) else some (1, .right, 176)
      else
        if q.val < 188 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 176)
    else
      if q.val < 190 then
        if a == 0 then some (0, .right, 178) else some (1, .right, 176)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 179)
def zf367Trans_16 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 198 then
    if q.val < 195 then
      if q.val < 193 then
        if a == 0 then some (0, .right, 191) else some (1, .right, 180)
      else
        if q.val < 194 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 191)
        else
          if a == 0 then some (0, .right, 190) else some (1, .right, 193)
    else
      if q.val < 196 then
        if a == 0 then some (0, .right, 194) else some (1, .right, 180)
      else
        if q.val < 197 then
          if a == 0 then some (0, .right, 187) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 176) else some (1, .right, 186)
  else
    if q.val < 201 then
      if q.val < 199 then
        if a == 0 then some (0, .right, 164) else some (1, .right, 197)
      else
        if q.val < 200 then
          if a == 0 then some (0, .right, 166) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 199) else some (1, .right, 182)
    else
      if q.val < 202 then
        if a == 0 then some (0, .right, 166) else some (1, .right, 200)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 191)
        else
          if a == 0 then some (0, .right, 191) else some (1, .right, 202)
def zf367Trans_17 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 210 then
    if q.val < 207 then
      if q.val < 205 then
        if a == 0 then some (0, .right, 203) else some (1, .right, 193)
      else
        if q.val < 206 then
          if a == 0 then some (0, .right, 201) else some (1, .right, 204)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 205)
    else
      if q.val < 208 then
        if a == 0 then some (0, .right, 189) else some (1, .right, 205)
      else
        if q.val < 209 then
          if a == 0 then some (0, .right, 206) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 170) else some (1, .right, 208)
  else
    if q.val < 213 then
      if q.val < 211 then
        if a == 0 then some (0, .right, 203) else some (1, .right, 180)
      else
        if q.val < 212 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 193)
    else
      if q.val < 214 then
        if a == 0 then some (0, .right, 196) else some (1, .right, 212)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 97) else some (1, .right, 103)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 214)
def zf367Trans_18 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 222 then
    if q.val < 219 then
      if q.val < 217 then
        if a == 0 then some (0, .right, 215) else some (1, .right, 165)
      else
        if q.val < 218 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 166)
        else
          if a == 0 then some (0, .right, 216) else some (1, .right, 217)
    else
      if q.val < 220 then
        if a == 0 then some (0, .right, 166) else some (1, .right, 177)
      else
        if q.val < 221 then
          if a == 0 then some (0, .right, 197) else some (1, .right, 199)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 220)
  else
    if q.val < 225 then
      if q.val < 223 then
        if a == 0 then some (0, .right, 214) else some (1, .right, 171)
      else
        if q.val < 224 then
          if a == 0 then some (0, .right, 194) else some (1, .right, 222)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 223)
    else
      if q.val < 226 then
        if a == 0 then some (0, .right, 190) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 191) else some (1, .right, 226)
def zf367Trans_19 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 234 then
    if q.val < 231 then
      if q.val < 229 then
        if a == 0 then some (0, .right, 171) else some (1, .right, 218)
      else
        if q.val < 230 then
          if a == 0 then some (0, .right, 227) else some (1, .right, 228)
        else
          if a == 0 then some (0, .right, 225) else some (1, .right, 229)
    else
      if q.val < 232 then
        if a == 0 then some (0, .right, 220) else some (1, .right, 204)
      else
        if q.val < 233 then
          if a == 0 then some (0, .right, 217) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 232)
  else
    if q.val < 237 then
      if q.val < 235 then
        if a == 0 then some (0, .right, 221) else some (1, .right, 233)
      else
        if q.val < 236 then
          if a == 0 then some (0, .right, 218) else some (1, .right, 234)
        else
          if a == 0 then some (0, .right, 213) else some (1, .right, 235)
    else
      if q.val < 238 then
        if a == 0 then some (0, .right, 209) else some (1, .right, 236)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 188) else some (1, .right, 238)
def zf367Trans_20 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 246 then
    if q.val < 243 then
      if q.val < 241 then
        if a == 0 then some (0, .right, 125) else some (1, .right, 138)
      else
        if q.val < 242 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 240)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 215)
    else
      if q.val < 244 then
        if a == 0 then some (0, .right, 171) else some (1, .right, 241)
      else
        if q.val < 245 then
          if a == 0 then some (0, .right, 176) else some (1, .right, 188)
        else
          if a == 0 then some (0, .right, 243) else some (1, .right, 244)
  else
    if q.val < 249 then
      if q.val < 247 then
        if a == 0 then some (0, .right, 242) else some (1, .right, 245)
      else
        if q.val < 248 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 129)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 140)
    else
      if q.val < 250 then
        if a == 0 then some (0, .right, 171) else some (1, .right, 248)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 197)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 248)
def zf367Trans_21 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 258 then
    if q.val < 255 then
      if q.val < 253 then
        if a == 0 then some (0, .right, 251) else some (1, .right, 197)
      else
        if q.val < 254 then
          if a == 0 then some (0, .right, 250) else some (1, .right, 252)
        else
          if a == 0 then some (0, .right, 246) else some (1, .right, 253)
    else
      if q.val < 256 then
        if a == 0 then some (0, .right, 246) else some (1, .right, 248)
      else
        if q.val < 257 then
          if a == 0 then some (0, .right, 254) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 256)
  else
    if q.val < 261 then
      if q.val < 259 then
        if a == 0 then some (0, .right, 257) else some (1, .right, 245)
      else
        if q.val < 260 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 258) else some (1, .right, 259)
    else
      if q.val < 262 then
        if a == 0 then some (0, .right, 191) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 243) else some (1, .right, 197)
        else
          if a == 0 then some (0, .right, 262) else some (1, .right, 248)
def zf367Trans_22 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 270 then
    if q.val < 267 then
      if q.val < 265 then
        if a == 0 then some (0, .right, 261) else some (1, .right, 263)
      else
        if q.val < 266 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 264)
        else
          if a == 0 then some (0, .right, 203) else some (1, .right, 123)
    else
      if q.val < 268 then
        if a == 0 then some (0, .right, 259) else some (1, .right, 266)
      else
        if q.val < 269 then
          if a == 0 then some (0, .right, 140) else some (1, .right, 86)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 268)
  else
    if q.val < 273 then
      if q.val < 271 then
        if a == 0 then some (0, .right, 136) else some (1, .right, 269)
      else
        if q.val < 272 then
          if a == 0 then some (0, .right, 267) else some (1, .right, 270)
        else
          if a == 0 then some (0, .right, 262) else some (1, .right, 271)
    else
      if q.val < 274 then
        if a == 0 then some (0, .right, 265) else some (1, .right, 272)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 127) else some (1, .right, 138)
        else
          if a == 0 then some (0, .right, 222) else some (1, .right, 251)
def zf367Trans_23 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 282 then
    if q.val < 279 then
      if q.val < 277 then
        if a == 0 then some (0, .right, 180) else some (1, .right, 180)
      else
        if q.val < 278 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 277)
    else
      if q.val < 280 then
        if a == 0 then some (0, .right, 276) else some (1, .right, 278)
      else
        if q.val < 281 then
          if a == 0 then some (0, .right, 279) else some (1, .right, 259)
        else
          if a == 0 then some (0, .right, 275) else some (1, .right, 280)
  else
    if q.val < 285 then
      if q.val < 283 then
        if a == 0 then some (0, .right, 281) else some (1, .right, 222)
      else
        if q.val < 284 then
          if a == 0 then some (0, .right, 269) else some (1, .right, 282)
        else
          if a == 0 then some (0, .right, 274) else some (1, .right, 283)
    else
      if q.val < 286 then
        if a == 0 then some (0, .right, 284) else some (1, .right, 245)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 273) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 286) else some (1, .right, 193)
def zf367Trans_24 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 294 then
    if q.val < 291 then
      if q.val < 289 then
        if a == 0 then some (0, .right, 224) else some (1, .right, 287)
      else
        if q.val < 290 then
          if a == 0 then some (0, .right, 239) else some (1, .right, 288)
        else
          if a == 0 then some (0, .right, 243) else some (1, .right, 180)
    else
      if q.val < 292 then
        if a == 0 then some (0, .right, 290) else some (1, .right, 277)
      else
        if q.val < 293 then
          if a == 0 then some (0, .right, 246) else some (1, .right, 171)
        else
          if a == 0 then some (0, .right, 251) else some (1, .right, 244)
  else
    if q.val < 297 then
      if q.val < 295 then
        if a == 0 then some (0, .right, 293) else some (1, .right, 256)
      else
        if q.val < 296 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 197)
        else
          if a == 0 then some (0, .right, 294) else some (1, .right, 295)
    else
      if q.val < 298 then
        if a == 0 then some (0, .right, 244) else some (1, .right, 296)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 197)
def zf367Trans_25 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 306 then
    if q.val < 303 then
      if q.val < 301 then
        if a == 0 then some (0, .right, 248) else some (1, .right, 299)
      else
        if q.val < 302 then
          if a == 0 then some (0, .right, 242) else some (1, .right, 243)
        else
          if a == 0 then some (0, .right, 251) else some (1, .right, 189)
    else
      if q.val < 304 then
        if a == 0 then some (0, .right, 189) else some (1, .right, 242)
      else
        if q.val < 305 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 303)
        else
          if a == 0 then some (0, .right, 304) else some (1, .right, 177)
  else
    if q.val < 309 then
      if q.val < 307 then
        if a == 0 then some (0, .right, 177) else some (1, .right, 198)
      else
        if q.val < 308 then
          if a == 0 then some (0, .right, 305) else some (1, .right, 306)
        else
          if a == 0 then some (0, .right, 302) else some (1, .right, 307)
    else
      if q.val < 310 then
        if a == 0 then some (0, .right, 189) else some (1, .right, 308)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 196) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 306)
def zf367Trans_26 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 318 then
    if q.val < 315 then
      if q.val < 313 then
        if a == 0 then some (0, .right, 310) else some (1, .right, 311)
      else
        if q.val < 314 then
          if a == 0 then some (0, .right, 309) else some (1, .right, 312)
        else
          if a == 0 then some (0, .right, 301) else some (1, .right, 313)
    else
      if q.val < 316 then
        if a == 0 then some (0, .right, 300) else some (1, .right, 314)
      else
        if q.val < 317 then
          if a == 0 then some (0, .right, 298) else some (1, .right, 315)
        else
          if a == 0 then some (0, .right, 292) else some (1, .right, 316)
  else
    if q.val < 321 then
      if q.val < 319 then
        if a == 0 then some (0, .right, 291) else some (1, .right, 317)
      else
        if q.val < 320 then
          if a == 0 then some (0, .right, 190) else some (1, .right, 318)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 165)
    else
      if q.val < 322 then
        if a == 0 then some (0, .right, 320) else some (1, .right, 244)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 76) else some (1, .right, 74)
        else
          if a == 0 then some (0, .right, 322) else some (1, .right, 248)
def zf367Trans_27 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 330 then
    if q.val < 327 then
      if q.val < 325 then
        if a == 0 then some (0, .right, 215) else some (1, .right, 323)
      else
        if q.val < 326 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 126)
        else
          if a == 0 then some (0, .right, 226) else some (1, .right, 325)
    else
      if q.val < 328 then
        if a == 0 then some (0, .right, 324) else some (1, .right, 326)
      else
        if q.val < 329 then
          if a == 0 then some (0, .right, 321) else some (1, .right, 327)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 328)
  else
    if q.val < 333 then
      if q.val < 331 then
        if a == 0 then some (0, .right, 319) else some (1, .right, 329)
      else
        if q.val < 332 then
          if a == 0 then some (0, .right, 275) else some (1, .right, 330)
        else
          if a == 0 then some (0, .right, 331) else some (1, .right, 138)
    else
      if q.val < 334 then
        if a == 0 then some (0, .right, 289) else some (1, .right, 332)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 187) else some (1, .right, 333)
        else
          if a == 0 then some (0, .right, 87) else some (1, .right, 214)
def zf367Trans_28 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 342 then
    if q.val < 339 then
      if q.val < 337 then
        if a == 0 then some (0, .right, 335) else some (1, .right, 76)
      else
        if q.val < 338 then
          if a == 0 then some (0, .right, 277) else some (1, .right, 282)
        else
          if a == 0 then some (0, .right, 336) else some (1, .right, 337)
    else
      if q.val < 340 then
        if a == 0 then some (0, .right, 334) else some (1, .right, 338)
      else
        if q.val < 341 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 339)
        else
          if a == 0 then some (0, .right, 290) else some (1, .right, 193)
  else
    if q.val < 345 then
      if q.val < 343 then
        if a == 0 then some (0, .right, 320) else some (1, .right, 197)
      else
        if q.val < 344 then
          if a == 0 then some (0, .right, 216) else some (1, .right, 342)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 343)
    else
      if q.val < 346 then
        if a == 0 then some (0, .right, 341) else some (1, .right, 344)
      else
        if q.val < 347 then
          if a == 0 then some (0, .right, 340) else some (1, .right, 345)
        else
          if a == 0 then some (0, .right, 158) else some (1, .right, 346)
def zf367Trans_29 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 354 then
    if q.val < 351 then
      if q.val < 349 then
        if a == 0 then some (0, .right, 157) else some (1, .right, 347)
      else
        if q.val < 350 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 342)
        else
          if a == 0 then some (0, .right, 170) else some (1, .right, 197)
    else
      if q.val < 352 then
        if a == 0 then some (0, .right, 169) else some (1, .right, 244)
      else
        if q.val < 353 then
          if a == 0 then some (0, .right, 350) else some (1, .right, 351)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 352)
  else
    if q.val < 357 then
      if q.val < 355 then
        if a == 0 then some (0, .right, 196) else some (1, .right, 353)
      else
        if q.val < 356 then
          if a == 0 then some (0, .right, 351) else some (1, .right, 350)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 355)
    else
      if q.val < 358 then
        if a == 0 then some (0, .right, 354) else some (1, .right, 356)
      else
        if q.val < 359 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 357)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 204)
def zf367Trans_30 (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 363 then
    if q.val < 361 then
      if a == 0 then some (0, .right, 358) else some (1, .right, 359)
    else
      if q.val < 362 then
        if a == 0 then some (0, .right, 349) else some (1, .right, 360)
      else
        if a == 0 then some (0, .right, 190) else some (1, .right, 204)
  else
    if q.val < 365 then
      if q.val < 364 then
        if a == 0 then some (0, .right, 362) else some (1, .right, 214)
      else
        if a == 0 then some (0, .right, 363) else some (1, .right, 92)
    else
      if q.val < 366 then
        if a == 0 then some (0, .right, 361) else some (1, .right, 364)
      else
        if a == 0 then some (0, .right, 348) else some (1, .right, 365)
def zf367Trans (q : Fin 367) (a : Fin 2) : Option (Fin 2 × Dir × Fin 367) :=
  if q.val < 180 then
    if q.val < 84 then
      if q.val < 36 then
        if q.val < 12 then
          zf367Trans_0 q a
        else
          if q.val < 24 then
            zf367Trans_1 q a
          else
            zf367Trans_2 q a
      else
        if q.val < 60 then
          if q.val < 48 then
            zf367Trans_3 q a
          else
            zf367Trans_4 q a
        else
          if q.val < 72 then
            zf367Trans_5 q a
          else
            zf367Trans_6 q a
    else
      if q.val < 132 then
        if q.val < 108 then
          if q.val < 96 then
            zf367Trans_7 q a
          else
            zf367Trans_8 q a
        else
          if q.val < 120 then
            zf367Trans_9 q a
          else
            zf367Trans_10 q a
      else
        if q.val < 156 then
          if q.val < 144 then
            zf367Trans_11 q a
          else
            zf367Trans_12 q a
        else
          if q.val < 168 then
            zf367Trans_13 q a
          else
            zf367Trans_14 q a
  else
    if q.val < 276 then
      if q.val < 228 then
        if q.val < 204 then
          if q.val < 192 then
            zf367Trans_15 q a
          else
            zf367Trans_16 q a
        else
          if q.val < 216 then
            zf367Trans_17 q a
          else
            zf367Trans_18 q a
      else
        if q.val < 252 then
          if q.val < 240 then
            zf367Trans_19 q a
          else
            zf367Trans_20 q a
        else
          if q.val < 264 then
            zf367Trans_21 q a
          else
            zf367Trans_22 q a
    else
      if q.val < 324 then
        if q.val < 300 then
          if q.val < 288 then
            zf367Trans_23 q a
          else
            zf367Trans_24 q a
        else
          if q.val < 312 then
            zf367Trans_25 q a
          else
            zf367Trans_26 q a
      else
        if q.val < 348 then
          if q.val < 336 then
            zf367Trans_27 q a
          else
            zf367Trans_28 q a
        else
          if q.val < 360 then
            zf367Trans_29 q a
          else
            zf367Trans_30 q a

/-- Intermediate 367-state ZF machine (`211`-node unified `A_set` DAG + 8-state `4.dispatch`). -/
def zf367 : Machine 367 2 := ⟨zf367Trans⟩

theorem step_mkL_left367 {q q' : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf367 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf367, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right367 {q q' : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf367 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf367, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right367 {q q' : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf367 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf367, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left367 {q q' : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf367 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf367, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none367 {q : Fin 367} {a : Fin 2}
    (h : zf367Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf367 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf367, h, Tape.mk']

theorem nSteps_mkL_left_scan367 {q : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left367 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan367 {q : Fin 367} {a b : Fin 2}
    (h : zf367Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right367 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]

/-! ## 2. Canonical Root Configuration & 9-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg367 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 367 2 :=
  ⟨366, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf367ScanState : ℕ → Fin 367
  | 0 => 62
  | 1 => 51
  | 2 => 52
  | 3 => 53
  | 4 => 54
  | 5 => 55
  | 6 => 56
  | 7 => 57
  | 8 => 58
  | _ => 62

/-- Boolean check that scanning `rev` from `zf367ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
def scanZerosOk8 (z : ℕ) : List (Fin 2) → Bool
  | [] => true
  | b :: xs =>
    if b == 0 then (if 8 ≤ z then false else scanZerosOk8 (z + 1) xs) else scanZerosOk8 0 xs

theorem scanZerosOk8_mono {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    ∀ rev : List (Fin 2), scanZerosOk8 z₂ rev = true → scanZerosOk8 z₁ rev = true
  | [], _ => rfl
  | b :: xs, h => by
    rcases fin2_cases b with rfl | rfl
    · simp only [scanZerosOk8] at h ⊢
      by_cases hz2 : 8 ≤ z₂
      · simp [hz2] at h
      · have hz1 : ¬ (8 ≤ z₁) := by omega
        simp only [Fin.isValue, BEq.rfl, ↓reduceIte, Bool.ite_false_left, Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le] at h ⊢
        exact ⟨by omega, scanZerosOk8_mono (by omega) xs h.2⟩
    · exact h

theorem scanZerosOk8_tail {z : ℕ} {b : Fin 2} {xs : List (Fin 2)}
    (h : scanZerosOk8 z (b :: xs) = true) : scanZerosOk8 0 xs = true := by
  rcases fin2_cases b with rfl | rfl
  · simp only [scanZerosOk8] at h
    by_cases hz8 : 8 ≤ z
    · simp [hz8] at h
    · simp only [Fin.isValue, BEq.rfl, ↓reduceIte, Bool.ite_false_left, Bool.and_eq_true,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le] at h
      exact scanZerosOk8_mono (Nat.zero_le _) xs h.2
  · exact h

theorem scanZerosOk8_popBreakRev (k : ℕ) (rev : List (Fin 2))
    (hok : scanZerosOk8 0 (rev ++ [1]) = true) :
    scanZerosOk8 0 (popBreakRev k rev ++ [1]) = true := by
  induction rev generalizing k with
  | nil => exact hok
  | cons b xs ih =>
    have hxs : scanZerosOk8 0 (xs ++ [1]) = true := scanZerosOk8_tail hok
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero => exact hxs
      | succ k' => exact ih k' hxs
    · exact ih k hxs

theorem scanZerosOk8_rawContinueRev (m : ℕ) (rev : List (Fin 2))
    (hok : scanZerosOk8 0 (rev ++ [1]) = true) :
    scanZerosOk8 0 (rawContinueRev m rev ++ [1]) = true := by
  induction rev generalizing m with
  | nil => cases m <;> exact hok
  | cons b xs ih =>
    cases m with
    | zero => exact hok
    | succ m' =>
      have hxs : scanZerosOk8 0 (xs ++ [1]) = true := scanZerosOk8_tail hok
      rcases fin2_cases b with rfl | rfl
      · exact ih (m' + 1) hxs
      · exact ih m' hxs

theorem zf367Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf367 rev.length ⟨zf367ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf367ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
  induction rev generalizing z R with
  | nil => exact ⟨z, hz, rfl⟩
  | cons a xs ih =>
    rcases fin2_cases a with rfl | rfl
    · simp only [scanZerosOk8] at hok
      by_cases hz8 : 8 ≤ z
      · simp [hz8] at hok
      · simp only [Fin.isValue, BEq.rfl, ↓reduceIte, Bool.ite_false_left, Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le] at hok
        have hz7 : z ≤ 7 := by omega
        have htr0 : zf367Trans (zf367ScanState z) 0 = some (0, .left, zf367ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf367 ⟨zf367ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf367ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left367 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf367Trans (zf367ScanState z) 1 = some (1, .left, zf367ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf367 ⟨zf367ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf367ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left367 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf367Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf367 (2 * (8 - z) + 1) ⟨zf367ScanState z, Tape.mkL default R⟩ =
      some ⟨59, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right367 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf367Trans (zf367ScanState z) 0 = some (0, .left, zf367ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf367 ⟨zf367ScanState z, Tape.mkL default R⟩ =
        some ⟨zf367ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left367 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf367 ⟨59, Tape.mk' default (R.cons 0)⟩ =
        some ⟨59, Tape.mk' default R⟩ := by
      rw [step_mk'_right367 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_367 (R : ListBlank (Fin 2)) :
    step zf367 ⟨59, Tape.mk' default (R.cons 1)⟩ =
      some ⟨366, Tape.mk' LB01 R⟩ :=
  step_mk'_right367 (by rfl) default R

theorem scan_reaches_main0_367 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf367 s ⟨zf367ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨366, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf367Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf367Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_367 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState367 : ℕ → Fin 367
  | 0 => 60
  | _ => 61

def continueState367 : ℕ → Fin 367
  | 0 => 62
  | 1 => 63
  | _ => 64

def isLeafState367 (q : Fin 367) : Bool :=
  29 ≤ q.val && q.val ≤ 50

def isLeafInc367 (q : Fin 367) : Bool :=
  q.val % 2 == 0

def leafReg367 (q : Fin 367) : Fin 11 :=
  match q.val with
  | 45 | 46 => 0
  | 43 | 44 => 1
  | 41 | 42 => 2
  | 37 | 38 => 3
  | 35 | 36 => 4
  | 33 | 34 => 5
  | 29 | 30 => 6
  | 49 | 50 => 7
  | 47 | 48 => 8
  | 31 | 32 => 9
  | _ => 10

inductive WalkRes367 where
  | halt (q : Fin 367) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 367) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 367) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape367 (q : Fin 367) (walked : List (Fin 2)) : List (Fin 2) → WalkRes367
  | [] => .outOfFuel
  | b :: rem =>
    match zf367Trans q b with
    | none => .halt q walked (b :: rem)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rem else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState367 q' then .regLeaf q' (walked ++ [w]) rem
        else walkTape367 q' (walked ++ [w]) rem
      else .outOfFuel

/-! ## 3. Ported Generic-Prefix Register-Machine Gadgets (`break`, `continue`, `sel`, `inc`, `decnz`) -/

section GenericPrefix367

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]
theorem continueState_step0 (k : Fin 2) :
    zf367Trans (continueState367 (k.val + 1)) 0 = some (0, .left, continueState367 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 2) :
    zf367Trans (continueState367 (k.val + 1)) 1 = some (0, .left, continueState367 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk2 : k ≤ 2) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf367 s ⟨continueState367 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨62, Tape.mkL (ListBlank.append w'.reverse L)
        (ListBlank.append (List.replicate (rev.length - w'.length) 0) R)⟩ := by
  induction rev generalizing k R with
  | nil =>
    intro w'
    have hk0 : k = 0 := by simp at h1; omega
    subst hk0
    exact ⟨0, rfl⟩
  | cons b xs ih =>
    intro w'
    cases k with
    | zero =>
      have hsub : (b :: xs).length - w'.length = 0 := by
        simp [w', rawContinueRev]
      refine ⟨0, ?_⟩
      rw [hsub, List.replicate_zero, ListBlank.append, List.reverse_reverse]
      rfl
    | succ k' =>
      have hk'3 : k' < 2 := by omega
      rcases fin2_cases b with rfl | rfl
      · have htr0 := continueState_step0 ⟨k', hk'3⟩
        have hstep : step zf367
            ⟨continueState367 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState367 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left367 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk2 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf367
            ⟨continueState367 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState367 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left367 htr1 _ _
        obtain ⟨s, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h1; omega) (R.cons 0)
        have hw'_eq : (rawContinueRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le k' xs
        have hsub : (1 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩

omit hpre in
theorem continue_k_reaches_main0 (k : ℕ) (hk2 : k ≤ 2) (slot : ℕ) (P : List (Fin 2))
    (h1 : k ≤ P.count 1) (hsl : P.length ≤ slot)
    (hok : scanZerosOk8 0 (P.reverse ++ [1]) = true) (regs : List ℕ) :
    let ip' := (popContinueRev k P.reverse).reverse
    ∃ s, 1 ≤ s ∧
      nSteps zf367 s ⟨continueState367 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg367 pre slot ip' regs) := by
  intro ip'
  have h1_rev : k ≤ P.reverse.count 1 := by rwa [List.count_reverse]
  obtain ⟨s₁, hs₁⟩ := continue_scan_to_64 k hk2 P.reverse h1_rev LB01
    (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre) (regsTape regs))
  let raw := rawContinueRev k P.reverse
  have hlen_raw : raw.length ≤ P.length := by
    rw [← P.length_reverse]; exact rawContinueRev_length_le k P.reverse
  have hlen_ip' : ip'.length ≤ raw.length := by
    dsimp only [ip', raw]
    rw [popContinueRev_eq_zero_rawContinueRev, List.length_reverse]
    exact popContinueRev_length_le 0 _
  have hok_raw : scanZerosOk8 0 (raw.reverse.reverse ++ [1]) = true := by
    rw [List.reverse_reverse]
    exact scanZerosOk8_rawContinueRev k P.reverse hok
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_367 0 (by decide) raw.reverse hok_raw
    (ListBlank.append (List.replicate (P.reverse.length - raw.reverse.length) 0)
      (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
        (regsTape regs)))
  have hraw_pad : raw.reverse = ip' ++ List.replicate (raw.length - ip'.length) 0 := by
    dsimp only [ip', raw]
    rw [popContinueRev_eq_zero_rawContinueRev, List.length_reverse]
    exact popContinueRev_zero_pad _
  have htot : (raw.length - ip'.length) + (P.reverse.length - raw.reverse.length) +
      (slot - P.length) = slot - ip'.length := by
    simp only [List.length_reverse]; omega
  have hR : ListBlank.append raw.reverse
      (ListBlank.append (List.replicate (P.reverse.length - raw.reverse.length) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))) =
      ListBlank.append (ip' ++ List.replicate (slot - ip'.length) 0 ++ encodeRegs pre)
        (regsTape regs) := by
    conv_lhs => arg 1; rw [hraw_pad]
    rw [← ListBlank.append_assoc, List.append_assoc ip', ← List.replicate_add,
      ← ListBlank.append_assoc, ← List.append_assoc, List.append_assoc ip', ← List.replicate_add,
      htot]
  rw [hR] at hs₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem break_scan_to_64 (k : ℕ) (hk1 : k ≤ 1) (rev : List (Fin 2))
    (h0 : k + 1 ≤ rev.count 0) (L R : ListBlank (Fin 2)) :
    let w' := (popBreakRev k rev).reverse
    ∃ s, 1 ≤ s ∧ nSteps zf367 s ⟨breakState367 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨62, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf367 ⟨60, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨62, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left367 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'0 : k' = 0 := by omega
        have htr0 : zf367Trans (breakState367 (k' + 1)) 0 = some (0, .left, breakState367 k') := by
          subst hk'0; rfl
        have hstep : step zf367
            ⟨breakState367 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState367 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left367 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf367Trans (breakState367 k) 1 = some (0, .left, breakState367 k) := by
        match k with | 0 | 1 => rfl | _ + 2 => omega
      have hstep : step zf367 ⟨breakState367 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState367 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left367 htr1 _ _
      obtain ⟨s, hs1, hs⟩ := ih k hk1 (by simpa using h0) (R.cons 0)
      have hw'_eq : (popBreakRev k xs).reverse = w' := rfl
      have hlen_le : w'.length ≤ xs.length := by
        rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k xs
      have hsub : (1 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
      rw [hw'_eq, append_replicate_cons, ← hsub] at hs
      exact ⟨s + 1, by omega, step_nSteps hstep hs⟩

omit hpre in
theorem break_k_reaches_main0 (k : ℕ) (hk1 : k ≤ 1) (slot : ℕ) (P : List (Fin 2))
    (hsl : P.length ≤ slot) (hok : scanZerosOk8 0 (P.reverse ++ [1]) = true) (regs : List ℕ) :
    let ip' := (popBreakRev k P.reverse).reverse
    ∃ s, 1 ≤ s ∧
      nSteps zf367 s ⟨breakState367 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg367 pre (breakSlot k slot P) ip' regs) := by
  intro ip'
  by_cases hlt : k + 1 ≤ P.count 0
  · have hlt_rev : k + 1 ≤ P.reverse.count 0 := by rwa [List.count_reverse]
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := break_scan_to_64 k hk1 P.reverse hlt_rev LB01
      (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre) (regsTape regs))
    have hhead := popBreakRev_head_one k P.reverse hlt_rev
    have hip'_rev : ip'.reverse = 1 :: ip'.reverse.tail := by simpa [ip'] using hhead
    have hok' : scanZerosOk8 0 (ip'.reverse.tail ++ [1]) = true := by
      have hfull : scanZerosOk8 0 (ip'.reverse ++ [1]) = true := by
        simpa [ip'] using scanZerosOk8_popBreakRev k P.reverse hok
      rw [hip'_rev] at hfull
      exact scanZerosOk8_tail hfull
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_367 0 (by decide) ip'.reverse.tail.reverse
      (by simpa [List.reverse_reverse] using hok')
      ((ListBlank.append (List.replicate (P.reverse.length - ip'.length) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))).cons 1)
    rw [List.reverse_reverse] at hs₂
    have hlen_le : ip'.length ≤ P.length := by
      have := popBreakRev_length_le k P.reverse; simpa [ip'] using this
    have hpad : P.reverse.length - ip'.length + (slot - P.length) = slot - ip'.length := by
      simp; omega
    have hR : ListBlank.append ip'.reverse.tail.reverse
        ((ListBlank.append (List.replicate (P.reverse.length - ip'.length) 0)
          (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
            (regsTape regs))).cons 1) =
        ListBlank.append (ip' ++ List.replicate (slot - ip'.length) 0 ++ encodeRegs pre)
          (regsTape regs) := by
      have hip'_snoc : ip'.reverse.tail.reverse ++ [1] = ip' := by
        conv_rhs => rw [← List.reverse_reverse ip', hip'_rev]
        simp
      rw [append_cons_snoc, ← ListBlank.append_assoc, hip'_snoc, ← ListBlank.append_assoc,
        ← List.append_assoc, List.append_assoc ip', ← List.replicate_add, hpad]
    rw [hR] at hs₂
    have hbs : breakSlot k slot P = slot := by unfold breakSlot; split <;> omega
    rw [hbs]
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩
  · have hle : P.reverse.count 0 ≤ k := by rw [List.count_reverse]; omega
    obtain ⟨hpop_nil, hpop_full⟩ := popBreakRev_overflow k P.reverse hle
    have hip'_nil : ip' = [] := by simp [ip', hpop_nil]
    set full_rev := P.reverse ++ [1] ++ List.replicate (k + 1) 0
    have hL_eq : ListBlank.append P.reverse LB01 =
        ListBlank.append full_rev default := by
      unfold full_rev
      rw [ListBlank.append_assoc, ListBlank.append_assoc]
      simp only [ListBlank.append, append_replicate_zero_default]
    have hfull0 : k + 1 ≤ full_rev.count 0 := by
      unfold full_rev; simp; omega
    rw [hL_eq]
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := break_scan_to_64 k hk1 full_rev hfull0 default
      (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre) (regsTape regs))
    have hw_rev : (popBreakRev k full_rev).reverse.reverse.tail =
        List.replicate (P.reverse.count 0) 0 := by
      rw [List.reverse_reverse, hpop_full, List.tail_cons]
    have hw_len : (popBreakRev k full_rev).reverse.length = P.count 0 + 1 := by
      rw [List.length_reverse, hpop_full, List.length_cons, List.length_replicate,
        List.count_reverse]
    have hfull_len : full_rev.length - (popBreakRev k full_rev).reverse.length =
        P.length + (k - P.count 0) + 1 := by
      rw [hw_len]; unfold full_rev; simp; omega
    rw [hw_rev, hfull_len, append_replicate_zero_default] at hs₁
    have hbounce := zf367Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_367
      (ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))))
    have hbs : breakSlot k slot P = slot + (k - P.count 0) + 1 := by
      unfold breakSlot; split <;> omega
    have hpad : P.length + (k - P.count 0) + 1 + (slot - P.length) =
        slot + (k - P.count 0) + 1 := by omega
    rw [hip'_nil, hbs]
    have hR : ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs)) =
        ListBlank.append (([] : List (Fin 2)) ++
          List.replicate (slot + (k - P.count 0) + 1 - ([] : List (Fin 2)).length) 0 ++
          encodeRegs pre) (regsTape regs) := by
      dsimp only [List.nil_append, List.length_nil, Nat.sub_zero]
      rw [← ListBlank.append_assoc, ← List.append_assoc, ← List.replicate_add, hpad]
    have htot := nSteps_bind_eq hs₁ (nSteps_bind_eq hbounce hroot)
    rw [hR] at htot
    exact ⟨_, by omega, htot⟩

/-!
## 4. Moving `00` Selector (`zf393SelRight`, `1.sel`), `1.inc`, `1.decnz`, & Leaf Gadgets
-/

/-- Selector tape suffix with `m` registers (`0 ≤ m ≤ 11`) shifted to the right of `00`:
`encodeRegs (pre ++ regs.take (11 - m))` followed by `(regsTape (regs.drop (11 - m))).cons 0`.
When `m = 0` (`regs.length = 11`), this equals
`ListBlank.append (encodeRegs pre) (regsTape regs)`. -/
theorem ret1_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf367
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have h2 : step zf367
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan367 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (encodeRegs rs).length
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeRegs rs) R)⟩ := by
  induction rs using List.reverseRecOn generalizing R with
  | nil => rfl
  | append_singleton rs u ih =>
    rw [encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil, List.reverse_append,
      ListBlank.append_assoc, ListBlank.append_assoc]
    have h1 := ret1_scan_reg u (ListBlank.append (encodeRegs rs).reverse L) R
    have h2 := ih (ListBlank.append (encodeReg u) R)
    have hcomb := nSteps_bind_eq h1 h2
    have hlen : u + 2 + (encodeRegs rs).length =
        (encodeRegs rs ++ encodeReg u).length := by
      rw [List.length_append, encodeReg_length]; omega
    rwa [hlen] at hcomb

theorem ret1_finish (rs : List ℕ) (z : ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf367
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hz2 : step zf367
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan367 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf367
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨60, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf367
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have h2 : step zf367
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan367 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (encodeRegs rs).length
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeRegs rs) R)⟩ := by
  induction rs using List.reverseRecOn generalizing R with
  | nil => rfl
  | append_singleton rs u ih =>
    rw [encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil, List.reverse_append,
      ListBlank.append_assoc, ListBlank.append_assoc]
    have h1 := ret2_scan_reg u (ListBlank.append (encodeRegs rs).reverse L) R
    have h2 := ih (ListBlank.append (encodeReg u) R)
    have hcomb := nSteps_bind_eq h1 h2
    have hlen : u + 2 + (encodeRegs rs).length =
        (encodeRegs rs ++ encodeReg u).length := by
      rw [List.length_append, encodeReg_length]; omega
    rwa [hlen] at hcomb

theorem ret2_finish (rs : List ℕ) (z : ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨61, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf367
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hz2 : step zf367
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan367 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf367
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨61, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf367
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan367 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf367
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs).reverse L) R⟩ := by
  induction rs generalizing L with
  | nil => rfl
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    have h1 := sel_scan_reg u L (ListBlank.append (encodeRegs rs) R)
    have h2 := ih (ListBlank.append (encodeReg u).reverse L)
    have hcomb := nSteps_bind_eq h1 h2
    have hrev : ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (encodeReg u).reverse L) =
        ListBlank.append (encodeReg u ++ encodeRegs rs).reverse L := by
      rw [← ListBlank.append_assoc, ← List.reverse_append]
    have hlen : u + 2 + (encodeRegs rs).length =
        (encodeReg u ++ encodeRegs rs).length := by
      rw [List.length_append, encodeReg_length]
    rw [hlen, hrev] at hcomb
    exact hcomb

/-- One pass of `1.sel` (`State 17`) on `zf393SelRight pre m regs` (`m < 11`) shifts one register
across `00` (`m ↦ m + 1`) and returns to `6.break.0` (`State 60`). -/
theorem sel_pass_to_61 (m : ℕ) (hm : m < 11) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 11)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨17, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf393SelRight pre m regs))⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (zf393SelRight pre (m + 1) regs))⟩ := by
  have htake : regs.take (11 - m) = regs.take (10 - m) ++ [regs[10 - m]] := by
    have h11 : 11 - m = (10 - m) + 1 := by omega
    rw [h11, List.take_add_one, getElem?_pos regs (10 - m) (by omega), Option.toList_some]
  set v := regs[10 - m]
  set rs_pre := pre ++ regs.take (10 - m)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  have hrs_split : pre ++ regs.take (11 - m) = rs_pre ++ [v] := by
    rw [htake, List.append_assoc]
  unfold zf393SelRight
  rw [hrs_split, encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil,
    ListBlank.append_assoc]
  set R_tail := regsTape (regs.drop (11 - m))
  have hs1 : step zf367
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan367 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf367 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf367 (u₀ + 2)
        ⟨18, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀)
            (ListBlank.append (encodeRegs rs_rest)
              (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ =
        some ⟨20, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest)
            (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))
      have ha1 := step_mk'_right367 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan367 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right367 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
        (ListBlank.append (List.replicate u₀ 1) (L_z.cons 1)) R_u0
      have hc := step_nSteps ha1 (nSteps_bind_eq hasc (step_one ha2))
      have henc : ((ListBlank.append (List.replicate u₀ 1) (L_z.cons 1)).cons 0) =
          ListBlank.append (encodeReg u₀).reverse L_z := by
        rw [append_replicate_cons, append_encodeReg_reverse]
      have hlen : u₀ + 1 + 1 = u₀ + 2 := rfl
      rwa [hlen, henc] at hc
    have hrest := sel_scan_regs rs_rest (ListBlank.append (encodeReg u₀).reverse L_z)
      (ListBlank.append (encodeReg v) (R_tail.cons 0))
    have hc := nSteps_bind_eq hfirst hrest
    have hrev : ListBlank.append (encodeRegs rs_rest).reverse
        (ListBlank.append (encodeReg u₀).reverse L_z) =
        ListBlank.append (encodeReg u₀ ++ encodeRegs rs_rest).reverse L_z := by
      rw [← ListBlank.append_assoc, ← List.reverse_append]
    have hlen : u₀ + 2 + (encodeRegs rs_rest).length =
        (encodeReg u₀ ++ encodeRegs rs_rest).length := by
      rw [List.length_append, encodeReg_length]
    rw [hlen, hrev] at hc
    exact hc
  set L_pre := ListBlank.append (encodeRegs rs_pre).reverse L_z
  have hv_scan := sel_scan_reg v L_pre (R_tail.cons 0)
  rw [append_encodeReg_reverse] at hv_scan
  set L_ones := ListBlank.append (List.replicate (v + 1) 1) L_pre
  have hd0 : step zf367 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left367 (by rfl) _ _
  have he0 : step zf367 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left367 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan367 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
    ((R_tail.cons 0).cons 1)
  have henc_v : ListBlank.append (List.replicate (v + 1) 1) ((R_tail.cons 0).cons 1) =
      ((ListBlank.append (encodeReg v) R_tail).cons 1) := by
    rw [append_replicate_inner_cons, append_encodeReg]
  rw [henc_v] at hf_ones
  obtain ⟨rs_init, u_last, hpre_snoc⟩ : ∃ rs_init u_last, rs_pre = rs_init ++ [u_last] := by
    rcases rs_pre.eq_nil_or_concat with hnil | ⟨rs_init, u_last, hcat⟩
    · exact absurd hnil hrs_ne
    · exact ⟨rs_init, u_last, by rw [hcat, List.concat_eq_append]⟩
  have hL_pre_0 : L_pre = (ListBlank.append (List.replicate (u_last + 1) 1)
      (ListBlank.append (encodeRegs rs_init).reverse L_z)).cons 0 := by
    simp only [L_pre, hpre_snoc, encodeRegs_append, encodeRegs_cons, encodeRegs_nil,
      List.append_nil, List.reverse_append, ListBlank.append_assoc, append_encodeReg_reverse]
  have hf0 : step zf367 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right367 (by rfl) _ _
  have he1 : step zf367 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left367 (by rfl) _ _
  obtain ⟨s_ret, _, hret⟩ := ret1_finish rs_pre z L ((ListBlank.append (encodeReg v) R_tail).cons 0)
  have hdrop : regs.drop (11 - (m + 1)) = v :: regs.drop (11 - m) := by
    have hsub1 : 11 - (m + 1) = 10 - m := by omega
    have hsub2 : 11 - m = (10 - m) + 1 := by omega
    rw [hsub1, hsub2]
    exact (List.getElem_cons_drop (by omega)).symm
  have hsub_take : 11 - (m + 1) = 10 - m := by omega
  rw [hdrop, hsub_take, regsTape_cons]
  exact ⟨_, by omega, step_nSteps hs1 (nSteps_bind_eq hscan0 (nSteps_bind_eq h18_to_20
    (nSteps_bind_eq hv_scan (step_nSteps hd0 (step_nSteps he0 (nSteps_bind_eq hf_ones
      (step_nSteps hf0 (step_nSteps he1 hret))))))))⟩

/-- Complete single selector pass (`1.sel` + `2.ret1` + `6.break.0`): shifts `m ↦ m + 1`
and appends `[1]` to `walked ++ List.replicate m 1`. -/
theorem sel_step_reaches_main0 (m : ℕ) (hm : m < 11) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + m + 4 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf393SelRight pre m regs))⟩ =
      some ⟨366, Tape.mk' LB01
        (ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++
          List.replicate (slot - (walked.length + m + 1)) 0)
          (zf393SelRight pre (m + 1) regs))⟩ := by
  set P := walked ++ List.replicate m 1 ++ [0]
  set z := slot - (walked.length + m + 1) - 3
  have hz_eq : slot - (walked.length + m + 1) = z + 3 := by omega
  rw [hz_eq]
  obtain ⟨s₁, _, hs₁⟩ := @sel_pass_to_61 pre hpre m hm z regs hregs
    (ListBlank.append P.reverse LB01)
  set R_sel := ListBlank.append (List.replicate (z + 3) 0) (zf393SelRight pre (m + 1) regs)
  have hP_rev : ListBlank.append P.reverse LB01 =
      (ListBlank.append (walked ++ List.replicate m 1).reverse LB01).cons 0 := by
    simp [P, List.reverse_append]
  have hb0 : step zf367 ⟨60, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨62, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left367 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_367 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf393SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf367
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan367 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf367
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf367 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs).reverse L) R⟩ := by
  induction rs generalizing L with
  | nil => rfl
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    have h1 := inc_scan_reg u L (ListBlank.append (encodeRegs rs) R)
    have h2 := ih (ListBlank.append (encodeReg u).reverse L)
    have hcomb := nSteps_bind_eq h1 h2
    have hrev : ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (encodeReg u).reverse L) =
        ListBlank.append (encodeReg u ++ encodeRegs rs).reverse L := by
      rw [← ListBlank.append_assoc, ← List.reverse_append]
    have hlen : u + 2 + (encodeRegs rs).length =
        (encodeReg u ++ encodeRegs rs).length := by
      rw [List.length_append, encodeReg_length]
    rw [hlen, hrev] at hcomb
    exact hcomb

/-- `1.inc` (`State 13`) on `zf393SelRight pre (11 - r.val) regs` increments `regs[r.val]`
and returns to `6.break.0` (`State 60`). -/
theorem inc_pass_to_61 (r : Fin 11) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 11)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨13, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf393SelRight pre (11 - r.val) regs))⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0)
          (ListBlank.append (encodeRegs pre) (regsTape (regs.set r.val (regs[r.val] + 1)))))⟩ := by
  have hsub : 11 - (11 - r.val) = r.val := by omega
  unfold zf393SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf367
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan367 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf367 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf367 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right367 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan367 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right367 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
        (ListBlank.append (List.replicate u₀ 1) (L_z.cons 1)) R_u0
      have hc := step_nSteps ha1 (nSteps_bind_eq hasc (step_one ha2))
      have henc : ((ListBlank.append (List.replicate u₀ 1) (L_z.cons 1)).cons 0) =
          ListBlank.append (encodeReg u₀).reverse L_z := by
        rw [append_replicate_cons, append_encodeReg_reverse]
      have hlen : u₀ + 1 + 1 = u₀ + 2 := rfl
      rwa [hlen, henc] at hc
    have hrest := inc_scan_regs rs_rest (ListBlank.append (encodeReg u₀).reverse L_z)
      (R_after.cons 0)
    have hc := nSteps_bind_eq hfirst hrest
    have hrev : ListBlank.append (encodeRegs rs_rest).reverse
        (ListBlank.append (encodeReg u₀).reverse L_z) =
        ListBlank.append (encodeReg u₀ ++ encodeRegs rs_rest).reverse L_z := by
      rw [← ListBlank.append_assoc, ← List.reverse_append]
    have hlen : u₀ + 2 + (encodeRegs rs_rest).length =
        (encodeReg u₀ ++ encodeRegs rs_rest).length := by
      rw [List.length_append, encodeReg_length]
    rw [hlen, hrev] at hc
    exact hc
  have hd0 : step zf367
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left367 (by rfl) _ _
  obtain ⟨s_ret, _, hret⟩ := ret1_finish rs_pre z L (R_after.cons 1)
  have hset : ListBlank.append (encodeRegs rs_pre) (R_after.cons 1) =
      ListBlank.append (encodeRegs pre) (regsTape (regs.set r.val (regs[r.val] + 1))) := by
    have hdrop : regs.drop r.val = regs[r.val] :: regs.drop (r.val + 1) :=
      (List.getElem_cons_drop (by omega)).symm
    have henc1 : (regsTape (regs[r.val] :: regs.drop (r.val + 1))).cons 1 =
        regsTape ((regs[r.val] + 1) :: regs.drop (r.val + 1)) := by
      rw [regsTape_cons, regsTape_cons, append_encodeReg, append_encodeReg]
      rfl
    simp only [R_after, rs_pre, hdrop, henc1, encodeRegs_append,
      ListBlank.append_assoc]
    rw [← regsTape_append, ← list_take_set_drop regs r.val (regs[r.val] + 1) (by omega)]
  rw [hset] at hret
  exact ⟨_, by omega, step_nSteps hs1 (nSteps_bind_eq hscan0
    (nSteps_bind_eq h14_to_16 (step_nSteps hd0 hret)))⟩

theorem inc_step_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (@rootCfg367 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  set m := 11 - r.val
  set z := slot - (walked.length + m) - 3
  have hz_eq : slot - (walked.length + m) = z + 3 := by omega
  rw [hz_eq]
  obtain ⟨s₁, _, hs₁⟩ := @inc_pass_to_61 pre hpre r z regs hregs
    (ListBlank.append (walked ++ List.replicate m 1).reverse LB01)
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_m : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  have hlen_m : (walked ++ List.replicate m 1).length ≤ slot := by simp; omega
  obtain ⟨s₂, _, hs₂⟩ := @break_k_reaches_main0 pre 0 (by decide) slot
    (walked ++ List.replicate m 1) hlen_m hok_m (regs.set r.val (regs[r.val] + 1))
  have hsub_m : slot - (walked ++ List.replicate m 1).length = z + 3 := by
    rw [List.length_append, List.length_replicate]; exact hz_eq
  rw [← ListBlank.append_assoc] at hs₁
  rw [hsub_m] at hs₂
  have hpop : (popBreakRev 0 (walked ++ List.replicate m 1).reverse).reverse = retStack walked := by
    rw [List.reverse_append, List.reverse_replicate, popBreakRev_replicate_one_append]
    rfl
  rw [hpop, breakSlot_append_ones] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem decnz_shift_right (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right367 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf367 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right367 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan367 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right367 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
        (ListBlank.append (List.replicate u 1) (L.cons 0)) R_rs
      have hc := step_nSteps ha1 (nSteps_bind_eq hasc (step_one ha2))
      have hlen : u + 1 + 1 = u + 2 := rfl
      have hrep1 : ((ListBlank.append (List.replicate u 1) (L.cons 0)).cons 1) =
          ListBlank.append (List.replicate (u + 1) 1) (L.cons 0) := by
        rw [List.replicate_succ, ListBlank.append]
      rwa [hlen, hrep1] at hc
    obtain ⟨s₂, _, hs₂⟩ := ih (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0))
    have hL_eq : ((ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)).cons 0) =
        ListBlank.append (encodeReg u).reverse (L.cons 0) := by
      rw [append_encodeReg_reverse]
    rw [hL_eq, ← ListBlank.append_assoc, ← List.reverse_append] at hs₂
    exact ⟨_, by omega, nSteps_bind_eq h1 hs₂⟩

theorem decnz_shift_left (rs : List ℕ) (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf367 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right367 (by rfl) L default
    have h2 : step zf367 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left367 (by rfl), default_cons_zero]
    have h3 : step zf367 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left367 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf367
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right367 (by rfl) _ _
    have h2 : step zf367
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right367 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan367 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf367 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left367 (by rfl) _ _
    have h4 : step zf367 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left367 (by rfl) _ _
    have h5 : step zf367
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right367 (by rfl) _ _
    have h6 : step zf367
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right367 (by rfl) _ _
    rw [hL_u_eq] at hscan h3
    obtain ⟨s_rest, _, hrest⟩ := ih (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0)
    have henc_u : (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) =
        ListBlank.append (encodeReg u).reverse L := by
      rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
    rw [henc_u] at h6
    rw [henc_u, ← ListBlank.append_assoc, ← List.reverse_append, ← encodeRegs_cons] at hrest
    exact ⟨_, by omega, step_nSteps h1 (step_nSteps h2 (nSteps_bind_eq hscan
      (step_nSteps h3 (step_nSteps h4 (step_nSteps h5 (step_nSteps h6 hrest))))))⟩

/-- `1.decnz` (`State 5`) on `zf393SelRight pre (11 - r.val) regs` shifts `slot` right by `+ 1`,
returning to `61` (`6.break.1`) with `regs` when `regs[r.val] = 0`, or to `60` (`6.break.0`)
with `regs.set r.val (regs[r.val] - 1)` when `0 < regs[r.val]`. -/
theorem decnz_pass_to_break (r : Fin 11) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 11)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨5, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        ⟨61, Tape.mkL L
          (ListBlank.append (List.replicate (z + 4) 0)
            (ListBlank.append (encodeRegs pre) (regsTape regs)))⟩
      else
        ⟨60, Tape.mkL L
          (ListBlank.append (List.replicate (z + 4) 0)
            (ListBlank.append (encodeRegs pre)
              (regsTape (regs.set r.val (regs[r.val] - 1)))))⟩) := by
  have hsub : 11 - (11 - r.val) = r.val := by omega
  unfold zf393SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf367
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right367 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan367 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf367
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf367
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right367 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right367 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf367 s_sh
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse (L_z.cons 0)) R_after⟩ := by
    obtain ⟨k, rfl⟩ : ∃ k, s_sh = k + 1 := ⟨s_sh - 1, by omega⟩
    rw [nSteps_succ, h6_eq_8, ← nSteps_succ]
    exact hshift
  set L_pre := ListBlank.append (encodeRegs rs_pre).reverse (L_z.cons 0)
  have hdrop : regs.drop r.val = regs[r.val] :: regs.drop (r.val + 1) :=
    (List.getElem_cons_drop (by omega)).symm
  set v := regs[r.val]
  set rs_tail := regs.drop (r.val + 1)
  have hR_after : R_after =
      ListBlank.append (List.replicate (v + 1) 1) ((regsTape rs_tail).cons 0) := by
    rw [← append_encodeReg]
    simp only [R_after, hdrop, regsTape_cons]
  set R_t0 := (regsTape rs_tail).cons 0
  have hscan_v := nSteps_mk'_right_scan367 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf367
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left367 (by rfl) _ _
  have hd1 : step zf367
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left367 (by rfl) _ _
  cases hv : v with
  | zero =>
    simp only [hv, ↓reduceIte, List.replicate_zero, ListBlank.append] at *
    obtain ⟨rs_init, u_last, hpre_snoc⟩ : ∃ rs_init u_last, rs_pre = rs_init ++ [u_last] := by
      rcases rs_pre.eq_nil_or_concat with hnil | ⟨rs_init, u_last, hcat⟩
      · exact absurd hnil hrs_ne
      · exact ⟨rs_init, u_last, by rw [hcat, List.concat_eq_append]⟩
    have hL_pre_0 : L_pre = (ListBlank.append (List.replicate (u_last + 1) 1)
        (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0))).cons 0 := by
      simp only [L_pre, hpre_snoc, encodeRegs_append, encodeRegs_cons, encodeRegs_nil,
        List.append_nil, List.reverse_append, ListBlank.append_assoc, append_encodeReg_reverse]
    have hg0 : step zf367 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left367 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan367 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
      (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)) ((R_t0.cons 1).cons 0)
    have hL_z_cons : L_z.cons 0 = ListBlank.append (List.replicate ((z + 1) + 2) 0) (L.cons 1) := by
      rfl
    rw [hL_z_cons] at hscan_last
    obtain ⟨s_ret, _, hret⟩ := ret2_finish rs_init (z + 1) L
      (ListBlank.append (List.replicate (u_last + 1) 1) ((R_t0.cons 1).cons 0))
    have hR_eq : ListBlank.append (encodeRegs rs_init)
        (ListBlank.append (List.replicate (u_last + 1) 1) ((R_t0.cons 1).cons 0)) =
        ListBlank.append (encodeRegs pre) (regsTape regs) := by
      have henc0 : (R_t0.cons 1) = regsTape (0 :: rs_tail) := rfl
      have henc_u : ListBlank.append (List.replicate (u_last + 1) 1)
          ((regsTape (0 :: rs_tail)).cons 0) =
          ListBlank.append (encodeReg u_last) (regsTape (0 :: rs_tail)) := by
        rw [append_encodeReg]
      have henc_cat : encodeRegs rs_init ++ encodeReg u_last =
          encodeRegs (rs_init ++ [u_last]) := by
        simp [encodeRegs_append, encodeRegs_cons, encodeRegs_nil]
      have hr_list : rs_init ++ [u_last] ++ (0 :: rs_tail) = pre ++ regs := by
        rw [← hpre_snoc, ← hdrop]
        dsimp only [rs_pre]
        rw [List.append_assoc, List.take_append_drop]
      rw [henc0, henc_u, ← ListBlank.append_assoc, henc_cat, ← regsTape_append, hr_list,
        regsTape_append]
    rw [hR_eq] at hret
    exact ⟨_, by omega, step_nSteps hs1 (nSteps_bind_eq hscan0 (nSteps_bind_eq h6_shift
      (nSteps_bind_eq hscan_v (step_nSteps he0 (step_nSteps hd1
        (step_nSteps hg0 (nSteps_bind_eq hscan_last hret)))))))⟩
  | succ v' =>
    have hpos : ¬ (v' + 1 = 0) := by omega
    simp only [hv, hpos, ↓reduceIte] at *
    have hg1 : step zf367
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right367 (by rfl) _ _
    have hh1 : step zf367
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right367 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
        ((ListBlank.append (List.replicate v' 1) L_pre).cons 1) R_t0
      have henc : (((ListBlank.append (List.replicate v' 1) L_pre).cons 1).cons 0) =
          ListBlank.append (encodeReg v').reverse L_pre := by
        rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
      rwa [henc] at h
    obtain ⟨s_left, _, hleft⟩ := decnz_shift_left rs_tail
      (ListBlank.append (encodeReg v').reverse L_pre)
    have hL_all : ListBlank.append (encodeRegs rs_tail).reverse
        (ListBlank.append (encodeReg v').reverse L_pre) =
        ListBlank.append (encodeRegs (rs_pre ++ [v'] ++ rs_tail)).reverse
          (ListBlank.append (List.replicate ((z + 1) + 2) 0) (L.cons 1)) := by
      simp only [L_pre, L_z, encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil,
        List.reverse_append, ListBlank.append_assoc]
      rfl
    rw [hL_all] at hleft
    obtain ⟨s_ret, _, hret⟩ := ret1_finish (rs_pre ++ [v'] ++ rs_tail) (z + 1) L default
    have hR_eq : ListBlank.append (encodeRegs (rs_pre ++ [v'] ++ rs_tail)) default =
        ListBlank.append (encodeRegs pre) (regsTape (regs.set r.val v')) := by
      change regsTape (rs_pre ++ [v'] ++ rs_tail) = _
      have hr_eq : rs_pre ++ [v'] ++ rs_tail = pre ++ regs.set r.val v' := by
        simp only [rs_pre, rs_tail, List.append_assoc, List.singleton_append]
        rw [← list_take_set_drop regs r.val v' (by omega)]
      rw [hr_eq, regsTape_append]
    rw [hR_eq] at hret
    exact ⟨_, by omega, step_nSteps hs1 (nSteps_bind_eq hscan0 (nSteps_bind_eq h6_shift
      (nSteps_bind_eq hscan_v (step_nSteps he0 (step_nSteps hd1
        (step_nSteps hg1 (step_nSteps hh1 (nSteps_bind_eq hleft hret))))))))⟩

/-- Complete `decnz_step_reaches_main0` on `m = 11 - r.val`: shifts `slot` right by `+ 1`,
erases all selector `1`s, and updates stack & registers for both `regs[r.val] = 0` (`break.1`)
and `0 < regs[r.val]` (`break.0` with `regs[r.val] - 1`). -/
theorem decnz_step_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧ nSteps zf367 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg367 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg367 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  set m := 11 - r.val
  set z := slot - (walked.length + m) - 3
  have hz_eq : slot - (walked.length + m) = z + 3 := by omega
  rw [hz_eq]
  obtain ⟨s₁, _, hs₁⟩ := @decnz_pass_to_break pre hpre r z regs hregs
    (ListBlank.append (walked ++ List.replicate m 1).reverse LB01)
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_m : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  have hlen_m : (walked ++ List.replicate m 1).length ≤ slot + 1 := by simp; omega
  have hsub_m : (slot + 1) - (walked ++ List.replicate m 1).length = z + 4 := by
    rw [List.length_append, List.length_replicate]; omega
  by_cases hv : regs[r.val] = 0
  · simp only [hv, ↓reduceIte] at hs₁ ⊢
    obtain ⟨s₂, _, hs₂⟩ := @break_k_reaches_main0 pre 1 (by decide) (slot + 1)
      (walked ++ List.replicate m 1) hlen_m hok_m regs
    rw [← ListBlank.append_assoc] at hs₁
    rw [hsub_m] at hs₂
    have hpop : (popBreakRev 1 (walked ++ List.replicate m 1).reverse).reverse =
        (popBreakRev 1 walked.reverse).reverse := by
      rw [List.reverse_append, List.reverse_replicate, popBreakRev_replicate_one_append]
    rw [hpop, breakSlot_append_ones] at hs₂
    exact ⟨_, by omega, nSteps_bind_eq hs₁ hs₂⟩
  · simp only [hv, ↓reduceIte] at hs₁ ⊢
    obtain ⟨s₂, _, hs₂⟩ := @break_k_reaches_main0 pre 0 (by decide) (slot + 1)
      (walked ++ List.replicate m 1) hlen_m hok_m (regs.set r.val (regs[r.val] - 1))
    rw [← ListBlank.append_assoc] at hs₁
    rw [hsub_m] at hs₂
    have hpop : (popBreakRev 0 (walked ++ List.replicate m 1).reverse).reverse =
        retStack walked := by
      rw [List.reverse_append, List.reverse_replicate, popBreakRev_replicate_one_append]
      rfl
    rw [hpop, breakSlot_append_ones] at hs₂
    exact ⟨_, by omega, nSteps_bind_eq hs₁ hs₂⟩

/-- Stage-3 `inc` leaf state for tape register `r : Fin 11` (`0=scratch3 .. 10=prooflist`). -/
def regIncStage3_367 : Fin 11 → Fin 367
  | 0 => 46
  | 1 => 44
  | 2 => 42
  | 3 => 38
  | 4 => 36
  | 5 => 34
  | 6 => 30
  | 7 => 50
  | 8 => 48
  | 9 => 32
  | 10 => 40

/-- Stage-3 `decnz` leaf state for tape register `r : Fin 11` (`0=scratch3 .. 10=prooflist`). -/
def regDecnzStage3_367 : Fin 11 → Fin 367
  | 0 => 45
  | 1 => 43
  | 2 => 41
  | 3 => 37
  | 4 => 35
  | 5 => 33
  | 6 => 29
  | 7 => 49
  | 8 => 47
  | 9 => 31
  | 10 => 39

theorem isLeafState_iff (q : Fin 367) :
    (29 ≤ q.val ∧ q.val ≤ 50) ↔
      (∃ r : Fin 11, q = regIncStage3_367 r) ∨ (∃ r : Fin 11, q = regDecnzStage3_367 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 10) :
    zf367Trans (regIncStage3_367 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_367 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 10) :
    zf367Trans (regDecnzStage3_367 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_367 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 11) :
    zf367Trans (regIncStage3_367 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 11) :
    zf367Trans (regDecnzStage3_367 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf367 j ⟨regIncStage3_367 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_367 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf367Trans (regIncStage3_367 r) 1 =
        some (1, .right, regIncStage3_367 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right367 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf367 j ⟨regDecnzStage3_367 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_367 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf367Trans (regDecnzStage3_367 r) 1 =
        some (1, .right, regDecnzStage3_367 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right367 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf367 ↔ Zf393RegHalts`
-/

theorem leafReg367_inc_spec (q : Fin 367) (hl : isLeafState367 q = true) (hi : isLeafInc367 q = true) :
    q = regIncStage3_367 (leafReg367 q) := by
  revert q hl hi; decide

theorem leafReg367_decnz_spec (q : Fin 367) (hl : isLeafState367 q = true) (hi : isLeafInc367 q = false) :
    q = regDecnzStage3_367 (leafReg367 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 367) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 367 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape367_sound (q : Fin 367) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape367 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf367 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf367 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf367 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf367 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape367]
    rcases htr : zf367Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none367 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left367 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf367 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right367 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState367 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape367 q' (walked ++ [w]) rem' with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hrec
              obtain ⟨s, hlen, hs, hnone⟩ := hrec
              refine ⟨s + 1, ?_, step_nSteps hstep1 hs, hnone⟩
              rw [List.length_append, List.length_singleton] at hlen; omega
            · rw [hout] at hrec
              obtain ⟨⟨b', heq⟩, s, _, hs⟩ := hrec
              exact ⟨⟨b', by simpa using heq⟩, s + 1, by omega, step_nSteps hstep1 hs⟩
            · rw [hout] at hrec
              obtain ⟨heq, s, _, hs⟩ := hrec
              exact ⟨by simpa using heq, s + 1, by omega, step_nSteps hstep1 hs⟩
            · trivial
        · simp [hw]

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 366`):
runs all `(11 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 11 - r.val`) followed by
`1.inc`, landing at `@rootCfg367 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape367 366 [] walked = .regLeaf (regIncStage3_367 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf367 s
        ⟨366, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg367 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf367 sw
        ⟨366, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_367 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape367_sound 366 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf367 s
        ⟨366, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (@rootCfg367 pre (breakSlot 0 slot walked) (retStack walked)
          (regs.set r.val (regs[r.val] + 1))) := by
    intro m k hmk
    induction k generalizing m with
    | zero =>
      have hm_eq : m = 11 - r.val := by omega
      subst hm_eq
      have hrep_split : List.replicate (11 - r.val) (1 : Fin 2) =
          List.replicate (10 - r.val) 1 ++ [1] := by
        have h11 : 11 - r.val = (10 - r.val) + 1 := by omega
        rw [h11, List.replicate_succ']
      rw [hrep_split, ListBlank.append_assoc]
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate (10 - r.val) 1)
          (ListBlank.append [1]
            (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
              (zf393SelRight pre (11 - r.val) regs))))
      have hones := stage3_walk_ones_inc r (10 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
            (zf393SelRight pre (11 - r.val) regs)))
      have hr10 : (⟨r.val + (10 - r.val), by omega⟩ : Fin 11) = 10 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf367
          ⟨regIncStage3_367 10, Tape.mk'
            (ListBlank.append (List.replicate (10 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
                (zf393SelRight pre (11 - r.val) regs)))⟩ =
          some ⟨13, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
              (zf393SelRight pre (11 - r.val) regs))⟩ := by
        have h := step_mk'_right367 (q := regIncStage3_367 10) (q' := 13) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (10 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
            (zf393SelRight pre (11 - r.val) regs))
        have hL_eq : ((ListBlank.append (List.replicate (10 - r.val) 1)
            (ListBlank.append walked.reverse LB01)).cons 1) =
            ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
              LB01 := by
          rw [hrep_split, List.reverse_append, List.reverse_append, List.reverse_replicate,
            ListBlank.append_assoc, ListBlank.append_assoc]
          rfl
        rwa [hL_eq] at h
      obtain ⟨sinc, _, hinc⟩ := @inc_step_reaches_main0 pre hpre r slot walked hsl hok regs hregs
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones (step_nSteps hs10 hinc))⟩
    | succ k' ih =>
      have hrm : r.val + m < 11 := by omega
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate m 1)
          (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
            (zf393SelRight pre m regs)))
      have hones := stage3_walk_ones_inc r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf393SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf367Trans (regIncStage3_367 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf367
          ⟨regIncStage3_367 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right367 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf393SelRight pre m regs))
        have hL_eq : ((ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01)).cons 0) =
            ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
              LB01 := by
          simp [List.reverse_append, ListBlank.append_assoc]
        rwa [hL_eq] at h
      obtain ⟨ssel, _, hsel⟩ := @sel_step_reaches_main0 pre hpre m (by omega) slot walked
        (by omega) hok regs hregs
      obtain ⟨srest, _, hrest⟩ := ih (m + 1) (by omega)
      rw [ListBlank.append_assoc, ListBlank.append_assoc] at hsel
      have hadd_assoc : walked.length + (m + 1) = walked.length + m + 1 := by omega
      rw [hadd_assoc] at hrest
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones
        (step_nSteps hs0 (nSteps_bind_eq hsel hrest)))⟩
  obtain ⟨s, hs1, hs⟩ := loop 0 (11 - r.val) (Nat.zero_add _)
  simp only [List.replicate_zero, Nat.add_zero, zf393SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 366`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape367 366 [] walked = .regLeaf (regDecnzStage3_367 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf367 s
        ⟨366, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg367 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg367 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf367 sw
        ⟨366, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_367 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape367_sound 366 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf367 s
        ⟨366, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg367 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg367 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
            (regs.set r.val (regs[r.val] - 1))) := by
    intro m k hmk
    induction k generalizing m with
    | zero =>
      have hm_eq : m = 11 - r.val := by omega
      subst hm_eq
      have hrep_split : List.replicate (11 - r.val) (1 : Fin 2) =
          List.replicate (10 - r.val) 1 ++ [1] := by
        have h11 : 11 - r.val = (10 - r.val) + 1 := by omega
        rw [h11, List.replicate_succ']
      rw [hrep_split, ListBlank.append_assoc]
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate (10 - r.val) 1)
          (ListBlank.append [1]
            (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
              (zf393SelRight pre (11 - r.val) regs))))
      have hones := stage3_walk_ones_decnz r (10 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
            (zf393SelRight pre (11 - r.val) regs)))
      have hr10 : (⟨r.val + (10 - r.val), by omega⟩ : Fin 11) = 10 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf367
          ⟨regDecnzStage3_367 10, Tape.mk'
            (ListBlank.append (List.replicate (10 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
                (zf393SelRight pre (11 - r.val) regs)))⟩ =
          some ⟨5, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
              (zf393SelRight pre (11 - r.val) regs))⟩ := by
        have h := step_mk'_right367 (q := regDecnzStage3_367 10) (q' := 5) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (10 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
            (zf393SelRight pre (11 - r.val) regs))
        have hL_eq : ((ListBlank.append (List.replicate (10 - r.val) 1)
            (ListBlank.append walked.reverse LB01)).cons 1) =
            ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
              LB01 := by
          rw [hrep_split, List.reverse_append, List.reverse_append, List.reverse_replicate,
            ListBlank.append_assoc, ListBlank.append_assoc]
          rfl
        rwa [hL_eq] at h
      obtain ⟨sdec, _, hdec⟩ := @decnz_step_reaches_main0 pre hpre r slot walked hsl hok regs hregs
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones (step_nSteps hs10 hdec))⟩
    | succ k' ih =>
      have hrm : r.val + m < 11 := by omega
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate m 1)
          (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
            (zf393SelRight pre m regs)))
      have hones := stage3_walk_ones_decnz r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf393SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf367Trans (regDecnzStage3_367 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf367
          ⟨regDecnzStage3_367 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right367 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf393SelRight pre m regs))
        have hL_eq : ((ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01)).cons 0) =
            ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
              LB01 := by
          simp [List.reverse_append, ListBlank.append_assoc]
        rwa [hL_eq] at h
      obtain ⟨ssel, _, hsel⟩ := @sel_step_reaches_main0 pre hpre m (by omega) slot walked
        (by omega) hok regs hregs
      obtain ⟨srest, _, hrest⟩ := ih (m + 1) (by omega)
      rw [ListBlank.append_assoc, ListBlank.append_assoc] at hsel
      have hadd_assoc : walked.length + (m + 1) = walked.length + m + 1 := by omega
      rw [hadd_assoc] at hrest
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones
        (step_nSteps hs0 (nSteps_bind_eq hsel hrest)))⟩
  obtain ⟨s, hs1, hs⟩ := loop 0 (11 - r.val) (Nat.zero_add _)
  simp only [List.replicate_zero, Nat.add_zero, zf393SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩



/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 49`), `zf367RegStep`, and `slot 20 -> 49` -/

def staysInDag367 : Fin 367 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf367Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState367 q') && staysInDag367 q' xs
    | _ => false

theorem staysInDag367_prefix (q : Fin 367) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag367 q w = true) :
    staysInDag367 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag367] at hw ⊢
      rcases htr : zf367Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape367_staysInDag (q : Fin 367) (walked p rest : List (Fin 2))
    (hp : staysInDag367 q p = true) :
    ∃ q', walkTape367 q walked (p ++ rest) = walkTape367 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag367] at hp
    rcases htr : zf367Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape367, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape367_zeros_tail (q : Fin 367) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape367 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape367]
    rcases zf367Trans q 0 with _ | ⟨w, d, q'⟩
    · trivial
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hsub : walked.length + (n + 1) - (walked.length + 1) = n := by omega
          rw [hsub]
        · simp [hw]
      | right =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          by_cases hleaf : isLeafState367 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape367_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag367 366 ip.dropLast = true) :
    match walkTape367 366 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape367_zeros_tail 366 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape367 366 [] (ip ++ List.replicate n 0) =
        walkTape367 366 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape367_staysInDag 366 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape367]
    rcases zf367Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
    · trivial
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hsub : ip.length + n - (ip.dropLast.length + 1) = n := by omega
          rw [hsub]
        · simp [hw]
      | right =>
        by_cases hw : (w == ip.getLast hnil) = true
        · simp only [hw, ↓reduceIte]
          by_cases hleaf : isLeafState367 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape367_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed367 : WalkRes367 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (11 - (leafReg367 q).val) + 3
  | .outOfFuel => 1000

def trailZeros367 : List (Fin 2) → ℕ
  | [] => 0
  | b :: xs => if b == 0 then trailZeros367 xs + 1 else 0

theorem scanZerosOk8_cons_rev (z : ℕ) (xs : List (Fin 2))
    (hok : scanZerosOk8 0 (xs ++ [1]) = true)
    (hz : ∀ k, k ≤ trailZeros367 xs → k + z ≤ 8) :
    scanZerosOk8 z (xs ++ [1]) = true := by
  induction xs generalizing z with
  | nil => simp [scanZerosOk8]
  | cons a rest ih =>
    rcases fin2_cases a with rfl | rfl
    · have htz : trailZeros367 (0 :: rest) = trailZeros367 rest + 1 := rfl
      have hz8 : ¬ (8 ≤ z) := by have := hz 1 (by rw [htz]; omega); omega
      simp only [List.cons_append, scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte, hz8]
      exact ih (z + 1) (scanZerosOk8_tail hok) (fun k hk => by
        have := hz (k + 1) (by rw [htz]; omega); omega)
    · exact hok

theorem scanZerosOk8_snoc_bit (walked : List (Fin 2)) (w : Fin 2)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (htz : (if w = 0 then trailZeros367 walked.reverse + 1 else 0) ≤ 8) :
    scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
  rcases fin2_cases w with rfl | rfl
  · simp only [scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte]
    have h1 : ¬ (8 ≤ 0) := by omega
    simp only [h1, ↓reduceIte]
    exact scanZerosOk8_cons_rev 1 walked.reverse hok (fun k hk => by
      simp only [Fin.isValue, ↓reduceIte] at htz; omega)
  · simp only [scanZerosOk8, Fin.isValue, beq_iff_eq, Fin.one_eq_zero_iff]
    exact hok

def dagSafe367 : ℕ → Fin 367 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf367Trans q b with
      | none => depth + 1 ≤ 49
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 49 &&
        ((60 ≤ q'.val && q'.val ≤ 61) || (62 ≤ q'.val && q'.val ≤ 64 && q'.val - 62 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState367 q' then
          depth + 1 + (11 - (leafReg367 q').val) + 3 ≤ 49
        else
          dagSafe367 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

set_option maxHeartbeats 0 in
-- Exhaustive static DAG safety check across all paths from main().0.
theorem dagSafe367_root : dagSafe367 60 366 0 0 0 = true := by
  decide

theorem dagSafe367_sound (fuel : ℕ) (q : Fin 367) (walked rest : List (Fin 2))
    (hsafe : dagSafe367 fuel q walked.length (trailZeros367 walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape367 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 49 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape367 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape367 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 49 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag367 q suf = true) ∧
      ((60 ≤ q'.val ∧ q'.val ≤ 61) ∨ (62 ≤ q'.val ∧ q'.val ≤ 64 ∧ q'.val - 62 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape367 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape367 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState367 q' = true ∧
      w_l.length + (11 - (leafReg367 q').val) + 3 ≤ 49 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag367 q suf.dropLast = true ∧
        walkTape367 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape367 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape367 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe367] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe367, Bool.and_eq_true] at hsafe
      have hb : (match zf367Trans q b with
        | none => walked.length + 1 ≤ 49
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 49 &&
          ((60 ≤ q'.val && q'.val ≤ 61) || (62 ≤ q'.val && q'.val ≤ 64 && q'.val - 62 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros367 walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState367 q' then
            walked.length + 1 + (11 - (leafReg367 q').val) + 3 ≤ 49
          else
            dagSafe367 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape367]
      rcases htr : zf367Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape367, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape367, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape367, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape367, htr]⟩
        | right =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨hwb, hnz, hrest⟩ := hb
          subst hwb
          simp only [BEq.rfl, ↓reduceIte]
          have hok' : scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true :=
            scanZerosOk8_snoc_bit walked w hok hnz
          have hlen' : (walked ++ [w]).length = walked.length + 1 := by simp
          have htz' : trailZeros367 (walked ++ [w]).reverse =
              if w = 0 then trailZeros367 walked.reverse + 1 else 0 := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            rcases fin2_cases w with rfl | rfl <;> rfl
          have hcnt' : (walked ++ [w]).count 1 =
              if w = 1 then walked.count 1 + 1 else walked.count 1 := by
            rw [List.count_append]
            rcases fin2_cases w with rfl | rfl
            · exact Nat.add_zero _
            · rfl
          by_cases hleaf : isLeafState367 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape367, htr, hleaf]⟩,
              fun ext => by simp [walkTape367, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape367, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape367 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape367, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape367_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape367, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag367, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape367, htr, BEq.rfl, ↓reduceIte, hleaf,
                    Bool.false_eq_true]
                  exact hext ext, ?_⟩
              intro pfx suf' hcat hle_p
              cases pfx with
              | nil =>
                have hl_le : walked.length + 1 ≤ w_j.length := by rw [hsuf_eq]; simp
                exfalso; simp at hle_p; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hpfx pfx' suf' hrem (by rw [hlen']; simp at hle_p; omega)
                exact ⟨r', by simp [walkTape367, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape367] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag367, htr, hleaf, hsuf_st], by
                  simp [walkTape367, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape367, htr, BEq.rfl, ↓reduceIte, hleaf,
                    Bool.false_eq_true]
                  exact hext ext, ?_⟩
              intro pfx suf' hcat hle_p
              cases pfx with
              | nil =>
                have hl_le : walked.length + 1 ≤ w_l.length := by rw [hsuf_eq]; simp
                exfalso; simp at hle_p; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hpfx pfx' suf' hrem (by rw [hlen']; simp at hle_p; omega)
                exact ⟨r', by simp [walkTape367, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf367RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape367 366 [] (c.ip ++ List.replicate 60 0) with
  | .halt _ _ _ => none
  | .outOfFuel => none
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => some ⟨(popBreakRev 0 w.reverse).reverse, c.regs⟩
    | 61 => some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    | 62 => some ⟨(popContinueRev 0 w.reverse).reverse, c.regs⟩
    | 63 => some ⟨(popContinueRev 1 w.reverse).reverse, c.regs⟩
    | 64 => some ⟨(popContinueRev 2 w.reverse).reverse, c.regs⟩
    | _ => none
  | .regLeaf q' w _ =>
    let r := (leafReg367 q').val
    let v := c.regs.getD r 0
    if isLeafInc367 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf367RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf367RegStep c).bind (zf367RegNSteps n)

def Zf367RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf367RegNSteps n c₀ = some c ∧ zf367RegStep c = none

def Zf367RegHalts : Prop :=
  Zf367RegHaltsFrom zf393RegInit

theorem zf367RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf367RegNSteps n c₀ = some c) (h2 : zf367RegStep c = some c') :
    zf367RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf367RegNSteps, h2]
  | succ m ih =>
    simp only [zf367RegNSteps] at h1 ⊢
    rcases hst : zf367RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf367RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf367RegNSteps (m + n) c₀ = (zf367RegNSteps m c₀).bind (zf367RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf367RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf367RegNSteps]
    rcases zf367RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot367 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape367 366 [] (c.ip ++ List.replicate 60 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => breakSlot 0 slot w
    | 61 => breakSlot 1 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg367 q').val
    let v := c.regs.getD r 0
    if isLeafInc367 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk367 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed367 (walkTape367 366 [] (ip ++ List.replicate 60 0)) ≤ slot

theorem stepSlotOk367_of_ge_49 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 49) (hsl : 49 ≤ slot) :
    stepSlotOk367 ip slot = true := by
  have hs := dagSafe367_sound 60 366 [] (ip ++ List.replicate 60 0) dagSafe367_root rfl (by simp)
  unfold stepSlotOk367
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape367 366 [] (ip ++ List.replicate 60 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed367]; omega
  · rw [hwalk] at hs; simp only [walkNeed367]; omega
  · rw [hwalk] at hs; simp only [walkNeed367]; omega
  · rw [hwalk] at hs; exact False.elim hs

theorem tm_simulates_zf367RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 11) (hdag_in : staysInDag367 366 c.ip.dropLast = true)
    (hok_sl : stepSlotOk367 c.ip slot = true) :
    match zf367RegStep c with
    | none =>
      ∃ s ch, nSteps zf367 s (@rootCfg367 pre slot c.ip c.regs) = some ch ∧ step zf367 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 11 ∧ c'.ip.length ≤ 49 ∧
        staysInDag367 366 c'.ip.dropLast = true ∧ slot ≤ nextSlot367 c slot ∧
        nSteps zf367 s (@rootCfg367 pre slot c.ip c.regs) =
          some (@rootCfg367 pre (nextSlot367 c slot) c'.ip c'.regs) := by
  have hs := dagSafe367_sound 60 366 [] (c.ip ++ List.replicate 60 0) dagSafe367_root rfl (by simp)
  unfold stepSlotOk367 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf367RegStep nextSlot367
  rcases hwalk : walkTape367 366 [] (c.ip ++ List.replicate 60 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed367] at hneed_sl
    have hmatch : ∃ r_s, walkTape367 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .halt q_h w_h r_s := by
      by_cases hpad : slot - c.ip.length ≤ 60
      · have hsplit : c.ip ++ List.replicate 60 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (60 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 60 0) ++ List.replicate (slot - c.ip.length - 60) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hws := walkTape367_sound 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg367 pre slot c.ip c.regs =
        treeWalkCfg 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg367, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_lepad, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed367] at hneed_sl
    have hmatch : ∃ r_s, walkTape367 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .jumpLeft q' w_j r_s := by
      by_cases hpad : slot - c.ip.length ≤ 60
      · have hsplit : c.ip ++ List.replicate 60 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (60 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 60 0) ++ List.replicate (slot - c.ip.length - 60) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape367_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape367_sound 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg367 pre slot c.ip c.regs =
        treeWalkCfg 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg367, treeWalkCfg, ListBlank.append_assoc]
    have hR0 : ListBlank.append (0 :: r_s) (ListBlank.append (encodeRegs pre) (regsTape c.regs)) =
        ListBlank.append (List.replicate (slot - w_j.length) 0 ++ encodeRegs pre)
          (regsTape c.regs) := by
      rw [hzt, ListBlank.append_assoc]
      have hrep : 0 :: List.replicate (slot - (w_j.length + 1)) (0 : Fin 2) =
          List.replicate (slot - w_j.length) 0 := by
        have h1 : slot - w_j.length = (slot - (w_j.length + 1)) + 1 := by omega
        rw [h1, List.replicate_succ]
      rw [← hrep]
    rw [hR0, ← hroot] at hs₁
    rcases hq_cases with ⟨h60, h61⟩ | ⟨h62, h64, hcnt1⟩
    · have hmatch_q : q'.val = 60 ∨ q'.val = 61 :=
        if h0 : q'.val = 60 then Or.inl h0
        else if h1 : q'.val = 61 then Or.inr h1
        else False.elim (by omega)
      rcases hmatch_q with hq | hq
      · simp only [hq]
        have hq_eq : q' = breakState367 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag367_prefix 366 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag367_prefix 366 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState367 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag367_prefix 366 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag367_prefix 366 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · have hmatch_q : q'.val = 62 ∨ q'.val = 63 ∨ q'.val = 64 :=
        if h0 : q'.val = 62 then Or.inl h0
        else if h1 : q'.val = 63 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 64 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState367 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag367_prefix 366 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState367 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag367_prefix 366 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState367 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag367_prefix 366 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, hw_need, hw_lepad, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed367] at hneed_sl
    have hmatch : ∃ r_s, walkTape367 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .regLeaf q' w_l r_s := by
      by_cases hpad : slot - c.ip.length ≤ 60
      · have hsplit : c.ip ++ List.replicate 60 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (60 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 60 0) ++ List.replicate (slot - c.ip.length - 60) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape367_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape367_sound 366 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg367 pre slot c.ip c.regs =
        ⟨366, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg367; rw [hcat]
    have hlt_r : (leafReg367 q').val < c.regs.length := hregs.symm ▸ (leafReg367 q').isLt
    have hgetD : c.regs.getD (leafReg367 q').val 0 = c.regs[(leafReg367 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg367 q').val hlt_r]
    have hw_l_le : w_l.length ≤ 49 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hw_need)
    have hip0_len : (retStack w_l).length ≤ 49 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
    have hdag0 : staysInDag367 366 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag367_prefix 366 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc367 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg367_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg367 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg367_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg367 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg367 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 49 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
        have hdag1 : staysInDag367 366 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag367_prefix 366 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

def simStepWithSlot367 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk367 st.1.ip st.2 then
    match zf367RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot367 st.1 st.2)
  else none

def simNWithSlot367 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot367 st).bind (simNWithSlot367 n)

def ip42 : List (Fin 2) := [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1]
def regs42 : List ℕ := [0, 0, 3, 0, 0, 0, 0, 3, 0, 1, 0]
def cfg42 : Zf393RegCfg := ⟨ip42, regs42⟩

set_option maxHeartbeats 0 in
-- Concrete 42-step register simulation verifying slot growth from 20 to 49.
theorem sim42_reaches_49 :
    simNWithSlot367 42 (zf393RegInit, 20) = some (cfg42, 49) := by
  decide

theorem simNWithSlot367_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 49)
    (hdag : staysInDag367 366 c₀.ip.dropLast = true)
    (hsim : simNWithSlot367 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf367RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 11 ∧ c₁.ip.length ≤ 49 ∧
    staysInDag367 366 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf367 s (@rootCfg367 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg367 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot367, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot367, simStepWithSlot367] at hsim
    by_cases hok : stepSlotOk367 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf367RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf367RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot367 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf367RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot49_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 49)
    (hdag0 : staysInDag367 366 c₀.ip.dropLast = true) (hsl0 : 49 ≤ sl₀) :
    (eval (step zf367) (@rootCfg367 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf367RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf367RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 49 ≤ sl ∧
        c.regs.length = 11 ∧ c.ip.length ≤ 49 ∧ staysInDag367 366 c.ip.dropLast = true ∧
        zf367RegNSteps n c₀ = some c ∧
        nSteps zf367 s (@rootCfg367 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg367 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ m ih =>
        rcases ih with h | ⟨sl, s, c, hms, hsl, hregs, hip, hdag, hnm, htm⟩
        · exact Or.inl h
        · have hok := stepSlotOk367_of_ge_49 c.ip sl hip hsl
          have hstep := tm_simulates_zf367RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf367RegStep c with _ | c'
          · exact Or.inl ⟨m, c, hnm, hst⟩
          · rw [hst] at hstep
            obtain ⟨ds, hds, hregs', hip', hdag', hsl', hds_tm⟩ := hstep
            exact Or.inr ⟨nextSlot367 c sl, s + ds, c', by omega, le_trans hsl hsl',
              hregs', hip', hdag', zf367RegNSteps_snoc m c₀ c c' hnm hst,
              nSteps_bind_eq htm hds_tm⟩
    rcases hinf (T + 1) with h | ⟨sl, s, c, hs_gt, _, _, _, _, _, htm⟩
    · exact h
    · exfalso
      have hs_eq : s = T + (s - T) := by omega
      rw [hs_eq, nSteps_add, hT, Option.bind_some] at htm
      obtain ⟨k, hk⟩ : ∃ k, s - T = k + 1 := ⟨s - T - 1, by omega⟩
      rw [hk, nSteps_succ, hhalt, Option.bind_none] at htm
      cases htm
  · rintro ⟨n, cf, hnf, hnone⟩
    have hreach : ∀ k : ℕ, ∀ ck, zf367RegNSteps k c₀ = some ck →
        ∃ sl s, 49 ≤ sl ∧ ck.regs.length = 11 ∧ ck.ip.length ≤ 49 ∧
          staysInDag367 366 ck.ip.dropLast = true ∧
          nSteps zf367 s (@rootCfg367 pre sl₀ c₀.ip c₀.regs) =
            some (@rootCfg367 pre sl ck.ip ck.regs) := by
      intro k
      induction k with
      | zero =>
        intro ck h0; obtain rfl := Option.some.inj h0
        exact ⟨sl₀, 0, hsl0, hregs0, hip0, hdag0, rfl⟩
      | succ m ih =>
        intro ck hmk
        have hstep_dec : ∃ cm, zf367RegNSteps m c₀ = some cm ∧ zf367RegStep cm = some ck := by
          rw [show m + 1 = m + 1 from rfl, zf367RegNSteps_add] at hmk
          rcases hm : zf367RegNSteps m c₀ with _ | cm
          · rw [hm] at hmk; cases hmk
          · rw [hm, Option.bind_some] at hmk
            simp only [zf367RegNSteps] at hmk
            rcases hst : zf367RegStep cm with _ | c'
            · rw [hst] at hmk; cases hmk
            · rw [hst, Option.bind_some] at hmk
              exact ⟨cm, rfl, by rw [hst, Option.some.inj hmk]⟩
        obtain ⟨cm, hm, hst⟩ := hstep_dec
        obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := ih cm hm
        have hok := stepSlotOk367_of_ge_49 cm.ip sl hip hsl
        have hsim := tm_simulates_zf367RegStep_of_slot (pre := pre) hregs hdag hok
        rw [hst] at hsim
        obtain ⟨ds, _, hregs', hip', hdag', hsl', hds_tm⟩ := hsim
        exact ⟨nextSlot367 cm sl, s + ds, le_trans hsl hsl', hregs', hip', hdag',
          nSteps_bind_eq htm hds_tm⟩
    obtain ⟨sl, s₁, hsl, hregs, hip, hdag, htm₁⟩ := hreach n cf hnf
    have hok := stepSlotOk367_of_ge_49 cf.ip sl hip hsl
    have hsim := tm_simulates_zf367RegStep_of_slot (pre := pre) hregs hdag hok
    rw [hnone] at hsim
    obtain ⟨s₂, ch, hs₂, hhalt⟩ := hsim
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq htm₁ hs₂, hhalt⟩

theorem zf367RegHaltsFrom_shift {n : ℕ} {c₀ c₁ : Zf393RegCfg}
    (hn : zf367RegNSteps n c₀ = some c₁) :
    Zf367RegHaltsFrom c₀ ↔ Zf367RegHaltsFrom c₁ := by
  constructor
  · rintro ⟨m, cf, hm, hnone⟩
    by_cases hle : n ≤ m
    · have hsplit : m = n + (m - n) := by omega
      rw [hsplit, zf367RegNSteps_add, hn, Option.bind_some] at hm
      exact ⟨m - n, cf, hm, hnone⟩
    · exfalso
      have hsplit : n = m + (n - m) := by omega
      rw [hsplit, zf367RegNSteps_add, hm, Option.bind_some] at hn
      obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
      rw [hk, zf367RegNSteps, hnone, Option.bind_none] at hn
      cases hn
  · rintro ⟨m, cf, hm, hnone⟩
    exact ⟨n + m, cf, by rw [zf367RegNSteps_add, hn, Option.bind_some, hm], hnone⟩

theorem zf367_halts_from_root20_iff_zf367RegHalts :
    (eval (step zf367) ⟨366, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf367RegHalts := by
  have hroot0 : ⟨366, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩ =
      @rootCfg367 pre 20 zf393RegInit.ip zf393RegInit.regs := by
    simp [ConjectureMachines.ZfRootEntry.rootTape, Zf393.Layer1.rootCfg, rootCfg367,
      zf393RegInit, regsTape]
  rw [hroot0]
  obtain ⟨hreg42, hregs42, hip42, hdag42, s42, htm42⟩ :=
    simNWithSlot367_sound (pre := pre) 42 zf393RegInit cfg42 20 49
      rfl (by decide) rfl sim42_reaches_49
  rw [nSteps_eval_dom htm42, halts_from_slot49_iff hregs42 hip42 hdag42 (le_refl 49),
    ← zf367RegHaltsFrom_shift hreg42]
  rfl

end GenericPrefix367

/-! ## 5. Logical 11-Register Machine & Equivalence with `Zf393MainHalts` (`Zf393RegHalts`) -/

def logLeafReg367 (q : Fin 367) : ℕ :=
  match q.val with
  | 46 | 45 => 10
  | 44 | 43 => 9
  | 42 | 41 => 8
  | 38 | 37 => 7
  | 36 | 35 => 6
  | 34 | 33 => 5
  | 30 | 29 => 4
  | 50 | 49 => 3
  | 48 | 47 => 2
  | 32 | 31 => 1
  | _ => 0

theorem ten_sub_leafReg367_eq_logLeafReg367 (q : Fin 367) :
    10 - (leafReg367 q).val = logLeafReg367 q := by
  revert q; decide

def evalStack367 (ip : List (Fin 2)) : StackInstr :=
  match walkTape367 366 [] (ip ++ List.replicate 60 0) with
  | .halt _ _ _ => .halt
  | .outOfFuel => .halt
  | .jumpLeft q' walked _ =>
    match q'.val with
    | 60 => .jump (popBreakRev 0 walked.reverse).reverse
    | 61 => .jump (popBreakRev 1 walked.reverse).reverse
    | 62 => .jump (popContinueRev 0 walked.reverse).reverse
    | 63 => .jump (popContinueRev 1 walked.reverse).reverse
    | 64 => .jump (popContinueRev 2 walked.reverse).reverse
    | _ => .halt
  | .regLeaf q' walked _ =>
    if isLeafInc367 q' then
      .inc (logLeafReg367 q') (retStack walked)
    else
      .decnz (logLeafReg367 q') (retStack walked) (popBreakRev 1 walked.reverse).reverse

def zf367LogStep (c : ZfLogCfg) : Option ZfLogCfg :=
  match evalStack367 c.stack with
  | .halt => none
  | .jump s' => some ⟨s', c.regs⟩
  | .inc r s_succ => some ⟨s_succ, c.regs.set r (c.regs.getD r 0 + 1)⟩
  | .decnz r s_succ s_fail =>
    let v := c.regs.getD r 0
    if v == 0 then some ⟨s_fail, c.regs⟩
    else some ⟨s_succ, c.regs.set r (v - 1)⟩

def zf367LogNSteps : ℕ → ZfLogCfg → Option ZfLogCfg
  | 0, c => some c
  | n + 1, c => (zf367LogStep c).bind (zf367LogNSteps n)

def Zf367LogHalts : Prop :=
  ∃ n c, zf367LogNSteps n zfLogInit = some c ∧ zf367LogStep c = none

theorem zf367LogNSteps_zero (c : ZfLogCfg) : zf367LogNSteps 0 c = some c := rfl
theorem zf367LogNSteps_succ (n : ℕ) (c : ZfLogCfg) :
    zf367LogNSteps (n + 1) c = (zf367LogStep c).bind (zf367LogNSteps n) := rfl
theorem zf367LogStep_one {c c' : ZfLogCfg} (h : zf367LogStep c = some c') :
    zf367LogNSteps 1 c = some c' := by simp [zf367LogNSteps, h]
theorem step_zf367LogNSteps {n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf367LogStep c₁ = some c₂) (h2 : zf367LogNSteps n c₂ = some c₃) :
    zf367LogNSteps (n + 1) c₁ = some c₃ := by simp [zf367LogNSteps, h1, h2]
theorem zf367LogNSteps_add (m n : ℕ) (c : ZfLogCfg) :
    zf367LogNSteps (m + n) c = (zf367LogNSteps m c).bind (zf367LogNSteps n) := by
  induction m generalizing c with
  | zero => simp [zf367LogNSteps]
  | succ m ih =>
    rw [Nat.succ_add, zf367LogNSteps_succ, zf367LogNSteps_succ]
    cases zf367LogStep c with
    | none => rfl
    | some c' => exact ih c'
theorem zf367LogNSteps_bind_eq {m n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf367LogNSteps m c₁ = some c₂) (h2 : zf367LogNSteps n c₂ = some c₃) :
    zf367LogNSteps (m + n) c₁ = some c₃ := by rw [zf367LogNSteps_add, h1, Option.bind_some, h2]
theorem zf367LogNSteps_of_halt {c : ZfLogCfg} (h : zf367LogStep c = none) {k : ℕ} (hk : 1 ≤ k) :
    zf367LogNSteps k c = none := by
  cases k with
  | zero => omega
  | succ k => simp [zf367LogNSteps_succ, h]

theorem zf367RegStep_eq_zf367LogStep (ip : List (Fin 2)) {regs : List ℕ}
    (hlen : regs.length = 11) :
    zf367RegStep ⟨ip, regs.reverse⟩ =
      (zf367LogStep ⟨ip, regs⟩).map (fun c' => ⟨c'.stack, c'.regs.reverse⟩) := by
  unfold zf367RegStep zf367LogStep evalStack367
  generalize walkTape367 366 [] (ip ++ List.replicate 60 0) = out
  cases out with
  | halt _ _ _ => rfl
  | outOfFuel => rfl
  | jumpLeft q' walked _ =>
    dsimp only
    split <;> simp [Option.map]
  | regLeaf q' walked _ =>
    dsimp only
    obtain ⟨hget, hset⟩ := rev11_getD_set hlen (leafReg367 q')
    rw [ten_sub_leafReg367_eq_logLeafReg367 q'] at hget hset
    rcases isLeafInc367 q' with _ | _
    · rw [hget]
      by_cases hz : regs.getD (logLeafReg367 q') 0 = 0
      · simp only [Bool.false_eq_true, ↓reduceIte, hz, BEq.rfl, Option.map]
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, Option.map, hset]
    · simp only [↓reduceIte, Option.map, hget, hset]

theorem zf367LogStep_length {c c' : ZfLogCfg} (hlen : c.regs.length = 11)
    (hs : zf367LogStep c = some c') : c'.regs.length = 11 := by
  unfold zf367LogStep at hs
  rcases h : evalStack367 c.stack with _ | s' | ⟨r, s_succ⟩ | ⟨r, s_succ, s_fail⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; injection hs with h'; rw [← h']; exact hlen
  · rw [h] at hs; injection hs with h'; rw [← h']; simp [hlen]
  · rw [h] at hs
    dsimp only at hs
    rcases hz : (c.regs.getD r 0 == 0) with _ | _
    · rw [hz] at hs; injection hs with h'; rw [← h']; simp [hlen]
    · rw [hz] at hs; injection hs with h'; rw [← h']; exact hlen

theorem zf367RegHalts_iff_zf367LogHalts :
    Zf367RegHalts ↔ Zf367LogHalts := by
  have hinit : zf393RegInit = ⟨zfLogInit.stack, zfLogInit.regs.reverse⟩ := rfl
  constructor
  · rintro ⟨n, ch, hn, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 11 →
        zf367RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ch →
        ∃ chL, zf367LogNSteps m cL = some chL ∧ chL.regs.length = 11 ∧
          ch = ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; exact ⟨cL, rfl, hlen, hm'.symm⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf367RegNSteps, zf367RegStep_eq_zf367LogStep cL.stack hlen] at hm
        rcases hs : zf367LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs] at hm
          rw [zf367LogNSteps_succ, hs, Option.bind_some]
          exact ih cL' (zf367LogStep_length hlen hs) hm
    obtain ⟨chL, hnL, hlenL, rfl⟩ := aux n zfLogInit rfl (by rwa [← hinit])
    rw [zf367RegStep_eq_zf367LogStep chL.stack hlenL] at hnone
    rcases hs : zf367LogStep chL with _ | _
    · exact ⟨n, chL, hnL, hs⟩
    · rw [hs] at hnone; cases hnone
  · rintro ⟨n, chL, hnL, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 11 →
        zf367LogNSteps m cL = some chL →
        chL.regs.length = 11 ∧
          zf367RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; subst hm'; exact ⟨hlen, rfl⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf367LogNSteps] at hm
        rcases hs : zf367LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs, Option.bind_some] at hm
          simp only [zf367RegNSteps, zf367RegStep_eq_zf367LogStep cL.stack hlen, hs]
          exact ih cL' (zf367LogStep_length hlen hs) hm
    obtain ⟨hlenL, hn⟩ := aux n zfLogInit rfl hnL
    refine ⟨n, ⟨chL.stack, chL.regs.reverse⟩, by rwa [hinit], ?_⟩
    rw [zf367RegStep_eq_zf367LogStep chL.stack hlenL, hnone]
    rfl

/-! ### 5.1 Call-Tree Walking (`walkReach367`) & `SubEval367` Combinators -/

def walkReach367 (q : Fin 367) : List (Fin 2) → Option (Fin 367)
  | [] => some q
  | b :: bs =>
    if 65 ≤ q.val then
      match zf367Trans q b with
      | some (w, .right, q') =>
        if w == b then walkReach367 q' bs else none
      | _ => none
    else none

theorem walkReach367_append (q : Fin 367) (P Q : List (Fin 2)) :
    walkReach367 q (P ++ Q) = (walkReach367 q P).bind (fun q' => walkReach367 q' Q) := by
  induction P generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, walkReach367]
    split
    · rcases htr : zf367Trans q b with _ | ⟨w, d, q1⟩
      · rfl
      · cases d with
        | left => rfl
        | right =>
          dsimp only
          split
          · exact ih q1
          · rfl
    · rfl

theorem walkReach367_snoc {q q_mid q_end : Fin 367} {P : List (Fin 2)} {b : Fin 2}
    (hP : walkReach367 q P = some q_mid) (hmid : 65 ≤ q_mid.val)
    (htr : zf367Trans q_mid b = some (b, .right, q_end)) :
    walkReach367 q (P ++ [b]) = some q_end := by
  rw [walkReach367_append, hP, Option.bind_some]
  simp [walkReach367, hmid, htr]

theorem walkTape367_of_walkReach367 {q q' : Fin 367} {P : List (Fin 2)}
    (h : walkReach367 q P = some q') (hq : 65 ≤ q.val) (walked rest : List (Fin 2)) :
    if isLeafState367 q' then
      walkTape367 q walked (P ++ rest) = .regLeaf q' (walked ++ P) rest
    else
      walkTape367 q walked (P ++ rest) = walkTape367 q' (walked ++ P) rest := by
  induction P generalizing q walked with
  | nil =>
    simp only [walkReach367, Option.some.injEq] at h; subst h
    have hnot : isLeafState367 q = false := by
      unfold isLeafState367; simp; omega
    simp [hnot]
  | cons b bs ih =>
    simp only [walkReach367, hq, ↓reduceIte] at h
    rcases htr : zf367Trans q b with _ | ⟨w, d, q1⟩
    · rw [htr] at h; cases h
    · rw [htr] at h
      cases d with
      | left => cases h
      | right =>
        dsimp only at h
        split at h
        · rename_i hwb
          have hwb' : w = b := beq_iff_eq.mp hwb; subst hwb'
          by_cases hleaf1 : isLeafState367 q1 = true
          · have hlt65 : ¬ (65 ≤ q1.val) := by
              unfold isLeafState367 at hleaf1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf1; omega
            cases bs with
            | nil =>
              simp only [walkReach367, Option.some.injEq] at h; subst h
              simp [walkTape367, htr, hleaf1]
            | cons _ _ => simp [walkReach367, hlt65] at h
          · simp only [Bool.not_eq_true] at hleaf1
            by_cases h65_1 : 65 ≤ q1.val
            · have hih := ih h h65_1 (walked ++ [w])
              have hstep : walkTape367 q walked (w :: bs ++ rest) =
                  walkTape367 q1 (walked ++ [w]) (bs ++ rest) := by
                simp [walkTape367, htr, hleaf1]
              rw [hstep]
              simpa [List.append_assoc] using hih
            · cases bs with
              | nil =>
                simp only [walkReach367, Option.some.injEq] at h; subst h
                simp [walkTape367, htr, hleaf1]
              | cons _ _ => simp [walkReach367, h65_1] at h
        · cases h

theorem evalStack367_trimZeros (P : List (Fin 2)) :
    evalStack367 (trimZeros P) = evalStack367 P := by
  have hk := eq_trimZeros_append_replicate P
  set k := P.length - (trimZeros P).length
  have hs := dagSafe367_sound 60 366 [] (trimZeros P ++ List.replicate 60 0)
    dagSafe367_root rfl (by simp)
  have hcat : P ++ List.replicate 60 0 =
      (trimZeros P ++ List.replicate 60 0) ++ List.replicate k 0 := by
    conv_lhs => rw [hk]
    rw [List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.replicate_add,
      Nat.add_comm]
  unfold evalStack367
  rw [hcat]
  rcases hout : walkTape367 366 [] (trimZeros P ++ List.replicate 60 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hout] at hs; rw [hs.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; exact False.elim hs

theorem evalStack367_leaf_inc {P : List (Fin 2)} {q : Fin 367}
    (hP : walkReach367 366 P = some q)
    (hleaf : isLeafState367 q = true) (hinc : isLeafInc367 q = true) :
    evalStack367 P = .inc (logLeafReg367 q) (retStack P) := by
  have hw := walkTape367_of_walkReach367 hP (by decide) [] (List.replicate 60 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  unfold evalStack367
  rw [hw]
  simp [hinc]

theorem evalStack367_leaf0 {P : List (Fin 2)} {q q' : Fin 367}
    (hP : walkReach367 366 P = some q) (hq : 65 ≤ q.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q'))
    (hleaf : isLeafState367 q' = true) :
    evalStack367 P =
      if isLeafInc367 q' then .inc (logLeafReg367 q') (P ++ [1])
      else .decnz (logLeafReg367 q') (P ++ [1]) (retStack P) := by
  have hP0 : walkReach367 366 (P ++ [0]) = some q' := walkReach367_snoc hP hq htr0
  have hw := walkTape367_of_walkReach367 hP0 (by decide) [] (List.replicate (60 - 1) 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  have hcat : P ++ List.replicate 60 0 = (P ++ [0]) ++ List.replicate (60 - 1) 0 := by
    rw [List.append_assoc]; rfl
  unfold evalStack367
  rw [hcat, hw]
  dsimp only
  rw [retStack_append_zero]
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [hbrk]

theorem evalStack367_leaf1_inc {P : List (Fin 2)} {q q' : Fin 367}
    (hP : walkReach367 366 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf367Trans q 1 = some (1, .right, q'))
    (hleaf : isLeafState367 q' = true) (hinc : isLeafInc367 q' = true) :
    evalStack367 (P ++ [1]) = .inc (logLeafReg367 q') (retStack P) := by
  have hP1 : walkReach367 366 (P ++ [1]) = some q' := walkReach367_snoc hP hq htr1
  rw [evalStack367_leaf_inc hP1 hleaf hinc, retStack_append_one]

theorem evalStack367_break1 {P : List (Fin 2)} {q : Fin 367} {k : ℕ} (hk : k ≤ 1)
    (hP : walkReach367 366 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf367Trans q 1 = some (0, .left, breakState367 k)) :
    evalStack367 (P ++ [1]) = .jump (popBreakRev k P.reverse).reverse := by
  have hnot : isLeafState367 q = false := by unfold isLeafState367; simp; omega
  have hw := walkTape367_of_walkReach367 hP (by decide) [] (1 :: List.replicate 60 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack367
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape367, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem evalStack367_continue1 {P : List (Fin 2)} {q : Fin 367} {k : ℕ} (hk : k ≤ 2)
    (hP : walkReach367 366 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf367Trans q 1 = some (0, .left, continueState367 k)) :
    evalStack367 (P ++ [1]) = .jump (popContinueRev k P.reverse).reverse := by
  have hnot : isLeafState367 q = false := by unfold isLeafState367; simp; omega
  have hw := walkTape367_of_walkReach367 hP (by decide) [] (1 :: List.replicate 60 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack367
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape367, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem zf367LogStep_of_jump {s s' : List (Fin 2)} {regs : List ℕ}
    (h : evalStack367 s = .jump s') : zf367LogStep ⟨s, regs⟩ = some ⟨s', regs⟩ := by
  unfold zf367LogStep; dsimp only; rw [h]

theorem zf367LogStep_of_inc {s s' : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack367 s = .inc r s') :
    zf367LogStep ⟨s, regs⟩ = some ⟨s', regs.set r (regs.getD r 0 + 1)⟩ := by
  unfold zf367LogStep; dsimp only; rw [h]

theorem zf367LogStep_of_decnz_zero {s s_succ s_fail : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack367 s = .decnz r s_succ s_fail) (hz : regs.getD r 0 = 0) :
    zf367LogStep ⟨s, regs⟩ = some ⟨s_fail, regs⟩ := by
  unfold zf367LogStep; dsimp only; rw [h]; dsimp only; rw [hz]; rfl

theorem zf367LogStep_of_decnz_succ {s s_succ s_fail : List (Fin 2)} {r v : ℕ} {regs : List ℕ}
    (h : evalStack367 s = .decnz r s_succ s_fail) (hv : regs.getD r 0 = v + 1) :
    zf367LogStep ⟨s, regs⟩ = some ⟨s_succ, regs.set r v⟩ := by
  unfold zf367LogStep; dsimp only; rw [h]; dsimp only; rw [hv]; rfl

def SubEval367 (q : Fin 367) (f : List ℕ → List ℕ) : Prop :=
  ∀ (P : List (Fin 2)),
    walkReach367 366 P = some q →
    ∀ (regs : List ℕ), regs.length = 11 →
      ∃ steps ≥ 1, zf367LogNSteps steps ⟨trimZeros P, regs⟩ = some ⟨retStack P, f regs⟩ ∧
        (f regs).length = 11

theorem SubEval367.congr {q : Fin 367} {f g : List ℕ → List ℕ}
    (hf : SubEval367 q f) (heq : ∀ regs, regs.length = 11 → f regs = g regs) :
    SubEval367 q g := by
  intro P hP regs hlen
  obtain ⟨steps, hsteps, heval, hlen'⟩ := hf P hP regs hlen
  rw [heq regs hlen] at heval hlen'
  exact ⟨steps, hsteps, heval, hlen'⟩

theorem subEval367_leaf_inc {q : Fin 367}
    (hleaf : isLeafState367 q = true) (hinc : isLeafInc367 q = true) :
    SubEval367 q (fun regs => regs.set (logLeafReg367 q) (regs.getD (logLeafReg367 q) 0 + 1)) := by
  intro P hP regs hlen
  have hev : evalStack367 (trimZeros P) = .inc (logLeafReg367 q) (retStack P) := by
    rw [evalStack367_trimZeros, evalStack367_leaf_inc hP hleaf hinc]
  exact ⟨1, le_refl 1, zf367LogStep_one (zf367LogStep_of_inc hev), by simp [hlen]⟩

theorem subEval367_seq {q q₀ q₁ : Fin 367} {f₀ f₁ : List ℕ → List ℕ}
    (hq : 65 ≤ q.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q₀))
    (htr1 : zf367Trans q 1 = some (1, .right, q₁))
    (h₀ : SubEval367 q₀ f₀) (h₁ : SubEval367 q₁ f₁) :
    SubEval367 q (fun regs => f₁ (f₀ regs)) := by
  intro P hP regs hlen
  have hP0 := walkReach367_snoc hP hq htr0
  have hP1 := walkReach367_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h₀ (P ++ [0]) hP0 regs hlen
  rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
  obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h₁ (P ++ [1]) hP1 (f₀ regs) hlen₀
  rw [trimZeros_append_one, retStack_append_one] at hsteps₁
  exact ⟨s₀ + s₁, by omega, zf367LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩

theorem subEval367_cond {q q₀ q₁ : Fin 367} {cond : List ℕ → Prop} [DecidablePred cond]
    {f₀ f₁ : List ℕ → List ℕ}
    (hq : 65 ≤ q.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q₀))
    (htr1 : zf367Trans q 1 = some (1, .right, q₁))
    (h0 : ∀ (Q : List (Fin 2)), walkReach367 366 Q = some q₀ →
      ∀ (regs : List ℕ), regs.length = 11 →
        ∃ s ≥ 1,
          zf367LogNSteps s ⟨trimZeros Q, regs⟩ =
            some ⟨if cond regs then retStack Q else (popBreakRev 1 Q.reverse).reverse, f₀ regs⟩ ∧
          (f₀ regs).length = 11)
    (h1 : SubEval367 q₁ f₁) :
    SubEval367 q (fun regs => if cond regs then f₁ (f₀ regs) else f₀ regs) := by
  intro P hP regs hlen
  have hP0 := walkReach367_snoc hP hq htr0
  have hP1 := walkReach367_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h0 (P ++ [0]) hP0 regs hlen
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [trimZeros_append_zero, retStack_append_zero, hbrk] at hsteps₀
  by_cases hc : cond regs
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h1 (P ++ [1]) hP1 (f₀ regs) hlen₀
    rw [trimZeros_append_one, retStack_append_one] at hsteps₁
    exact ⟨s₀ + s₁, by omega, zf367LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    exact ⟨s₀, hs₀, hsteps₀, hlen₀⟩

theorem subEval367_while_clear {q q_dec : Fin 367} (r : ℕ) (hr : r < 11) (hq : 65 ≤ q.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState367 q_dec = true) (hdec : isLeafInc367 q_dec = false)
    (hlr : logLeafReg367 q_dec = r)
    (htr1 : zf367Trans q 1 = some (0, .left, 62)) :
    SubEval367 q (fun regs => regs.set r 0) := by
  intro P hP
  have hev0 : evalStack367 (trimZeros P) = .decnz r (P ++ [1]) (retStack P) := by
    rw [evalStack367_trimZeros, evalStack367_leaf0 hP hq htr0 hleaf]
    simp [hdec, hlr]
  have hev1 : evalStack367 (P ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P) (k := 0) (by decide) hP hq htr1
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r 0 = v →
      ∃ s ≥ 1, zf367LogNSteps s ⟨trimZeros P, regs⟩ = some ⟨retStack P, regs.set r 0⟩ ∧
        (regs.set r 0).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      rw [set_eq_self_of_getD_eq hv]
      exact ⟨1, le_refl 1, zf367LogStep_one (zf367LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf367LogStep_of_decnz_succ hev0 hv
      have h2 := zf367LogStep_of_jump (regs := regs.set r v) hev1
      obtain ⟨s, hs, hrest, _⟩ := ih (regs.set r v) (by simp [hlen]) (getD_set_self regs r v (by omega))
      rw [List.set_set] at hrest
      exact ⟨s + 2, by omega, step_zf367LogNSteps h1 (step_zf367LogNSteps h2 hrest), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r 0) regs hlen rfl

theorem subEval367_while_move1 {q q_dec q₁ q_inc : Fin 367} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 11) (hr₂ : r₂ < 11) (hne : r₁ ≠ r₂)
    (hq : 65 ≤ q.val) (hq₁ : 65 ≤ q₁.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState367 q_dec = true) (hdec : isLeafInc367 q_dec = false)
    (hlr1 : logLeafReg367 q_dec = r₁)
    (htr1 : zf367Trans q 1 = some (1, .right, q₁))
    (htr10 : zf367Trans q₁ 0 = some (0, .right, q_inc))
    (hleaf_i : isLeafState367 q_inc = true) (hinc : isLeafInc367 q_inc = true)
    (hlr2 : logLeafReg367 q_inc = r₂)
    (htr11 : zf367Trans q₁ 1 = some (0, .left, 63)) :
    SubEval367 q (fun regs => (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach367_snoc hP hq htr1
  have hev0 : evalStack367 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack367_trimZeros, evalStack367_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack367 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack367_leaf0 hP1 hq₁ htr10 hleaf_i]; simp [hinc, hlr2]
  have hev11 : evalStack367 (P ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P ++ [1]) (k := 1) (by decide) hP1 hq₁ htr11
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf367LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)⟩ ∧
        ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0) = regs := by
        rw [Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf367LogStep_one (zf367LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf367LogStep_of_decnz_succ hev0 hv
      have h2 := zf367LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne] at h2
      let regs₁ := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)
      have h3 := zf367LogStep_of_jump (regs := regs₁) hev11
      have hv₁ : regs₁.getD r₁ 0 = v := by
        dsimp [regs₁]; rw [getD_set_ne _ _ hne.symm, getD_set_self regs r₁ v (by omega)]
      obtain ⟨s, hs, hrest, _⟩ := ih regs₁ (by simp [regs₁, hlen]) hv₁
      have hregs_eq : (regs₁.set r₁ 0).set r₂ (regs₁.getD r₂ 0 + v) =
          (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + (v + 1)) := by
        have hr₂ : regs₁.getD r₂ 0 = regs.getD r₂ 0 + 1 :=
          getD_set_self (regs.set r₁ v) r₂ _ (by simp; omega)
        rw [hr₂]; dsimp only [regs₁]
        rw [set_comm_of_ne (regs.set r₁ v) _ 0 hne.symm, List.set_set, List.set_set, Nat.add_assoc,
          Nat.add_comm 1 v]
      rw [hregs_eq] at hrest
      exact ⟨s + 3, by omega,
        step_zf367LogNSteps h1 (step_zf367LogNSteps h2 (step_zf367LogNSteps h3 hrest)),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

theorem subEval367_while_move2_right {q q_dec q₁ q_inc1 : Fin 367} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 11) (hr₂ : r₂ < 11)
    (hne12 : r₁ ≠ r₂) (hne18 : r₁ ≠ 8) (hne28 : r₂ ≠ 8)
    (hq : 65 ≤ q.val) (hq₁ : 65 ≤ q₁.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState367 q_dec = true) (hdec : isLeafInc367 q_dec = false)
    (hlr1 : logLeafReg367 q_dec = r₁)
    (htr1 : zf367Trans q 1 = some (1, .right, q₁))
    (htr10 : zf367Trans q₁ 0 = some (0, .right, q_inc1))
    (hleaf_i1 : isLeafState367 q_inc1 = true) (hinc1 : isLeafInc367 q_inc1 = true)
    (hlr2 : logLeafReg367 q_inc1 = r₂)
    (htr11 : zf367Trans q₁ 1 = some (1, .right, 65)) :
    SubEval367 q (fun regs =>
      ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)).set
        8 (regs.getD 8 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach367_snoc hP hq htr1
  have hP11 := walkReach367_snoc hP1 hq₁ htr11
  have hev0 : evalStack367 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack367_trimZeros, evalStack367_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack367 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack367_leaf0 hP1 hq₁ htr10 hleaf_i1]; simp [hinc1, hlr2]
  have hev65_0 : evalStack367 (P ++ [1] ++ [1]) = .inc 8 (P ++ [1] ++ [1] ++ [1]) := by
    rw [evalStack367_leaf0 hP11 (by decide) rfl (by decide)]; rfl
  have hev65_1 : evalStack367 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf367LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)⟩ ∧
        (((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0)).set 8 (regs.getD 8 0 + 0) = regs := by
        rw [Nat.add_zero, Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf367LogStep_one (zf367LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf367LogStep_of_decnz_succ hev0 hv
      have h2 := zf367LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne12] at h2
      have h3 := zf367LogStep_of_inc (regs := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)) hev65_0
      rw [getD_set_ne _ _ hne28, getD_set_ne _ _ hne18] at h3
      let regs₁ := ((regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)).set 8 (regs.getD 8 0 + 1)
      have h4 := zf367LogStep_of_jump (regs := regs₁) hev65_1
      have hv₁ : regs₁.getD r₁ 0 = v := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ hne18.symm, getD_set_ne _ _ hne12.symm, getD_set_self regs r₁ v (by omega)]
      obtain ⟨s, hs, hrest, _⟩ := ih regs₁ (by simp [regs₁, hlen]) hv₁
      have hregs_eq :
          ((regs₁.set r₁ 0).set r₂ (regs₁.getD r₂ 0 + v)).set 8 (regs₁.getD 8 0 + v) =
          ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + (v + 1))).set 8 (regs.getD 8 0 + (v + 1)) := by
        have hr₂ : regs₁.getD r₂ 0 = regs.getD r₂ 0 + 1 := by
          dsimp [regs₁]
          rw [getD_set_ne _ _ hne28.symm, getD_set_self (regs.set r₁ v) r₂ _ (by simp; omega)]
        have hr₈ : regs₁.getD 8 0 = regs.getD 8 0 + 1 :=
          getD_set_self _ 8 _ (by simp; omega)
        rw [hr₂, hr₈]; dsimp only [regs₁]
        rw [set_comm_of_ne _ _ 0 hne18.symm, set_comm_of_ne (regs.set r₁ v) _ 0 hne12.symm,
          List.set_set, set_comm_of_ne _ _ _ hne28.symm, List.set_set, List.set_set]
        have ha1 : regs.getD r₂ 0 + 1 + v = regs.getD r₂ 0 + (v + 1) := by omega
        have ha2 : regs.getD 8 0 + 1 + v = regs.getD 8 0 + (v + 1) := by omega
        rw [ha1, ha2]
      rw [hregs_eq] at hrest
      exact ⟨s + 4, by omega,
        step_zf367LogNSteps h1 (step_zf367LogNSteps h2 (step_zf367LogNSteps h3 (step_zf367LogNSteps h4 hrest))),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

/-! ### 5.2 Concrete `SubEval367` Instantiations for All 33 Non-Halt Leaves -/

theorem subEval367_48 : SubEval367 48 (fun regs => regs.set 2 (regs.getD 2 0 + 1)) :=
  subEval367_leaf_inc (by decide) (by decide)

theorem subEval367_96 : SubEval367 96 (fun regs => regs.set 2 (regs.getD 2 0 + 2)) := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_48 subEval367_48).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 _ (by omega), List.set_set]

theorem subEval367_118 : SubEval367 118 (fun regs => regs.set 4 0) :=
  subEval367_while_clear 4 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_121 : SubEval367 121 (fun regs => regs.set 5 0) :=
  subEval367_while_clear 5 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_124 : SubEval367 124 (fun regs => regs.set 6 0) :=
  subEval367_while_clear 6 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_128 : SubEval367 128 (fun regs => regs.set 7 0) :=
  subEval367_while_clear 7 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_131 : SubEval367 131 (fun regs => regs.set 8 0) :=
  subEval367_while_clear 8 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_145 : SubEval367 145 (fun regs => regs.set 9 0) :=
  subEval367_while_clear 9 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_149 : SubEval367 149 (fun regs => regs.set 10 0) :=
  subEval367_while_clear 10 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval367_150 : SubEval367 150 (fun regs => regs.set 2 0) :=
  subEval367_while_clear 2 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval367_132 : SubEval367 132 (fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 4 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_134 : SubEval367 134 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 1 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_136 : SubEval367 136 (fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 5 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_138 : SubEval367 138 (fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 6 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_140 : SubEval367 140 (fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 7 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_142 : SubEval367 142 (fun regs => (regs.set 8 0).set 9 (regs.getD 9 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_143 : SubEval367 143 (fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_144 : SubEval367 144 (fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)) :=
  subEval367_while_move1 8 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_146 : SubEval367 146 (fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)) :=
  subEval367_while_move1 9 0 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_148 : SubEval367 148 (fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)) :=
  subEval367_while_move1 9 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_153 : SubEval367 153 (fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)) :=
  subEval367_while_move1 2 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_154 : SubEval367 154 (fun regs => (regs.set 3 0).set 2 (regs.getD 2 0 + regs.getD 3 0)) :=
  subEval367_while_move1 3 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_155 : SubEval367 155 (fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)) :=
  subEval367_while_move1 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval367_119 : SubEval367 119 (fun regs => ((regs.set 1 0).set 0 (regs.getD 0 0 + regs.getD 1 0)).set 8 (regs.getD 8 0 + regs.getD 1 0)) :=
  subEval367_while_move2_right 1 0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_122 : SubEval367 122 (fun regs => ((regs.set 5 0).set 2 (regs.getD 2 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval367_while_move2_right 5 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_123 : SubEval367 123 (fun regs => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval367_while_move2_right 5 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_125 : SubEval367 125 (fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval367_while_move2_right 6 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_126 : SubEval367 126 (fun regs => ((regs.set 6 0).set 10 (regs.getD 10 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval367_while_move2_right 6 10 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_127 : SubEval367 127 (fun regs => ((regs.set 6 0).set 9 (regs.getD 9 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval367_while_move2_right 6 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_129 : SubEval367 129 (fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval367_while_move2_right 7 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_130 : SubEval367 130 (fun regs => ((regs.set 7 0).set 10 (regs.getD 10 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval367_while_move2_right 7 10 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval367_151 : SubEval367 151 (fun regs => ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)) :=
  subEval367_while_move2_right 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval367_102 : SubEval367 102 reg299Op := by
  unfold reg299Op
  exact subEval367_seq (by decide) rfl rfl subEval367_122 subEval367_136

theorem subEval367_75 : SubEval367 75 (fun regs => (regs.set 8 0).set 6 (regs.getD 8 0)) := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_124 subEval367_138).congr ?_
  intro regs hlen
  rw [getD_set_self regs 6 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval367_77 : SubEval367 77 (fun regs => (regs.set 8 0).set 7 (regs.getD 8 0)) := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_128 subEval367_140).congr ?_
  intro regs hlen
  rw [getD_set_self regs 7 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval367_78 : SubEval367 78 (fun regs => (regs.set 8 0).set 2 (regs.getD 8 0)) := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_150 subEval367_143).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval367_101 :
    SubEval367 101 (fun regs =>
      let r₀ := regs.set 8 (regs.getD 8 0 + 1)
      (r₀.set 3 0).set 2 (r₀.getD 2 0 + r₀.getD 3 0)) :=
  subEval367_seq (by decide) rfl rfl (subEval367_leaf_inc (q := 42) (by decide) (by decide)) subEval367_154

theorem subEval367_98 : SubEval367 98 (regPairOp 8 2 3) := by
  intro P hP
  have hP0 := walkReach367_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach367_snoc hP (by decide) (b := 1) rfl
  have hP11 := walkReach367_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach367_snoc hP11 (by decide) (b := 0) rfl
  have hev10 : evalStack367 (P ++ [1]) = .decnz 3 (P ++ [1] ++ [1]) (retStack P) := by
    rw [evalStack367_leaf0 hP1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev21 : evalStack367 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (n : ℕ) (regs : List ℕ), regs.length = 11 →
      regs.getD 2 0 + regs.getD 3 0 = n →
      ∃ s ≥ 1, zf367LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))⟩ ∧
        (((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))).length = 11 := by
    intro n; induction n with
    | zero =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval367_151 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf367LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_zero : regs₁.getD 3 0 = 0 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf367LogStep_of_decnz_zero (regs := regs₁) hev10 hr3_zero
      have hregs_eq : regs₁ = ((regs.set 2 0).set 3 0).set 8 (triLoop 0 (regs.getD 8 0 + regs.getD 2 0)) := by
        dsimp [regs₁, triLoop]
        have hsum : regs.getD 3 0 + regs.getD 2 0 = 0 := by omega
        rw [hsum]
      rw [hregs_eq] at hsteps₀ hstep1
      exact ⟨s₀ + 1, by omega, zf367LogNSteps_bind_eq hsteps₀ (zf367LogStep_one hstep1), by simp [hlen]⟩
    | succ m ih =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval367_151 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf367LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_succ : regs₁.getD 3 0 = m + 1 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf367LogStep_of_decnz_succ (regs := regs₁) hev10 hr3_succ
      obtain ⟨s₃, hs₃, hsteps₃, _⟩ := subEval367_101 (P ++ [1] ++ [1] ++ [0]) hP110 (regs₁.set 3 m) (by simp [regs₁, hlen])
      rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps₃
      dsimp only at hsteps₃
      let regs₂ := ((regs.set 2 m).set 3 0).set 8 (regs.getD 8 0 + regs.getD 2 0 + 1)
      have hbody_eq : (let r₀ := (regs₁.set 3 m).set 8 ((regs₁.set 3 m).getD 8 0 + 1)
          (r₀.set 3 0).set 2 (r₀.getD 2 0 + r₀.getD 3 0)) = regs₂ := by
        dsimp only [regs₁, regs₂]
        have hout_get : ((((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set
            8 (regs.getD 8 0 + regs.getD 2 0)).set 3 m).getD 8 0 = regs.getD 8 0 + regs.getD 2 0 := by
          rw [getD_set_ne _ _ (by decide), getD_set_self _ 8 _ (by simp; omega)]
        rw [hout_get]
        have hr0_eq : ((((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set
            8 (regs.getD 8 0 + regs.getD 2 0)).set 3 m).set 8 (regs.getD 8 0 + regs.getD 2 0 + 1) =
            ((regs.set 2 0).set 3 m).set 8 (regs.getD 8 0 + regs.getD 2 0 + 1) := by
          rw [set_comm_of_ne _ _ m (by decide : (8 : ℕ) ≠ 3), List.set_set, List.set_set]
        rw [hr0_eq]
        have hr2_g : (((regs.set 2 0).set 3 m).set 8 (regs.getD 8 0 + regs.getD 2 0 + 1)).getD 2 0 = 0 := by
          rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ (by decide), getD_set_self regs 2 0 (by omega)]
        have hr3_g : (((regs.set 2 0).set 3 m).set 8 (regs.getD 8 0 + regs.getD 2 0 + 1)).getD 3 0 = m := by
          rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 m (by simp; omega)]
        rw [hr2_g, hr3_g, Nat.zero_add]
        rw [set_comm_of_ne _ _ 0 (by decide : (8 : ℕ) ≠ 3), List.set_set,
          set_comm_of_ne _ _ m (by decide : (8 : ℕ) ≠ 2), set_comm_of_ne (regs.set 2 0) 0 m (by decide), List.set_set]
      rw [hbody_eq] at hsteps₃
      have hstep_jmp := zf367LogStep_of_jump (regs := regs₂) hev21
      have hr2_2 : regs₂.getD 2 0 = m := by
        dsimp [regs₂]; rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ (by decide), getD_set_self regs 2 m (by omega)]
      have hr3_2 : regs₂.getD 3 0 = 0 := by
        dsimp [regs₂]; rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 0 (by simp; omega)]
      have hr8_2 : regs₂.getD 8 0 = regs.getD 8 0 + regs.getD 2 0 + 1 :=
        getD_set_self _ 8 _ (by simp; omega)
      obtain ⟨s_ih, hs_ih, hsteps_ih, _⟩ := ih regs₂ (by simp [regs₂, hlen]) (by omega)
      have hfinal_eq : ((regs₂.set 2 0).set 3 0).set 8 (triLoop m (regs₂.getD 8 0 + regs₂.getD 2 0)) =
          ((regs.set 2 0).set 3 0).set 8 (triLoop (m + 1) (regs.getD 8 0 + regs.getD 2 0)) := by
        rw [hr8_2, hr2_2]
        have htri : triLoop m (regs.getD 8 0 + regs.getD 2 0 + 1 + m) =
            triLoop (m + 1) (regs.getD 8 0 + regs.getD 2 0) := by
          simp only [triLoop]; congr 1; omega
        rw [htri]; dsimp only [regs₂]
        rw [set_comm_of_ne _ _ 0 (by decide : (8 : ℕ) ≠ 2), set_comm_of_ne (regs.set 2 m) 0 0 (by decide),
          List.set_set, set_comm_of_ne _ _ 0 (by decide : (8 : ℕ) ≠ 3), List.set_set, List.set_set]
      rw [hfinal_eq] at hsteps_ih
      have hc1 := zf367LogNSteps_bind_eq hsteps₀ (step_zf367LogNSteps hstep1 hsteps₃)
      exact ⟨(s₀ + (s₃ + 1)) + (s_ih + 1), by omega,
        zf367LogNSteps_bind_eq hc1 (step_zf367LogNSteps hstep_jmp hsteps_ih), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 2 0 + regs.getD 3 0) regs hlen rfl

/-- Left-associated `unpair(scratch1, scratch2, rin)` (`110` for `rin = 0`, `111` for `rin = 3`),
eliminating `6.continue.3`. -/
theorem subEval367_unpair_left {q q_dec : Fin 367} (rin : ℕ)
    (hrin : rin < 11) (hne8 : rin ≠ 8) (hne9 : rin ≠ 9) (hq : 65 ≤ q.val)
    (htr0 : zf367Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState367 q_dec = true) (hdec : isLeafInc367 q_dec = false)
    (hlr : logLeafReg367 q_dec = rin)
    (htr1 : zf367Trans q 1 = some (1, .right, 107)) :
    SubEval367 q (regUnpairGen 8 9 rin) := by
  intro P hP
  have hP1 := walkReach367_snoc hP hq htr1
  have hP10 := walkReach367_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach367_snoc hP10 (by decide) (b := 1) rfl
  have hP11 := walkReach367_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach367_snoc hP11 (by decide) (b := 0) rfl
  have hev0 : evalStack367 (trimZeros P) = .decnz rin (P ++ [1]) (retStack P) := by
    rw [evalStack367_trimZeros, evalStack367_leaf0 hP hq htr0 hleaf]; simp [hdec, hlr]
  have hev100 : evalStack367 (P ++ [1]) = .inc 8 (P ++ [1] ++ [0] ++ [1]) := by
    have h1 := evalStack367_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack367_trimZeros (P ++ [1] ++ [0]), trimZeros_append_zero, trimZeros_append_one] at h1
    exact h1
  have hev101 : evalStack367 (P ++ [1] ++ [0] ++ [1]) =
      .decnz 9 (P ++ [1] ++ [0] ++ [1] ++ [1]) (P ++ [1] ++ [1]) := by
    have h1 := evalStack367_leaf0 hP101 (by decide) rfl (by decide)
    rw [retStack_append_one, retStack_append_zero] at h1
    exact h1
  have hev1011 : evalStack367 (P ++ [1] ++ [0] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P ++ [1] ++ [0] ++ [1]) (k := 2) (by decide) hP101 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev111 : evalStack367 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack367_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (z : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD rin 0 = z →
      ∃ s ≥ 1, zf367LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, regUnpairGen 8 9 rin regs⟩ ∧
        (regUnpairGen 8 9 rin regs).length = 11 := by
    intro z; induction z with
    | zero =>
      intro regs hlen hz
      have hstep := zf367LogStep_of_decnz_zero hev0 hz
      have hset : regUnpairGen 8 9 rin regs = regs := by
        unfold regUnpairGen; rw [hz]; dsimp [unpairLoop]
        rw [set_eq_self_of_getD_eq hz, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf367LogStep_one hstep, hlen⟩
    | succ z ih =>
      intro regs hlen hz
      have hstep1 := zf367LogStep_of_decnz_succ hev0 hz
      let regs₁ := (regs.set rin z).set 8 (regs.getD 8 0 + 1)
      have hstep2 : zf367LogStep ⟨P ++ [1], regs.set rin z⟩ =
          some ⟨P ++ [1] ++ [0] ++ [1], regs₁⟩ := by
        rw [zf367LogStep_of_inc hev100, getD_set_ne _ _ hne8]
      have hr9_1 : regs₁.getD 9 0 = regs.getD 9 0 := by
        dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ hne9]
      rcases hy : regs.getD 9 0 with _ | y
      · have hstep3 := zf367LogStep_of_decnz_zero (regs := regs₁) hev101 (by rw [hr9_1, hy])
        obtain ⟨sm, hsm, hsteps_m, _⟩ := subEval367_142 (P ++ [1] ++ [1] ++ [0]) hP110 regs₁ (by simp [regs₁, hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_m
        dsimp only at hsteps_m
        let regs₂ := ((regs.set rin z).set 8 0).set 9 (regs.getD 8 0 + 1)
        have hm_eq : (regs₁.set 8 0).set 9 (regs₁.getD 9 0 + regs₁.getD 8 0) = regs₂ := by
          rw [hr9_1, hy, Nat.zero_add]; dsimp [regs₁, regs₂]
          rw [getD_set_self _ 8 _ (by simp; omega), List.set_set]
        rw [hm_eq] at hsteps_m
        have hstep_jmp := zf367LogStep_of_jump (regs := regs₂) hev111
        have hrin_2 : regs₂.getD rin 0 = z := by
          dsimp [regs₂]; rw [getD_set_ne _ _ hne9.symm, getD_set_ne _ _ hne8.symm, getD_set_self regs rin z (by omega)]
        obtain ⟨s_ih, hs_ih, hsteps_ih, _⟩ := ih regs₂ (by simp [regs₂, hlen]) hrin_2
        have hgen_eq : regUnpairGen 8 9 rin regs₂ = regUnpairGen 8 9 rin regs := by
          unfold regUnpairGen
          have hr8_2 : regs₂.getD 8 0 = 0 := by
            dsimp [regs₂]; rw [getD_set_ne _ _ (by decide), getD_set_self _ 8 0 (by simp; omega)]
          have hr9_2 : regs₂.getD 9 0 = regs.getD 8 0 + 1 := getD_set_self _ 9 _ (by simp; omega)
          have hls : unpairLoop (z + 1) (regs.getD 8 0, 0) = unpairLoop z (0, regs.getD 8 0 + 1) := rfl
          rw [hrin_2, hr8_2, hr9_2, hz, hy, hls]; dsimp only [regs₂]
          rw [set_comm_of_ne _ _ 0 hne9.symm, set_comm_of_ne (regs.set rin z) 0 0 hne8.symm,
            List.set_set, set_comm_of_ne _ _ _ (by decide : (9 : ℕ) ≠ 8), List.set_set, List.set_set]
        rw [hgen_eq] at hsteps_ih
        have hc1 := step_zf367LogNSteps hstep1 (step_zf367LogNSteps hstep2 (step_zf367LogNSteps hstep3 hsteps_m))
        exact ⟨(sm + 3) + (s_ih + 1), by omega,
          zf367LogNSteps_bind_eq hc1 (step_zf367LogNSteps hstep_jmp hsteps_ih), by simp [regUnpairGen, hlen]⟩
      · have hstep3 := zf367LogStep_of_decnz_succ (regs := regs₁) hev101 (by rw [hr9_1, hy])
        let regs₂ := regs₁.set 9 y
        have hstep_jmp := zf367LogStep_of_jump (regs := regs₂) hev1011
        have hrin_2 : regs₂.getD rin 0 = z := by
          dsimp [regs₂, regs₁]; rw [getD_set_ne _ _ hne9.symm, getD_set_ne _ _ hne8.symm, getD_set_self regs rin z (by omega)]
        obtain ⟨s_ih, hs_ih, hsteps_ih, _⟩ := ih regs₂ (by simp [regs₂, regs₁, hlen]) hrin_2
        have hgen_eq : regUnpairGen 8 9 rin regs₂ = regUnpairGen 8 9 rin regs := by
          unfold regUnpairGen
          have hr8_2 : regs₂.getD 8 0 = regs.getD 8 0 + 1 := by
            dsimp [regs₂, regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_self _ 8 _ (by simp; omega)]
          have hr9_2 : regs₂.getD 9 0 = y := getD_set_self _ 9 y (by simp [regs₁, hlen])
          have hls : unpairLoop (z + 1) (regs.getD 8 0, y + 1) = unpairLoop z (regs.getD 8 0 + 1, y) := rfl
          rw [hrin_2, hr8_2, hr9_2, hz, hy, hls]; dsimp only [regs₂, regs₁]
          rw [set_comm_of_ne _ y 0 hne9.symm, set_comm_of_ne (regs.set rin z) _ 0 hne8.symm,
            List.set_set, set_comm_of_ne _ y _ (by decide : (9 : ℕ) ≠ 8), List.set_set, List.set_set]
        rw [hgen_eq] at hsteps_ih
        exact ⟨s_ih + 4, by omega,
          step_zf367LogNSteps hstep1 (step_zf367LogNSteps hstep2
            (step_zf367LogNSteps hstep3 (step_zf367LogNSteps hstep_jmp hsteps_ih))),
          by simp [regUnpairGen, hlen]⟩
  intro regs hlen; exact hloop (regs.getD rin 0) regs hlen rfl

theorem subEval367_110 : SubEval367 110 (regUnpairGen 8 9 0) :=
  subEval367_unpair_left 0 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval367_111 : SubEval367 111 (regUnpairGen 8 9 3) :=
  subEval367_unpair_left 3 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval367_97 : SubEval367 97 reg289Op := by
  unfold reg289Op
  exact subEval367_seq (by decide) rfl rfl subEval367_111 subEval367_148

theorem subEval367_71 : SubEval367 71 (fun regs => regs.set 4 (regs.getD 4 0 + 2)) := by
  refine (subEval367_seq (by decide) rfl rfl
    (subEval367_leaf_inc (q := 30) (by decide) (by decide))
    (subEval367_leaf_inc (q := 30) (by decide) (by decide))).congr ?_
  intro regs hlen
  change (regs.set 4 (regs.getD 4 0 + 1)).set 4 ((regs.set 4 (regs.getD 4 0 + 1)).getD 4 0 + 1) =
    regs.set 4 (regs.getD 4 0 + 2)
  rw [getD_set_self regs 4 _ (by omega), List.set_set]

theorem subEval367_73 : SubEval367 73 (fun regs => reg289Op (regs.set 4 (regs.getD 4 0 + 1))) :=
  subEval367_seq (by decide) rfl rfl (subEval367_leaf_inc (q := 30) (by decide) (by decide)) subEval367_97

theorem subEval367_66 (Q : List (Fin 2)) (hQ : walkReach367 366 Q = some 66)
    (regs : List ℕ) (hlen : regs.length = 11) :
    ∃ s ≥ 1,
      zf367LogNSteps s ⟨trimZeros Q, regs⟩ =
        some ⟨if regs.getD 4 0 = 1 then retStack Q else (popBreakRev 1 Q.reverse).reverse,
              if regs.getD 4 0 = 1 then reg289Op regs else regs⟩ ∧
      (if regs.getD 4 0 = 1 then reg289Op regs else regs).length = 11 := by
  have hQ0 := walkReach367_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach367_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach367_snoc hQ01 (by decide) (b := 0) rfl
  have hQ0101 := walkReach367_snoc hQ010 (by decide) (b := 1) rfl
  have hQ01010 := walkReach367_snoc hQ0101 (by decide) (b := 0) rfl
  have hQ011 := walkReach367_snoc hQ01 (by decide) (b := 1) rfl
  have hQ0110 := walkReach367_snoc hQ011 (by decide) (b := 0) rfl
  have hev0 : evalStack367 (trimZeros Q) = .decnz 4 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack367_trimZeros, evalStack367_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev_brk : evalStack367 (Q ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse :=
    evalStack367_break1 (k := 1) (by decide) hQ (by decide) rfl
  have hev2 : evalStack367 (Q ++ [0] ++ [1]) =
      .decnz 4 (Q ++ [0] ++ [1] ++ [0] ++ [1]) (Q ++ [0] ++ [1] ++ [1]) := by
    have h := evalStack367_leaf0 hQ010 (by decide) rfl (by decide)
    rw [← evalStack367_trimZeros (Q ++ [0] ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  rcases hv : regs.getD 4 0 with _ | _ | v
  · simp only [Nat.zero_ne_one, ↓reduceIte]
    exact ⟨2, by omega, step_zf367LogNSteps (zf367LogStep_of_decnz_zero hev0 hv)
      (zf367LogStep_one (zf367LogStep_of_jump hev_brk)), hlen⟩
  · simp only [↓reduceIte]
    have h1 := zf367LogStep_of_decnz_succ hev0 hv
    have hv0 : (regs.set 4 0).getD 4 0 = 0 := getD_set_self regs 4 0 (by omega)
    have h2 := zf367LogStep_of_decnz_zero hev2 hv0
    obtain ⟨s, hs, hsteps_73, hlen_73⟩ := subEval367_73 (Q ++ [0] ++ [1] ++ [1] ++ [0]) hQ0110 (regs.set 4 0) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_73
    dsimp only at hsteps_73 hlen_73
    have hrestore : (regs.set 4 0).set 4 ((regs.set 4 0).getD 4 0 + 1) = regs := by
      rw [hv0, List.set_set, set_eq_self_of_getD_eq hv]
    rw [hrestore] at hsteps_73 hlen_73
    have hev_ret : evalStack367 (Q ++ [0] ++ [1] ++ [1] ++ [1]) = .jump (retStack Q) := by
      have h := evalStack367_break1 (P := Q ++ [0] ++ [1] ++ [1]) (k := 1) (by decide) hQ011 (by decide) rfl
      simpa [retStack] using h
    have h4 := zf367LogStep_of_jump (regs := reg289Op regs) hev_ret
    exact ⟨s + 3, by omega, step_zf367LogNSteps h1 (step_zf367LogNSteps h2
      (zf367LogNSteps_bind_eq hsteps_73 (zf367LogStep_one h4))), hlen_73⟩
  · have hne : v + 1 + 1 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    have h1 := zf367LogStep_of_decnz_succ hev0 hv
    have hv1 : (regs.set 4 (v + 1)).getD 4 0 = v + 1 := getD_set_self regs 4 (v + 1) (by omega)
    have h2 := zf367LogStep_of_decnz_succ hev2 hv1
    rw [List.set_set] at h2
    obtain ⟨s, hs, hsteps_71, _⟩ := subEval367_71 (Q ++ [0] ++ [1] ++ [0] ++ [1] ++ [0]) hQ01010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_71
    dsimp only at hsteps_71
    have hrestore : (regs.set 4 v).set 4 ((regs.set 4 v).getD 4 0 + 2) = regs := by
      rw [getD_set_self regs 4 v (by omega), List.set_set, set_eq_self_of_getD_eq hv]
    rw [hrestore] at hsteps_71
    have hev_b1 : evalStack367 (Q ++ [0] ++ [1] ++ [0] ++ [1] ++ [1]) = .jump (Q ++ [1]) := by
      have h := evalStack367_break1 (P := Q ++ [0] ++ [1] ++ [0] ++ [1]) (k := 1) (by decide) hQ0101 (by decide) rfl
      simpa using h
    have h4 := zf367LogStep_of_jump (regs := regs) hev_b1
    have h5 := zf367LogStep_of_jump (regs := regs) hev_brk
    exact ⟨s + 4, by omega, step_zf367LogNSteps h1 (step_zf367LogNSteps h2
      (zf367LogNSteps_bind_eq hsteps_71 (step_zf367LogNSteps h4 (zf367LogStep_one h5)))), hlen⟩

theorem subEval367_74 : SubEval367 74 regCparam2Op := by
  refine (subEval367_cond (cond := fun regs => regs.getD 4 0 = 1) (by decide) rfl rfl subEval367_66 subEval367_75).congr ?_
  intro regs _hlen; unfold regCparam2Op; split_ifs <;> rfl

theorem subEval367_76 : SubEval367 76 regCparam3Op := by
  refine (subEval367_cond (cond := fun regs => regs.getD 4 0 = 1) (by decide) rfl rfl subEval367_66 subEval367_77).congr ?_
  intro regs _hlen; unfold regCparam3Op; split_ifs <;> rfl

/-- `select().1` (State `103`): if `axiomcode = 0`, moves `scratch1` (`8`) to `topwff` (`2`);
otherwise decrements `axiomcode` (`4`) and clears `scratch1` (`8`). -/
def regSelect1Op367 (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 = 0 then
    (regs.set 8 0).set 2 (regs.getD 8 0)
  else
    (regs.set 4 (regs.getD 4 0 - 1)).set 8 0

theorem subEval367_103 : SubEval367 103 regSelect1Op367 := by
  intro P hP regs hlen
  unfold regSelect1Op367
  have hP0 := walkReach367_snoc hP (by decide) (b := 0) rfl
  have hP01 := walkReach367_snoc hP0 (by decide) (b := 1) rfl
  have hP010 := walkReach367_snoc hP01 (by decide) (b := 0) rfl
  have hP1 := walkReach367_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack367 (trimZeros P) = .decnz 4 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack367_trimZeros, evalStack367_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf367LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps_78, hlen_78⟩ := subEval367_78 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps_78
    exact ⟨s + 1, by omega, step_zf367LogNSteps h1 hsteps_78, hlen_78⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf367LogStep_of_decnz_succ hev0 hv
    obtain ⟨s, hs, hsteps_131, _⟩ := subEval367_131 (P ++ [0] ++ [1] ++ [0]) hP010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_131
    have hev_brk : evalStack367 (P ++ [0] ++ [1] ++ [1]) = .jump (retStack P) := by
      have h := evalStack367_break1 (P := P ++ [0] ++ [1]) (k := 1) (by decide) hP01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf367LogStep_of_jump (regs := (regs.set 4 v).set 8 0) hev_brk
    exact ⟨s + 2, by omega, step_zf367LogNSteps h1 (zf367LogNSteps_bind_eq hsteps_131 (zf367LogStep_one h3)), by simp [hlen]⟩

/-- `if_eq().n_097.0` (State `79`) without `6.break.2`: zeroes `scratch2` (`9`) and `scratch3` (`10`),
returning normally to `retStack Q` iff equal, else breaking 1 level via `83 -> 84 -> 85 -> 61`. -/
theorem subEval367_79 (Q : List (Fin 2)) (hQ : walkReach367 366 Q = some 79) :
    ∀ (regs : List ℕ), regs.length = 11 →
      ∃ s ≥ 1,
        zf367LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if regs.getD 9 0 = regs.getD 10 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 10 0⟩ ∧
        ((regs.set 9 0).set 10 0).length = 11 := by
  have hQ0 := walkReach367_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach367_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach367_snoc hQ01 (by decide) (b := 0) rfl
  have hQ011 := walkReach367_snoc hQ01 (by decide) (b := 1) rfl
  have hQ0110 := walkReach367_snoc hQ011 (by decide) (b := 0) rfl
  have hQ1 := walkReach367_snoc hQ (by decide) (b := 1) rfl
  have hQ11 := walkReach367_snoc hQ1 (by decide) (b := 1) rfl
  have hQ110 := walkReach367_snoc hQ11 (by decide) (b := 0) rfl
  have hev80 : evalStack367 (trimZeros Q) = .decnz 9 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack367_trimZeros, evalStack367_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev82 : evalStack367 (Q ++ [0] ++ [1]) =
      .decnz 10 (Q ++ [0] ++ [1] ++ [0] ++ [1]) (Q ++ [0] ++ [1] ++ [1]) := by
    have h := evalStack367_leaf0 hQ010 (by decide) rfl (by decide)
    rw [← evalStack367_trimZeros (Q ++ [0] ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev82_cont : evalStack367 (Q ++ [0] ++ [1] ++ [0] ++ [1]) = .jump (trimZeros Q) := by
    have h := evalStack367_continue1 (P := Q ++ [0] ++ [1] ++ [0]) (k := 1) (by decide) hQ010 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev83_inc : evalStack367 (Q ++ [0] ++ [1] ++ [1] ++ [1]) = .inc 10 (Q ++ [1]) := by
    have h := evalStack367_leaf1_inc hQ011 (by decide) rfl (by decide) (by decide)
    rw [retStack_append_one, retStack_append_one, retStack_append_zero] at h
    exact h
  have hev84 : evalStack367 (Q ++ [1]) = .decnz 10 (Q ++ [1] ++ [1]) (retStack Q) := by
    rw [evalStack367_leaf0 hQ1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev85_brk : evalStack367 (Q ++ [1] ++ [1] ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse := by
    have h := evalStack367_break1 (P := Q ++ [1] ++ [1]) (k := 1) (by decide) hQ11 (by decide) rfl
    simpa using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD 9 0 = v →
      ∃ s ≥ 1,
        zf367LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if v = regs.getD 10 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 10 0⟩ ∧
        ((regs.set 9 0).set 10 0).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have h1 := zf367LogStep_of_decnz_zero hev80 hv
      rcases hw : regs.getD 10 0 with _ | w
      · simp only [↓reduceIte]
        have h2 := zf367LogStep_of_decnz_zero hev84 hw
        rw [set_eq_self_of_getD_eq hv, set_eq_self_of_getD_eq hw]
        exact ⟨2, by omega, step_zf367LogNSteps h1 (zf367LogStep_one h2), hlen⟩
      · have hne : 0 ≠ w + 1 := by omega
        simp only [hne, ↓reduceIte]
        have h2 := zf367LogStep_of_decnz_succ hev84 hw
        obtain ⟨s, hs, hsteps_149, _⟩ := subEval367_149 (Q ++ [1] ++ [1] ++ [0]) hQ110 (regs.set 10 w) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_149
        dsimp only at hsteps_149; rw [List.set_set] at hsteps_149
        have h4 := zf367LogStep_of_jump (regs := regs.set 10 0) hev85_brk
        rw [set_eq_self_of_getD_eq hv]
        exact ⟨s + 3, by omega, step_zf367LogNSteps h1 (step_zf367LogNSteps h2
          (zf367LogNSteps_bind_eq hsteps_149 (zf367LogStep_one h4))), by simp [hlen]⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf367LogStep_of_decnz_succ hev80 hv
      rcases hw : regs.getD 10 0 with _ | w
      · have hne : v + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hw' : (regs.set 9 v).getD 10 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf367LogStep_of_decnz_zero hev82 hw'
        obtain ⟨s1, hs1, hsteps_145, _⟩ := subEval367_145 (Q ++ [0] ++ [1] ++ [1] ++ [0]) hQ0110 (regs.set 9 v) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_145
        dsimp only at hsteps_145; rw [List.set_set] at hsteps_145
        have h3 := zf367LogStep_of_inc (regs := regs.set 9 0) hev83_inc
        have hw0 : (regs.set 9 0).getD 10 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        rw [hw0, Nat.zero_add] at h3
        have hw1 : ((regs.set 9 0).set 10 1).getD 10 0 = 1 := getD_set_self _ 10 1 (by simp [hlen])
        have h4 := zf367LogStep_of_decnz_succ (regs := (regs.set 9 0).set 10 1) hev84 hw1
        rw [List.set_set] at h4
        obtain ⟨s2, hs2, hsteps_149, _⟩ := subEval367_149 (Q ++ [1] ++ [1] ++ [0]) hQ110 ((regs.set 9 0).set 10 0) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_149
        dsimp only at hsteps_149; rw [List.set_set] at hsteps_149
        have h6 := zf367LogStep_of_jump (regs := (regs.set 9 0).set 10 0) hev85_brk
        have hc := step_zf367LogNSteps h1 (step_zf367LogNSteps h2
          (zf367LogNSteps_bind_eq hsteps_145 (step_zf367LogNSteps h3
            (step_zf367LogNSteps h4 (zf367LogNSteps_bind_eq hsteps_149 (zf367LogStep_one h6))))))
        exact ⟨_, by omega, hc, by simp [hlen]⟩
      · have hw' : (regs.set 9 v).getD 10 0 = w + 1 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf367LogStep_of_decnz_succ hev82 hw'
        let regs₁ := (regs.set 9 v).set 10 w
        have h3 := zf367LogStep_of_jump (regs := regs₁) hev82_cont
        have hv₁ : regs₁.getD 9 0 = v := by
          dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_self regs 9 v (by omega)]
        have hw₁ : regs₁.getD 10 0 = w := getD_set_self (regs.set 9 v) 10 w (by simp [hlen])
        obtain ⟨s, hs, hsteps_ih, _⟩ := ih regs₁ (by simp [regs₁, hlen]) hv₁
        have hset_eq : (regs₁.set 9 0).set 10 0 = (regs.set 9 0).set 10 0 := by
          dsimp only [regs₁]; rw [set_comm_of_ne (regs.set 9 v) w 0 (by decide), List.set_set, List.set_set]
        have heq_iff : (v = w) ↔ (v + 1 = w + 1) := ⟨congrArg (· + 1), Nat.succ.inj⟩
        rw [hw₁, hset_eq] at hsteps_ih
        have hcond : (if v = w then retStack Q else (popBreakRev 1 Q.reverse).reverse) =
            (if v + 1 = w + 1 then retStack Q else (popBreakRev 1 Q.reverse).reverse) := by simp only [heq_iff]
        rw [hcond] at hsteps_ih
        exact ⟨s + 3, by omega,
          step_zf367LogNSteps h1 (step_zf367LogNSteps h2 (step_zf367LogNSteps h3 hsteps_ih)), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 9 0) regs hlen rfl

theorem subEval367_86 : SubEval367 86 reg92Op :=
  subEval367_cond (cond := fun regs => regs.getD 9 0 = regs.getD 10 0) (by decide) rfl rfl subEval367_79 subEval367_150

theorem subEval367_87 : SubEval367 87 reg93Op := by
  refine (subEval367_cond (cond := fun regs => regs.getD 9 0 = regs.getD 10 0) (by decide) rfl rfl subEval367_79 subEval367_102).congr ?_
  intro regs _hlen
  unfold reg93Op reg94Op reg299Op
  split_ifs
  · simp only [set_comm_of_ne _ _ _ (by decide : (2 : ℕ) ≠ 8)]
  · rfl

theorem subEval367_91 : SubEval367 91 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)) := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_134 (subEval367_leaf_inc (q := 32) (by decide) (by decide))).congr ?_
  intro regs hlen
  change ((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).set 1
    (((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).getD 1 0 + 1) =
    (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)
  rw [getD_set_self _ 1 _ (by simp [hlen]), List.set_set]

theorem subEval367_90 : SubEval367 90 reg97Op := by
  refine (subEval367_seq (by decide) rfl rfl subEval367_119 subEval367_91).congr ?_
  intro regs _hlen
  unfold reg97Op
  simp only [set_comm_of_ne _ _ _ (by decide : (0 : ℕ) ≠ 8)]

theorem subEval367_88 : SubEval367 88 reg95Op := by
  intro P hP regs hlen
  unfold reg95Op
  have hP0 := walkReach367_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach367_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack367 (trimZeros P) = .decnz 0 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack367_trimZeros, evalStack367_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 0 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf367LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps, hlen'⟩ := subEval367_90 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps
    exact ⟨s + 1, by omega, step_zf367LogNSteps h1 hsteps, hlen'⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf367LogStep_of_decnz_succ hev0 hv
    have hev_brk : evalStack367 (P ++ [0] ++ [1]) = .jump (retStack P) := by
      have h := evalStack367_break1 (P := P ++ [0]) (k := 1) (by decide) hP0 (by decide) rfl
      simpa [retStack] using h
    exact ⟨2, by omega, step_zf367LogNSteps h1 (zf367LogStep_one (zf367LogStep_of_jump hev_brk)), by simp [hlen]⟩

/-! ### 5.3 Binary Call-Tree Flattening (`BTree367`) & Algebraic Equivalence with `rpnZf393AllClausesOp` -/

def evalOp367 (q : Fin 367) (regs : List ℕ) : List ℕ :=
  match q.val with
  | 48 => regs.set 2 (regs.getD 2 0 + 1)
  | 74 => regCparam2Op regs
  | 75 => (regs.set 8 0).set 6 (regs.getD 8 0)
  | 76 => regCparam3Op regs
  | 77 => (regs.set 8 0).set 7 (regs.getD 8 0)
  | 86 => reg92Op regs
  | 87 => reg93Op regs
  | 88 => reg95Op regs
  | 96 => regs.set 2 (regs.getD 2 0 + 2)
  | 97 => reg289Op regs
  | 98 => regPairOp 8 2 3 regs
  | 102 => reg299Op regs
  | 103 => regSelect1Op367 regs
  | 110 => regUnpairGen 8 9 0 regs
  | 111 => regUnpairGen 8 9 3 regs
  | 118 => regs.set 4 0
  | 121 => regs.set 5 0
  | 123 => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)
  | 125 => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 126 => ((regs.set 6 0).set 10 (regs.getD 10 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 127 => ((regs.set 6 0).set 9 (regs.getD 9 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 129 => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 130 => ((regs.set 7 0).set 10 (regs.getD 10 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 132 => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)
  | 136 => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)
  | 138 => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)
  | 140 => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)
  | 143 => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)
  | 144 => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)
  | 146 => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)
  | 148 => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)
  | 153 => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)
  | 155 => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)
  | _ => regs

def validLeaf367 (q : Fin 367) : Bool :=
  q.val ∈ [48, 74, 75, 76, 77, 86, 87, 88, 96, 97, 98, 102, 103, 110, 111, 118, 121,
           123, 125, 126, 127, 129, 130, 132, 136, 138, 140, 143, 144, 146, 148, 153, 155]

theorem subEval367_evalOp367 {q : Fin 367} (hv : validLeaf367 q = true) :
    SubEval367 q (evalOp367 q) := by
  have hmem : q.val = 48 ∨ q.val = 74 ∨ q.val = 75 ∨ q.val = 76 ∨ q.val = 77 ∨ q.val = 86 ∨
      q.val = 87 ∨ q.val = 88 ∨ q.val = 96 ∨ q.val = 97 ∨ q.val = 98 ∨ q.val = 102 ∨
      q.val = 103 ∨ q.val = 110 ∨ q.val = 111 ∨ q.val = 118 ∨ q.val = 121 ∨ q.val = 123 ∨
      q.val = 125 ∨ q.val = 126 ∨ q.val = 127 ∨ q.val = 129 ∨ q.val = 130 ∨ q.val = 132 ∨
      q.val = 136 ∨ q.val = 138 ∨ q.val = 140 ∨ q.val = 143 ∨ q.val = 144 ∨ q.val = 146 ∨
      q.val = 148 ∨ q.val = 153 ∨ q.val = 155 := by
    simpa [validLeaf367] using hv
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have : q = 48 := by ext; exact h
    subst this; exact subEval367_48
  · have : q = 74 := by ext; exact h
    subst this; exact subEval367_74
  · have : q = 75 := by ext; exact h
    subst this; exact subEval367_75
  · have : q = 76 := by ext; exact h
    subst this; exact subEval367_76
  · have : q = 77 := by ext; exact h
    subst this; exact subEval367_77
  · have : q = 86 := by ext; exact h
    subst this; exact subEval367_86
  · have : q = 87 := by ext; exact h
    subst this; exact subEval367_87
  · have : q = 88 := by ext; exact h
    subst this; exact subEval367_88
  · have : q = 96 := by ext; exact h
    subst this; exact subEval367_96
  · have : q = 97 := by ext; exact h
    subst this; exact subEval367_97
  · have : q = 98 := by ext; exact h
    subst this; exact subEval367_98
  · have : q = 102 := by ext; exact h
    subst this; exact subEval367_102
  · have : q = 103 := by ext; exact h
    subst this; exact subEval367_103
  · have : q = 110 := by ext; exact h
    subst this; exact subEval367_110
  · have : q = 111 := by ext; exact h
    subst this; exact subEval367_111
  · have : q = 118 := by ext; exact h
    subst this; exact subEval367_118
  · have : q = 121 := by ext; exact h
    subst this; exact subEval367_121
  · have : q = 123 := by ext; exact h
    subst this; exact subEval367_123
  · have : q = 125 := by ext; exact h
    subst this; exact subEval367_125
  · have : q = 126 := by ext; exact h
    subst this; exact subEval367_126
  · have : q = 127 := by ext; exact h
    subst this; exact subEval367_127
  · have : q = 129 := by ext; exact h
    subst this; exact subEval367_129
  · have : q = 130 := by ext; exact h
    subst this; exact subEval367_130
  · have : q = 132 := by ext; exact h
    subst this; exact subEval367_132
  · have : q = 136 := by ext; exact h
    subst this; exact subEval367_136
  · have : q = 138 := by ext; exact h
    subst this; exact subEval367_138
  · have : q = 140 := by ext; exact h
    subst this; exact subEval367_140
  · have : q = 143 := by ext; exact h
    subst this; exact subEval367_143
  · have : q = 144 := by ext; exact h
    subst this; exact subEval367_144
  · have : q = 146 := by ext; exact h
    subst this; exact subEval367_146
  · have : q = 148 := by ext; exact h
    subst this; exact subEval367_148
  · have : q = 153 := by ext; exact h
    subst this; exact subEval367_153
  · have : q = 155 := by ext; exact h
    subst this; exact subEval367_155

def evalList367 (L : List (Fin 367)) (regs : List ℕ) : List ℕ :=
  L.foldl (fun r q => evalOp367 q r) regs

theorem evalList367_nil (regs : List ℕ) : evalList367 [] regs = regs := rfl
theorem evalList367_cons (q : Fin 367) (L : List (Fin 367)) (regs : List ℕ) :
    evalList367 (q :: L) regs = evalList367 L (evalOp367 q regs) := rfl
theorem evalList367_append (L₁ L₂ : List (Fin 367)) (regs : List ℕ) :
    evalList367 (L₁ ++ L₂) regs = evalList367 L₂ (evalList367 L₁ regs) :=
  List.foldl_append

inductive BTree367 where
  | leaf (q : Fin 367)
  | node (q : Fin 367) (l r : BTree367)
  deriving DecidableEq

def BTree367.root : BTree367 → Fin 367
  | .leaf q => q
  | .node q _ _ => q

def BTree367.flat : BTree367 → List (Fin 367)
  | .leaf q => [q]
  | .node _ l r => l.flat ++ r.flat

theorem BTree367.flat_ne_nil (t : BTree367) : t.flat ≠ [] := by
  cases t with
  | leaf q => simp [BTree367.flat]
  | node _ l r => simp [BTree367.flat, BTree367.flat_ne_nil l]

def BTree367.rightDepth : BTree367 → ℕ
  | .leaf _ => 0
  | .node _ _ r => r.rightDepth + 1

def BTree367.fullOk : BTree367 → Bool
  | .leaf q => validLeaf367 q
  | .node q l r =>
    (65 ≤ q.val) &&
    (zf367Trans q 0 == some (0, .right, l.root)) &&
    (zf367Trans q 1 == some (1, .right, r.root)) &&
    l.fullOk && r.fullOk

def BTree367.rightmostOk : BTree367 → Bool
  | .leaf q => q == 92
  | .node q l r =>
    (65 ≤ q.val) &&
    (zf367Trans q 0 == some (0, .right, l.root)) &&
    (zf367Trans q 1 == some (1, .right, r.root)) &&
    l.fullOk && r.rightmostOk

theorem BTree367.eval_full (t : BTree367) (hok : t.fullOk = true) :
    SubEval367 t.root (evalList367 t.flat) := by
  induction t with
  | leaf q => exact subEval367_evalOp367 hok
  | node q l r ihl ihr =>
    simp only [BTree367.fullOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hq, htr0⟩, htr1⟩, hl⟩, hr⟩ := hok
    refine (subEval367_seq hq htr0 htr1 (ihl hl) (ihr hr)).congr ?_
    intro regs _hlen
    simp [BTree367.flat, evalList367_append]

theorem BTree367.eval_rightmost (t : BTree367) (hok : t.rightmostOk = true) :
    ∀ (P : List (Fin 2)), walkReach367 366 P = some t.root →
      ∀ (regs : List ℕ), regs.length = 11 →
        ∃ s, zf367LogNSteps s ⟨trimZeros P, regs⟩ =
          some ⟨trimZeros (P ++ List.replicate t.rightDepth 1), evalList367 t.flat.dropLast regs⟩ ∧
          (evalList367 t.flat.dropLast regs).length = 11 := by
  induction t with
  | leaf q =>
    intro P _hP regs hlen
    exact ⟨0, by simp [BTree367.rightDepth, BTree367.flat, evalList367, zf367LogNSteps], hlen⟩
  | node q l r ihr_unused ihr =>
    simp only [BTree367.rightmostOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hq, htr0⟩, htr1⟩, hl⟩, hr⟩ := hok
    intro P hP regs hlen
    have hP0 := walkReach367_snoc hP hq htr0
    have hP1 := walkReach367_snoc hP hq htr1
    obtain ⟨s₁, _, hsteps₁, hlen₁⟩ := BTree367.eval_full l hl (P ++ [0]) hP0 regs hlen
    rw [trimZeros_append_zero, retStack_append_zero] at hsteps₁
    obtain ⟨s₂, hsteps₂, hlen₂⟩ := ihr hr (P ++ [1]) hP1 (evalList367 l.flat regs) hlen₁
    rw [trimZeros_append_one] at hsteps₂
    have hdl : (l.flat ++ r.flat).dropLast = l.flat ++ r.flat.dropLast :=
      List.dropLast_append_of_ne_nil (BTree367.flat_ne_nil r)
    have hrep : (P ++ [1]) ++ List.replicate r.rightDepth (1 : Fin 2) =
        P ++ List.replicate (r.rightDepth + 1) 1 := by
      rw [List.append_assoc, List.singleton_append, List.replicate_succ]
    rw [hrep] at hsteps₂
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · simpa [BTree367.flat, BTree367.rightDepth, hdl, evalList367_append] using
        zf367LogNSteps_bind_eq hsteps₁ hsteps₂
    · simpa [BTree367.flat, hdl, evalList367_append] using hlen₂

def buildTree367 : ℕ → Fin 367 → BTree367
  | 0, q => .leaf q
  | fuel + 1, q =>
    if 156 ≤ q.val then
      match zf367Trans q 0, zf367Trans q 1 with
      | some (0, .right, l), some (1, .right, r) =>
        .node q (buildTree367 fuel l) (buildTree367 fuel r)
      | _, _ => .leaf q
    else .leaf q

def tree367 : BTree367 := buildTree367 35 366

set_option maxHeartbeats 0 in
-- Exhaustive structural check over the 2,891-leaf call tree rooted at State 366.
theorem tree367_rightmostOk : tree367.rightmostOk = true := by decide

theorem tree367_root : tree367.root = 366 := rfl
theorem tree367_rightDepth : tree367.rightDepth = 3 := by decide

def header367 : List (Fin 367) :=
  [88, 118, 121, 110, 146, 132, 110, 146, 136, 110, 146, 75, 110, 146, 77]

def WffList367 (L : List (Fin 367)) (op : WffState → WffState) : Prop :=
  ∀ (pl np : ℕ) (s : WffState),
    evalList367 L (wffStateToRegs pl np s) = wffStateToRegs pl np (op s)

theorem wffList367_append {L₁ L₂ : List (Fin 367)} {op₁ op₂ op : WffState → WffState}
    (h1 : WffList367 L₁ op₁) (h2 : WffList367 L₂ op₂)
    (heq : (fun s => op₂ (op₁ s)) = op := by rfl) :
    WffList367 (L₁ ++ L₂) op := by
  subst heq; intro pl np s
  rw [evalList367_append, h1, h2]

def L367_cons : List (Fin 367) := [111, 155, 143, 98, 143, 148]
def L367_304 : List (Fin 367) := [98, 144]
def L367_319 : List (Fin 367) := L367_304 ++ [48]
def L367_320 : List (Fin 367) := L367_304 ++ [96]
def L367_321 : List (Fin 367) := L367_319 ++ [96]
def L367_322 : List (Fin 367) := L367_320 ++ [96]
def L367_392 : List (Fin 367) := L367_321 ++ L367_cons
def L367_329 : List (Fin 367) := L367_cons ++ L367_304 ++ L367_cons
def L367_327 : List (Fin 367) := L367_cons ++ L367_319 ++ L367_cons
def L367_390 : List (Fin 367) := L367_cons ++ L367_320 ++ L367_cons
def L367_325 : List (Fin 367) := L367_cons ++ L367_322 ++ L367_cons
def L367_331 : List (Fin 367) := L367_392 ++ L367_325 ++ L367_392
def L367_323 : List (Fin 367) := L367_392 ++ L367_390 ++ L367_392
def L367_298 : List (Fin 367) := L367_304 ++ [102]
def L367_300 : List (Fin 367) := L367_304 ++ [125, 138]
def L367_302 : List (Fin 367) := L367_304 ++ [129, 140]
def L367_79 : List (Fin 367) := [74]
def L367_81 : List (Fin 367) := [76]
def L367_305 : List (Fin 367) := [97, 103]
def L367_55_58 : List (Fin 367) := [123, 136, 130, 140, 86]
def L367_58_61 : List (Fin 367) := [127, 138, 130, 140, 86]
def L367_97_101 : List (Fin 367) := [153, 126, 138, 87]

theorem wffList367_cons : WffList367 L367_cons rpnCons := by
  intro pl np s
  simp [L367_cons, evalList367, evalOp367, regUnpairGen, regPairOp, wffStateToRegs, rpnCons,
    unpairLoop_zero_zero, pairLoop_eq_cantorPair]

theorem wffList367_304 : WffList367 L367_304 (rpnVk 0) := by
  intro pl np s
  simp [L367_304, evalList367, evalOp367, regPairOp, wffStateToRegs, rpnVk, pairLoop_eq_cantorPair]

theorem wffList367_319 : WffList367 L367_319 (rpnVk 1) := by
  intro pl np s
  rw [L367_319, evalList367_append, wffList367_304]; rfl

theorem wffList367_320 : WffList367 L367_320 (rpnVk 2) := by
  intro pl np s
  rw [L367_320, evalList367_append, wffList367_304]; rfl

theorem wffList367_321 : WffList367 L367_321 (rpnVk 3) := by
  intro pl np s
  rw [L367_321, evalList367_append, wffList367_319]; rfl

theorem wffList367_322 : WffList367 L367_322 (rpnVk 4) := by
  intro pl np s
  rw [L367_322, evalList367_append, wffList367_320]; rfl

theorem wffList367_392 : WffList367 L367_392 rpnWn :=
  wffList367_append wffList367_321 wffList367_cons (by rfl)

theorem wffList367_329 : WffList367 L367_329 rpnWeq :=
  wffList367_append (wffList367_append wffList367_cons wffList367_304) wffList367_cons (by rfl)

theorem wffList367_327 : WffList367 L367_327 rpnWel :=
  wffList367_append (wffList367_append wffList367_cons wffList367_319) wffList367_cons (by rfl)

theorem wffList367_390 : WffList367 L367_390 rpnWim :=
  wffList367_append (wffList367_append wffList367_cons wffList367_320) wffList367_cons (by rfl)

theorem wffList367_325 : WffList367 L367_325 rpnWal :=
  wffList367_append (wffList367_append wffList367_cons wffList367_322) wffList367_cons (by rfl)

theorem wffList367_331 : WffList367 L367_331 rpnWex :=
  wffList367_append (wffList367_append wffList367_392 wffList367_325) wffList367_392 (by rfl)

theorem wffList367_323 : WffList367 L367_323 rpnWa :=
  wffList367_append (wffList367_append wffList367_392 wffList367_390) wffList367_392 (by rfl)

theorem wffList367_298 : WffList367 L367_298 rpnPar1 := by
  intro pl np s
  rw [L367_298, evalList367_append, wffList367_304]
  simp [evalList367, evalOp367, reg299Op, wffStateToRegs, rpnVk, rpnPar1]

theorem wffList367_300 : WffList367 L367_300 rpnPar2 := by
  intro pl np s
  rw [L367_300, evalList367_append, wffList367_304]
  simp [evalList367, evalOp367, wffStateToRegs, rpnVk, rpnPar2]

theorem wffList367_302 : WffList367 L367_302 rpnPar3 := by
  intro pl np s
  rw [L367_302, evalList367_append, wffList367_304]
  simp [evalList367, evalOp367, wffStateToRegs, rpnVk, rpnPar3]

theorem wffList367_79 : WffList367 L367_79 rpnCparam2 := by
  intro pl np s
  simp [L367_79, evalList367, evalOp367]

theorem wffList367_81 : WffList367 L367_81 rpnCparam3 := by
  intro pl np s
  simp [L367_81, evalList367, evalOp367]

theorem wffList367_305 : WffList367 L367_305 rpnSelect := by
  intro pl np s
  simp only [L367_305, evalList367, List.foldl, evalOp367, reg289Op_eval, regSelect1Op367,
    wffStateToRegs, rpnSelect, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.set_cons_zero, List.set_cons_succ]
  cases s.axiomcode <;> rfl

theorem wffList367_55_58 : WffList367 L367_55_58 rpnZf393B6aCheck1 := by
  intro pl np s
  simp only [L367_55_58, evalList367, List.foldl]
  change reg92Op (evalOp367 140 (evalOp367 130 (evalOp367 136 (evalOp367 123 (wffStateToRegs pl np s))))) =
    wffStateToRegs pl np (rpnZf393B6aCheck1 s)
  simp [evalOp367, reg92Op, wffStateToRegs, rpnZf393B6aCheck1]
  split_ifs <;> rfl

theorem wffList367_58_61 : WffList367 L367_58_61 rpnZf393B6aCheck2 := by
  intro pl np s
  simp only [L367_58_61, evalList367, List.foldl]
  change reg92Op (evalOp367 140 (evalOp367 130 (evalOp367 138 (evalOp367 127 (wffStateToRegs pl np s))))) =
    wffStateToRegs pl np (rpnZf393B6aCheck2 s)
  simp [evalOp367, reg92Op, wffStateToRegs, rpnZf393B6aCheck2]
  split_ifs <;> rfl

theorem wffList367_97_101 : WffList367 L367_97_101 rpnDetCheck := by
  intro pl np s
  simp only [L367_97_101, evalList367, List.foldl]
  change reg93Op (evalOp367 138 (evalOp367 126 (evalOp367 153 (wffStateToRegs pl np s)))) =
    wffStateToRegs pl np (rpnDetCheck s)
  simp [evalOp367, reg93Op, reg94Op, wffStateToRegs, rpnDetCheck]
  split_ifs <;> rfl
def L367_277 : List (Fin 367) := L367_319 ++ L367_320
theorem wffList367_277 : WffList367 L367_277 wffOp_277 := wffList367_append wffList367_319 wffList367_320
def L367_266 : List (Fin 367) := L367_298 ++ L367_325
theorem wffList367_266 : WffList367 L367_266 wffOp_266 := wffList367_append wffList367_298 wffList367_325
def L367_265 : List (Fin 367) := L367_319 ++ L367_266
theorem wffList367_265 : WffList367 L367_265 wffOp_265 := wffList367_append wffList367_319 wffList367_266
def L367_258 : List (Fin 367) := L367_329 ++ L367_390
theorem wffList367_258 : WffList367 L367_258 wffOp_258 := wffList367_append wffList367_329 wffList367_390
def L367_257 : List (Fin 367) := L367_319 ++ L367_258
theorem wffList367_257 : WffList367 L367_257 wffOp_257 := wffList367_append wffList367_319 wffList367_258
def L367_270 : List (Fin 367) := L367_325 ++ L367_331
theorem wffList367_270 : WffList367 L367_270 wffOp_270 := wffList367_append wffList367_325 wffList367_331
def L367_280 : List (Fin 367) := L367_319 ++ L367_327
theorem wffList367_280 : WffList367 L367_280 wffOp_280 := wffList367_append wffList367_319 wffList367_327
def L367_263 : List (Fin 367) := L367_320 ++ L367_280
theorem wffList367_263 : WffList367 L367_263 wffOp_263 := wffList367_append wffList367_320 wffList367_280
def L367_249 : List (Fin 367) := L367_320 ++ L367_263
theorem wffList367_249 : WffList367 L367_249 wffOp_249 := wffList367_append wffList367_320 wffList367_263
def L367_287 : List (Fin 367) := L367_304 ++ L367_327
theorem wffList367_287 : WffList367 L367_287 wffOp_287 := wffList367_append wffList367_304 wffList367_327
def L367_264 : List (Fin 367) := L367_321 ++ L367_287
theorem wffList367_264 : WffList367 L367_264 wffOp_264 := wffList367_append wffList367_321 wffList367_287
def L367_278 : List (Fin 367) := L367_323 ++ L367_331
theorem wffList367_278 : WffList367 L367_278 wffOp_278 := wffList367_append wffList367_323 wffList367_331
def L367_240 : List (Fin 367) := L367_265 ++ L367_278
theorem wffList367_240 : WffList367 L367_240 wffOp_240 := wffList367_append wffList367_265 wffList367_278
def L367_239 : List (Fin 367) := L367_264 ++ L367_240
theorem wffList367_239 : WffList367 L367_239 wffOp_239 := wffList367_append wffList367_264 wffList367_240
def L367_238 : List (Fin 367) := L367_321 ++ L367_239
theorem wffList367_238 : WffList367 L367_238 wffOp_238 := wffList367_append wffList367_321 wffList367_239
def L367_248 : List (Fin 367) := L367_263 ++ L367_390
theorem wffList367_248 : WffList367 L367_248 wffOp_248 := wffList367_append wffList367_263 wffList367_390
def L367_281 : List (Fin 367) := L367_390 ++ L367_305
theorem wffList367_281 : WffList367 L367_281 wffOp_281 := wffList367_append wffList367_390 wffList367_305
def L367_267 : List (Fin 367) := L367_281 ++ L367_319
theorem wffList367_267 : WffList367 L367_267 wffOp_267 := wffList367_append wffList367_281 wffList367_319
def L367_285 : List (Fin 367) := L367_320 ++ L367_321
theorem wffList367_285 : WffList367 L367_285 wffOp_285 := wffList367_append wffList367_320 wffList367_321
def L367_245 : List (Fin 367) := L367_267 ++ L367_285
theorem wffList367_245 : WffList367 L367_245 wffOp_245 := wffList367_append wffList367_267 wffList367_285
def L367_247 : List (Fin 367) := L367_327 ++ L367_264
theorem wffList367_247 : WffList367 L367_247 wffOp_247 := wffList367_append wffList367_327 wffList367_264
def L367_272 : List (Fin 367) := L367_390 ++ L367_325
theorem wffList367_272 : WffList367 L367_272 wffOp_272 := wffList367_append wffList367_390 wffList367_325
def L367_283 : List (Fin 367) := L367_305 ++ L367_298
theorem wffList367_283 : WffList367 L367_283 wffOp_283 := wffList367_append wffList367_305 wffList367_298
def L367_242 : List (Fin 367) := L367_270 ++ L367_283
theorem wffList367_242 : WffList367 L367_242 wffOp_242 := wffList367_append wffList367_270 wffList367_283
def L367_241 : List (Fin 367) := L367_248 ++ L367_242
theorem wffList367_241 : WffList367 L367_241 wffOp_241 := wffList367_append wffList367_248 wffList367_242
def L367_274 : List (Fin 367) := L367_390 ++ L367_298
theorem wffList367_274 : WffList367 L367_274 wffOp_274 := wffList367_append wffList367_390 wffList367_298
def L367_268 : List (Fin 367) := L367_390 ++ L367_281
theorem wffList367_268 : WffList367 L367_268 wffOp_268 := wffList367_append wffList367_390 wffList367_281
def L367_279 : List (Fin 367) := L367_298 ++ L367_300
theorem wffList367_279 : WffList367 L367_279 wffOp_279 := wffList367_append wffList367_298 wffList367_300
def L367_246 : List (Fin 367) := L367_268 ++ L367_279
theorem wffList367_246 : WffList367 L367_246 wffOp_246 := wffList367_append wffList367_268 wffList367_279
def L367_284 : List (Fin 367) := L367_298 ++ L367_302
theorem wffList367_284 : WffList367 L367_284 wffOp_284 := wffList367_append wffList367_298 wffList367_302
def L367_286 : List (Fin 367) := L367_329 ++ L367_284
theorem wffList367_286 : WffList367 L367_286 wffOp_286 := wffList367_append wffList367_329 wffList367_284
def L367_243 : List (Fin 367) := L367_246 ++ L367_286
theorem wffList367_243 : WffList367 L367_243 wffOp_243 := wffList367_append wffList367_246 wffList367_286
def L367_273 : List (Fin 367) := L367_300 ++ L367_302
theorem wffList367_273 : WffList367 L367_273 wffOp_273 := wffList367_append wffList367_300 wffList367_302
def L367_244 : List (Fin 367) := L367_327 ++ L367_246
theorem wffList367_244 : WffList367 L367_244 wffOp_244 := wffList367_append wffList367_327 wffList367_246
def L367_282 : List (Fin 367) := L367_302 ++ L367_298
theorem wffList367_282 : WffList367 L367_282 wffOp_282 := wffList367_append wffList367_302 wffList367_298
def L367_230 : List (Fin 367) := L367_329 ++ L367_282
theorem wffList367_230 : WffList367 L367_230 wffOp_230 := wffList367_append wffList367_329 wffList367_282
def L367_229 : List (Fin 367) := L367_244 ++ L367_230
theorem wffList367_229 : WffList367 L367_229 wffOp_229 := wffList367_append wffList367_244 wffList367_230
def L367_228 : List (Fin 367) := L367_273 ++ L367_229
theorem wffList367_228 : WffList367 L367_228 wffOp_228 := wffList367_append wffList367_273 wffList367_229
def L367_227 : List (Fin 367) := L367_327 ++ L367_228
theorem wffList367_227 : WffList367 L367_227 wffOp_227 := wffList367_append wffList367_327 wffList367_228
def L367_226 : List (Fin 367) := L367_243 ++ L367_227
theorem wffList367_226 : WffList367 L367_226 wffOp_226 := wffList367_append wffList367_243 wffList367_227
def L367_271 : List (Fin 367) := L367_325 ++ L367_390
theorem wffList367_271 : WffList367 L367_271 wffOp_271 := wffList367_append wffList367_325 wffList367_390
def L367_254 : List (Fin 367) := L367_279 ++ L367_327
theorem wffList367_254 : WffList367 L367_254 wffOp_254 := wffList367_append wffList367_279 wffList367_327
def L367_253 : List (Fin 367) := L367_283 ++ L367_273
theorem wffList367_253 : WffList367 L367_253 wffOp_253 := wffList367_append wffList367_283 wffList367_273
def L367_259 : List (Fin 367) := L367_284 ++ L367_325
theorem wffList367_259 : WffList367 L367_259 wffOp_259 := wffList367_append wffList367_284 wffList367_325
def L367_237 : List (Fin 367) := L367_283 ++ L367_279
theorem wffList367_237 : WffList367 L367_237 wffOp_237 := wffList367_append wffList367_283 wffList367_279
def L367_236 : List (Fin 367) := L367_271 ++ L367_237
theorem wffList367_236 : WffList367 L367_236 wffOp_236 := wffList367_append wffList367_271 wffList367_237
def L367_235 : List (Fin 367) := L367_259 ++ L367_236
theorem wffList367_235 : WffList367 L367_235 wffOp_235 := wffList367_append wffList367_259 wffList367_236
def L367_234 : List (Fin 367) := L367_300 ++ L367_235
theorem wffList367_234 : WffList367 L367_234 wffOp_234 := wffList367_append wffList367_300 wffList367_235
def L367_233 : List (Fin 367) := L367_325 ++ L367_234
theorem wffList367_233 : WffList367 L367_233 wffOp_233 := wffList367_append wffList367_325 wffList367_234
def L367_232 : List (Fin 367) := L367_325 ++ L367_233
theorem wffList367_232 : WffList367 L367_232 wffOp_232 := wffList367_append wffList367_325 wffList367_233
def L367_231 : List (Fin 367) := L367_253 ++ L367_232
theorem wffList367_231 : WffList367 L367_231 wffOp_231 := wffList367_append wffList367_253 wffList367_232
def L367_275 : List (Fin 367) := L367_320 ++ L367_304
theorem wffList367_275 : WffList367 L367_275 wffOp_275 := wffList367_append wffList367_320 wffList367_304
def L367_252 : List (Fin 367) := L367_323 ++ L367_325
theorem wffList367_252 : WffList367 L367_252 wffOp_252 := wffList367_append wffList367_323 wffList367_325
def L367_251 : List (Fin 367) := L367_390 ++ L367_252
theorem wffList367_251 : WffList367 L367_251 wffOp_251 := wffList367_append wffList367_390 wffList367_252
def L367_250 : List (Fin 367) := L367_327 ++ L367_251
theorem wffList367_250 : WffList367 L367_250 wffOp_250 := wffList367_append wffList367_327 wffList367_251
def L367_276 : List (Fin 367) := L367_305 ++ L367_81
theorem wffList367_276 : WffList367 L367_276 wffOp_276 := wffList367_append wffList367_305 wffList367_81
def L367_260 : List (Fin 367) := L367_304 ++ L367_280
theorem wffList367_260 : WffList367 L367_260 wffOp_260 := wffList367_append wffList367_304 wffList367_280
def L367_262 : List (Fin 367) := L367_304 ++ L367_329
theorem wffList367_262 : WffList367 L367_262 wffOp_262 := wffList367_append wffList367_304 wffList367_329
def L367_261 : List (Fin 367) := L367_319 ++ L367_262
theorem wffList367_261 : WffList367 L367_261 wffOp_261 := wffList367_append wffList367_319 wffList367_262
def L367_13_21 : List (Fin 367) := L367_304 ++ L367_321 ++ L367_277 ++ L367_265 ++ L367_320 ++ L367_257 ++ L367_270 ++ L367_325
theorem wffList367_13_21 : WffList367 L367_13_21 wffSpineOp_13_21 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_304) wffList367_321) wffList367_277) wffList367_265) wffList367_320) wffList367_257) wffList367_270) wffList367_325
def L367_21_29 : List (Fin 367) := L367_319 ++ L367_249 ++ L367_238 ++ L367_390 ++ L367_238 ++ L367_248 ++ L367_323 ++ L367_270
theorem wffList367_21_29 : WffList367 L367_21_29 wffSpineOp_21_29 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_319) wffList367_249) wffList367_238) wffList367_390) wffList367_238) wffList367_248) wffList367_323) wffList367_270
def L367_29_37 : List (Fin 367) := L367_245 ++ L367_321 ++ L367_320 ++ L367_247 ++ L367_272 ++ L367_241 ++ L367_392 ++ L367_298
theorem wffList367_29_37 : WffList367 L367_29_37 wffSpineOp_29_37 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_245) wffList367_321) wffList367_320) wffList367_247) wffList367_272) wffList367_241) wffList367_392) wffList367_298
def L367_37_45 : List (Fin 367) := L367_274 ++ L367_245 ++ L367_285 ++ L367_247 ++ L367_278 ++ L367_241 ++ L367_298 ++ L367_392
theorem wffList367_37_45 : WffList367 L367_37_45 wffSpineOp_37_45 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_274) wffList367_245) wffList367_285) wffList367_247) wffList367_278) wffList367_241) wffList367_298) wffList367_392
def L367_45_55 : List (Fin 367) := L367_300 ++ L367_226 ++ L367_300 ++ L367_329 ++ L367_271 ++ L367_254 ++ L367_302 ++ L367_254 ++ L367_271 ++ L367_323
theorem wffList367_45_55 : WffList367 L367_45_55 wffSpineOp_45_55 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_300) wffList367_226) wffList367_300) wffList367_329) wffList367_271) wffList367_254) wffList367_302) wffList367_254) wffList367_271) wffList367_323
def L367_55_65 : List (Fin 367) := L367_55_58 ++ L367_58_61 ++ L367_231 ++ L367_329 ++ L367_331 ++ L367_253
theorem wffList367_55_65 : WffList367 L367_55_65 wffSpineOp_55_65 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_55_58) wffList367_58_61) wffList367_231) wffList367_329) wffList367_331) wffList367_253
def L367_65_73 : List (Fin 367) := L367_272 ++ L367_279 ++ L367_325 ++ L367_259 ++ L367_243 ++ L367_329 ++ L367_273 ++ L367_329
theorem wffList367_65_73 : WffList367 L367_65_73 wffSpineOp_65_73 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_272) wffList367_279) wffList367_325) wffList367_259) wffList367_243) wffList367_329) wffList367_273) wffList367_329
def L367_73_81 : List (Fin 367) := L367_226 ++ L367_327 ++ L367_302 ++ L367_300 ++ L367_244 ++ L367_390 ++ L367_273 ++ L367_274
theorem wffList367_73_81 : WffList367 L367_73_81 wffSpineOp_73_81 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_226) wffList367_327) wffList367_302) wffList367_300) wffList367_244) wffList367_390) wffList367_273) wffList367_274
def L367_81_89 : List (Fin 367) := L367_302 ++ L367_390 ++ L367_268 ++ L367_320 ++ L367_275 ++ L367_327 ++ L367_248 ++ L367_263
theorem wffList367_81_89 : WffList367 L367_81_89 wffSpineOp_81_89 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_302) wffList367_390) wffList367_268) wffList367_320) wffList367_275) wffList367_327) wffList367_248) wffList367_263
def L367_89_97 : List (Fin 367) := L367_275 ++ L367_250 ++ L367_304 ++ L367_257 ++ L367_276 ++ L367_79 ++ L367_282 ++ L367_390
theorem wffList367_89_97 : WffList367 L367_89_97 wffSpineOp_89_97 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_275) wffList367_250) wffList367_304) wffList367_257) wffList367_276) wffList367_79) wffList367_282) wffList367_390
def L367_97_106 : List (Fin 367) := L367_97_101 ++ L367_276 ++ L367_259 ++ L367_231 ++ L367_270 ++ L367_300
theorem wffList367_97_106 : WffList367 L367_97_106 wffSpineOp_97_106 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_97_101) wffList367_276) wffList367_259) wffList367_231) wffList367_270) wffList367_300
def L367_106_114 : List (Fin 367) := L367_267 ++ L367_260 ++ L367_304 ++ L367_260 ++ L367_249 ++ L367_319 ++ L367_277 ++ L367_327
theorem wffList367_106_114 : WffList367 L367_106_114 wffSpineOp_106_114 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_267) wffList367_260) wffList367_304) wffList367_260) wffList367_249) wffList367_319) wffList367_277) wffList367_327
def L367_114_123 : List (Fin 367) := L367_261 ++ L367_390 ++ L367_261 ++ L367_277 ++ L367_250 ++ L367_278 ++ L367_272 ++ L367_278 ++ L367_305
theorem wffList367_114_123 : WffList367 L367_114_123 wffSpineOp_114_123 :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_261) wffList367_390) wffList367_261) wffList367_277) wffList367_250) wffList367_278) wffList367_272) wffList367_278) wffList367_305

def L367_13_123 : List (Fin 367) := L367_13_21 ++ L367_21_29 ++ L367_29_37 ++ L367_37_45 ++ L367_45_55 ++ L367_55_65 ++ L367_65_73 ++ L367_73_81 ++ L367_81_89 ++ L367_89_97 ++ L367_97_106 ++ L367_106_114 ++ L367_114_123

theorem wffList367_13_123 : WffList367 L367_13_123 rpnZf393AllClausesOp :=
  wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_append (wffList367_13_21) wffList367_21_29) wffList367_29_37) wffList367_37_45) wffList367_45_55) wffList367_55_65) wffList367_65_73) wffList367_73_81) wffList367_81_89) wffList367_89_97) wffList367_97_106) wffList367_106_114) wffList367_114_123

set_option maxHeartbeats 0 in
-- Equality between the 2,890-leaf flattened call tree and the decomposed header + spine list.
theorem tree367_flat_eq :
    tree367.flat.dropLast = header367 ++ L367_13_123 := by
  decide

theorem header367_eval_aux (pl np top stk ac0 p1_0 p2_0 p3_0 : ℕ) :
    let prooflist₁ := if pl = 0 then np else pl - 1
    let nextproof' := if pl = 0 then np + 1 else np
    let u1 := cantorUnpair prooflist₁
    let ac := u1.1
    let u2 := cantorUnpair u1.2
    let p1 := u2.1
    let u3 := cantorUnpair u2.2
    let p2 := u3.1
    let u4 := cantorUnpair u3.2
    let p3 := u4.1
    let prooflist' := u4.2
    evalList367 header367 [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0, 0] =
      wffStateToRegs prooflist' nextproof' ⟨top, stk, ac, p1, p2, p3⟩ := by
  intro prooflist₁ nextproof' u1 ac u2 p1 u3 p2 u4 p3 prooflist'
  have hhead : evalList367 [88, 118, 121] [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0, 0] =
      [prooflist₁, nextproof', top, stk, 0, 0, p2_0, p3_0, 0, 0, 0] := by
    by_cases hpl : pl = 0 <;>
      simp [evalList367, evalOp367, reg95Op, reg97Op, prooflist₁, nextproof', hpl]
  have hsplit : header367 = [88, 118, 121] ++ [110, 146, 132, 110, 146, 136, 110, 146, 75, 110, 146, 77] := rfl
  rw [hsplit, evalList367_append, hhead]
  simp [evalList367, evalOp367, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs,
    u1, ac, u2, p1, u3, p2, u4, p3, prooflist']

theorem header367_eval {regs : List ℕ} (hInv : RegsInv regs) :
    let prooflist₁ := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
    let nextproof' := if regs.getD 0 0 = 0 then regs.getD 1 0 + 1 else regs.getD 1 0
    let u1 := cantorUnpair prooflist₁
    let ac := u1.1
    let u2 := cantorUnpair u1.2
    let p1 := u2.1
    let u3 := cantorUnpair u2.2
    let p2 := u3.1
    let u4 := cantorUnpair u3.2
    let p3 := u4.1
    let prooflist' := u4.2
    evalList367 header367 regs =
      wffStateToRegs prooflist' nextproof' ⟨regs.getD 2 0, regs.getD 3 0, ac, p1, p2, p3⟩ := by
  intro prooflist₁ nextproof' u1 ac u2 p1 u3 p2 u4 p3 prooflist'
  conv_lhs => rw [regs_eq_of_regsInv hInv]
  exact header367_eval_aux _ _ _ _ _ _ _ _

theorem spine_body_eval_367 (regs : List ℕ) (hInv : RegsInv regs) :
    ∃ s ≥ 1, ∃ regs' : List ℕ,
      zf367LogNSteps s ⟨[], regs⟩ = some ⟨List.replicate 3 1, regs'⟩ ∧
      RegsInv regs' ∧
      regsToMainCfg regs' = zf393MainNext (regsToMainCfg regs) := by
  obtain ⟨s, hsteps, _⟩ := BTree367.eval_rightmost tree367 tree367_rightmostOk [] rfl regs hInv.1
  rw [tree367_rightDepth, tree367_flat_eq] at hsteps
  have htrim3 : trimZeros ([] ++ List.replicate 3 (1 : Fin 2)) = List.replicate 3 1 := rfl
  rw [htrim3] at hsteps
  have hs_pos : 1 ≤ s := by
    cases s with
    | zero => simp [zf367LogNSteps, trimZeros, Zf393.dropLeadingZeros] at hsteps
    | succ s' => omega
  rw [evalList367_append, header367_eval hInv, wffList367_13_123] at hsteps
  refine ⟨s, hs_pos, _, hsteps, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  let pl1 := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
  let ac := (cantorUnpair pl1).1
  let u2 := cantorUnpair (cantorUnpair pl1).2
  let p1 := u2.1
  let u3 := cantorUnpair u2.2
  let p2 := u3.1
  let p3 := (cantorUnpair u3.2).1
  have h := rpnZf393AllClauses_eq_zf393ClauseDispatch (regs.getD 2 0) (regs.getD 3 0) ac p1 p2 p3
  dsimp only [rpnZf393AllClauses] at h
  rw [Prod.mk.injEq] at h
  have hcfg : ∀ pl np st,
      regsToMainCfg (wffStateToRegs pl np st) = ⟨pl, np, st.topwff, st.wffstack⟩ :=
    fun _ _ _ => rfl
  rw [hcfg, h.1, h.2]
  rfl

/-! ### 5.4 Halt Check (`main().123` at `List.replicate 3 1`) & Equivalence with `Zf393RegHalts` -/

theorem walkReach367_main123 : walkReach367 366 (List.replicate 3 1) = some 92 := by decide
theorem walkReach367_main124 : walkReach367 366 (List.replicate 4 1) = some 93 := by decide

theorem evalStack367_main123 :
    evalStack367 (List.replicate 3 1) = .decnz 2 (List.replicate 4 1) [] := by
  have h := evalStack367_leaf0 walkReach367_main123 (by decide) rfl (by decide)
  rw [retStack_replicate_one] at h
  simpa [isLeafInc367, logLeafReg367, List.replicate_succ'] using h

theorem evalStack367_main124 :
    evalStack367 (List.replicate 4 1) =
      .decnz 2 (List.replicate 4 1 ++ [0] ++ [1]) (List.replicate 5 1) := by
  have h94 : walkReach367 366 (List.replicate 4 1 ++ [0]) = some 94 :=
    walkReach367_snoc walkReach367_main124 (by decide) rfl
  have h := evalStack367_leaf0 h94 (by decide) rfl (by decide)
  rw [← evalStack367_trimZeros (List.replicate 4 1 ++ [0]), trimZeros_append_zero,
    trimZeros_replicate_one, retStack_append_zero] at h
  simpa [isLeafInc367, logLeafReg367, List.replicate_succ'] using h

theorem evalStack367_main125 : evalStack367 (List.replicate 5 1) = .halt := by decide

theorem evalStack367_95_break :
    evalStack367 (List.replicate 4 1 ++ [0] ++ [1] ++ [1]) = .jump [] := by
  have h94 : walkReach367 366 (List.replicate 4 1 ++ [0]) = some 94 :=
    walkReach367_snoc walkReach367_main124 (by decide) rfl
  have h95 : walkReach367 366 (List.replicate 4 1 ++ [0] ++ [1]) = some 95 :=
    walkReach367_snoc h94 (by decide) rfl
  have hev := evalStack367_break1 (k := 1) (by decide) h95 (by decide) rfl
  have hpop : (popBreakRev 1 (List.replicate 4 (1 : Fin 2) ++ [0] ++ [1]).reverse).reverse = [] := by decide
  rw [hev, hpop]

theorem halt_check_eval_367 (regs : List ℕ) (hlen : regs.length = 11) :
    (regs.getD 2 0 = 1 →
      ∃ s ch, zf367LogNSteps s ⟨List.replicate 3 1, regs⟩ = some ch ∧ zf367LogStep ch = none) ∧
    (regs.getD 2 0 ≠ 1 →
      ∃ s ≥ 1, zf367LogNSteps s ⟨List.replicate 3 1, regs⟩ = some ⟨[], regs⟩) := by
  constructor
  · intro h1
    have hstep1 := zf367LogStep_of_decnz_succ evalStack367_main123 h1
    have hz : (regs.set 2 0).getD 2 0 = 0 := getD_set_self regs 2 0 (by omega)
    have hstep2 := zf367LogStep_of_decnz_zero evalStack367_main124 hz
    have hhalt : zf367LogStep ⟨List.replicate 5 1, regs.set 2 0⟩ = none := by
      unfold zf367LogStep; dsimp only; rw [evalStack367_main125]
    exact ⟨2, ⟨List.replicate 5 1, regs.set 2 0⟩,
      step_zf367LogNSteps hstep1 (zf367LogStep_one hstep2), hhalt⟩
  · intro hne1
    rcases hv : regs.getD 2 0 with _ | _ | v
    · exact ⟨1, le_refl 1, zf367LogStep_one (zf367LogStep_of_decnz_zero evalStack367_main123 hv)⟩
    · exact absurd hv hne1
    · have hstep1 := zf367LogStep_of_decnz_succ evalStack367_main123 hv
      have hv1 : (regs.set 2 (v + 1)).getD 2 0 = v + 1 := getD_set_self regs 2 (v + 1) (by omega)
      have hstep2 := zf367LogStep_of_decnz_succ evalStack367_main124 hv1
      rw [List.set_set] at hstep2
      have h94 : walkReach367 366 (List.replicate 4 1 ++ [0]) = some 94 :=
        walkReach367_snoc walkReach367_main124 (by decide) rfl
      have h95 : walkReach367 366 (List.replicate 4 1 ++ [0] ++ [1]) = some 95 :=
        walkReach367_snoc h94 (by decide) rfl
      have h96 : walkReach367 366 (List.replicate 4 1 ++ [0] ++ [1] ++ [0]) = some 96 :=
        walkReach367_snoc h95 (by decide) rfl
      obtain ⟨s₃, hs₃, hsteps3, _⟩ := subEval367_96 (List.replicate 4 1 ++ [0] ++ [1] ++ [0]) h96
        (regs.set 2 v) (by simp [hlen])
      rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps3
      dsimp only at hsteps3
      rw [getD_set_self regs 2 v (by omega), List.set_set, set_eq_self_of_getD_eq hv] at hsteps3
      have hstep4 := zf367LogStep_of_jump (regs := regs) evalStack367_95_break
      exact ⟨s₃ + 3, by omega, step_zf367LogNSteps hstep1
        (step_zf367LogNSteps hstep2 (zf367LogNSteps_bind_eq hsteps3 (zf367LogStep_one hstep4)))⟩

theorem main_iter_sim_367 {regs : List ℕ} (hInv : RegsInv regs) :
    match zf393MainStep (regsToMainCfg regs) with
    | none =>
      ∃ s ch, zf367LogNSteps s ⟨[], regs⟩ = some ch ∧ zf367LogStep ch = none
    | some c' =>
      ∃ s ≥ 1, ∃ regs' : List ℕ,
        zf367LogNSteps s ⟨[], regs⟩ = some ⟨[], regs'⟩ ∧
        RegsInv regs' ∧
        regsToMainCfg regs' = c' := by
  obtain ⟨s₁, hs₁, regs', hsteps₁, hInv', hnext⟩ := spine_body_eval_367 regs hInv
  have htop_eq : (zf393MainNext (regsToMainCfg regs)).topwff = regs'.getD 2 0 := by
    rw [← hnext]; rfl
  have hhalt := halt_check_eval_367 regs' hInv'.1
  unfold zf393MainStep
  by_cases h1 : (zf393MainNext (regsToMainCfg regs)).topwff = 1
  · simp only [h1, ↓reduceIte]
    rw [htop_eq] at h1
    obtain ⟨s₂, ch, hsteps₂, hnone⟩ := hhalt.1 h1
    exact ⟨s₁ + s₂, ch, zf367LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩
  · simp only [h1, ↓reduceIte]
    rw [htop_eq] at h1
    obtain ⟨s₂, hs₂, hsteps₂⟩ := hhalt.2 h1
    exact ⟨s₁ + s₂, by omega, regs', zf367LogNSteps_bind_eq hsteps₁ hsteps₂, hInv', hnext⟩

theorem zf393MainNSteps_sim_367 :
    ∀ (n : ℕ) {regs : List ℕ} {c_end : ZfMainCfg},
      RegsInv regs →
      zf393MainNSteps n (regsToMainCfg regs) = some c_end →
      ∃ s regs_end,
        zf367LogNSteps s ⟨[], regs⟩ = some ⟨[], regs_end⟩ ∧
        RegsInv regs_end ∧
        regsToMainCfg regs_end = c_end := by
  intro n; induction n with
  | zero =>
    intro regs c_end hInv hn; injection hn with hn'; subst hn'
    exact ⟨0, regs, rfl, hInv, rfl⟩
  | succ n ih =>
    intro regs c_end hInv hn
    unfold zf393MainNSteps at hn
    have hiter := main_iter_sim_367 hInv
    rcases hs : zf393MainStep (regsToMainCfg regs) with _ | c₁
    · rw [hs] at hn; cases hn
    · rw [hs] at hiter; rw [hs, Option.bind_some] at hn
      obtain ⟨s₁, _, regs₁, hsteps₁, hInv₁, hc₁⟩ := hiter
      rw [← hc₁] at hn
      obtain ⟨s₂, regs_end, hsteps₂, hInv_end, hc_end⟩ := ih hInv₁ hn
      exact ⟨s₁ + s₂, regs_end, zf367LogNSteps_bind_eq hsteps₁ hsteps₂, hInv_end, hc_end⟩

theorem zf393MainHalts_of_zf367LogNSteps_halt :
    ∀ (N : ℕ) {regs : List ℕ} {ch : ZfLogCfg},
      RegsInv regs →
      zf367LogNSteps N ⟨[], regs⟩ = some ch →
      zf367LogStep ch = none →
      ∃ n cm, zf393MainNSteps n (regsToMainCfg regs) = some cm ∧ zf393MainStep cm = none := by
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro regs ch hInv hN hnone
    have hiter := main_iter_sim_367 hInv
    rcases hs : zf393MainStep (regsToMainCfg regs) with _ | c'
    · exact ⟨0, regsToMainCfg regs, rfl, hs⟩
    · rw [hs] at hiter
      obtain ⟨s, hs_pos, regs', hsteps, hInv', hc'⟩ := hiter
      have hle : s ≤ N := by
        by_contra hlt
        have hgt : 1 ≤ s - N := by omega
        have hsplit : s = N + (s - N) := by omega
        rw [hsplit, zf367LogNSteps_add, hN, Option.bind_some,
          zf367LogNSteps_of_halt hnone hgt] at hsteps
        cases hsteps
      have hsplit : N = s + (N - s) := by omega
      rw [hsplit, zf367LogNSteps_add, hsteps, Option.bind_some] at hN
      obtain ⟨n, cm, hn, hcm_none⟩ := ih (N - s) (by omega) hInv' hN hnone
      rw [hc'] at hn
      exact ⟨n + 1, cm, by simp [zf393MainNSteps, hs, hn], hcm_none⟩

theorem zf367RegHalts_iff_zf393MainHalts :
    Zf367RegHalts ↔ Zf393MainHalts := by
  rw [zf367RegHalts_iff_zf367LogHalts]
  have hInit_cfg : regsToMainCfg zfLogInit.regs = zfMainInit := rfl
  constructor
  · rintro ⟨N, ch, hN, hnone⟩
    obtain ⟨n, cm, hn, hcm_none⟩ := zf393MainHalts_of_zf367LogNSteps_halt N regsInv_init hN hnone
    rw [hInit_cfg] at hn
    exact ⟨n, cm, hn, hcm_none⟩
  · rintro ⟨n, cm, hn, hcm_none⟩
    rw [← hInit_cfg] at hn
    obtain ⟨s₁, regs_end, hsteps₁, hInv_end, hc_end⟩ := zf393MainNSteps_sim_367 n regsInv_init hn
    have hiter := main_iter_sim_367 hInv_end
    rw [hc_end, hcm_none] at hiter
    obtain ⟨s₂, ch, hsteps₂, hnone⟩ := hiter
    exact ⟨s₁ + s₂, ch, zf367LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩

theorem zf367RegHalts_iff_zf393RegHalts :
    Zf367RegHalts ↔ Zf393RegHalts :=
  zf367RegHalts_iff_zf393MainHalts.trans zf393RegHalts_iff_zf393MainHalts.symm

theorem zf367_halts_from_root20_iff_zf393RegHalts {pre : List ℕ} [Fact (pre ≠ [])] :
    (eval (step zf367) ⟨366, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf393RegHalts :=
  (zf367_halts_from_root20_iff_zf367RegHalts (pre := pre)).trans zf367RegHalts_iff_zf393RegHalts

end ConjectureMachines.Zf367
