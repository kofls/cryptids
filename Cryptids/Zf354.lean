/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry
public import Cryptids.Semantics.Zf393.Program

/-!
# Intermediate 354-State ZF Machine (`Cryptids.Zf354`)

`zf354` is obtained from Wade's 393-state machine `zf393` by ten register-level algebraic
reductions plus SLP call-tree compression:
1. All eight reductions from `Zf361` (six from `Zf367`, `B6a` operand swap, tail `GEN`/`DET`
   with 4-state `cparam_ge1`).
2. Moving `UNI`, `B3`, `B8b_dup`, `B6a` right before `GEN`/`DET` so `param2`/`param3` are dead
   after `B6a`, eliminating register `scratch3` (`11 -> 10` registers, `-5` states) and
   dropping 2 leaves from `DET`.
3. Eliminating `if_eq().n_097.2` (`-1` state, leaving dirty `param2` cleared by `cparam(param2).1`
   in `B6a` Check 2, `DET`, and `header`).
4. Compressing the unified `A_set` binary DAG (`2,884` leaves) to `209` states with
   `max_z_walked = 8` (8-state `4.dispatch`).

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf354`
started at `main().0` (`State 353`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts (via `ZFInconsistent`).
-/

@[expose] public section

namespace ConjectureMachines.Zf354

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

/-! ## 1. Definition of `zf354` and Single-Step Lemmas -/
def zf354Trans_0 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 8 then
    if q.val < 4 then
      if q.val < 2 then
        if q.val < 1 then
          if a == 0 then none else none
        else
          if a == 0 then none else none
      else
        if q.val < 3 then
          if a == 0 then none else none
        else
          if a == 0 then none else none
    else
      if q.val < 6 then
        if q.val < 5 then
          if a == 0 then none else none
        else
          if a == 0 then some (1, .right, 6) else some (1, .left, 10)
      else
        if q.val < 7 then
          if a == 0 then some (0, .right, 6) else some (0, .right, 7)
        else
          if a == 0 then some (1, .right, 8) else some (1, .right, 7)
  else
    if q.val < 12 then
      if q.val < 10 then
        if q.val < 9 then
          if a == 0 then some (0, .right, 9) else some (0, .right, 7)
        else
          if a == 0 then some (0, .left, 5) else some (1, .right, 9)
      else
        if q.val < 11 then
          if a == 0 then some (0, .left, 26) else some (1, .right, 11)
        else
          if a == 0 then some (1, .right, 12) else some (0, .right, 11)
    else
      if q.val < 14 then
        if q.val < 13 then
          if a == 0 then some (0, .left, 17) else some (1, .right, 9)
        else
          if a == 0 then some (1, .right, 14) else none
      else
        if q.val < 15 then
          if a == 0 then some (0, .right, 14) else some (1, .right, 15)
        else
          if a == 0 then some (0, .right, 16) else some (1, .right, 15)

def zf354Trans_1 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 24 then
    if q.val < 20 then
      if q.val < 18 then
        if q.val < 17 then
          if a == 0 then some (1, .left, 23) else some (1, .right, 15)
        else
          if a == 0 then some (1, .right, 18) else some (0, .left, 23)
      else
        if q.val < 19 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 19)
        else
          if a == 0 then some (0, .right, 20) else some (1, .right, 19)
    else
      if q.val < 22 then
        if q.val < 21 then
          if a == 0 then some (0, .left, 21) else some (1, .right, 19)
        else
          if a == 0 then some (1, .left, 22) else some (0, .left, 23)
      else
        if q.val < 23 then
          if a == 0 then some (0, .right, 21) else some (1, .left, 22)
        else
          if a == 0 then some (0, .left, 24) else some (1, .left, 23)
  else
    if q.val < 28 then
      if q.val < 26 then
        if q.val < 25 then
          if a == 0 then some (0, .left, 25) else some (1, .left, 23)
        else
          if a == 0 then some (0, .left, 25) else some (0, .left, 58)
      else
        if q.val < 27 then
          if a == 0 then some (0, .left, 27) else some (1, .left, 26)
        else
          if a == 0 then some (0, .left, 28) else some (1, .left, 26)
    else
      if q.val < 30 then
        if q.val < 29 then
          if a == 0 then some (0, .left, 28) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 47)
      else
        if q.val < 31 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 39)

def zf354Trans_2 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 40)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 29)
      else
        if q.val < 35 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 30)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 33)
    else
      if q.val < 38 then
        if q.val < 37 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 34)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 35)
      else
        if q.val < 39 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 36)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 5)
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 13)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 37)
      else
        if q.val < 43 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 38)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 41)
    else
      if q.val < 46 then
        if q.val < 45 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 31)
      else
        if q.val < 47 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 45)

def zf354Trans_3 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 46)
        else
          if a == 0 then some (0, .left, 50) else some (1, .left, 60)
      else
        if q.val < 51 then
          if a == 0 then some (0, .left, 51) else some (1, .left, 60)
        else
          if a == 0 then some (0, .left, 52) else some (1, .left, 60)
    else
      if q.val < 54 then
        if q.val < 53 then
          if a == 0 then some (0, .left, 53) else some (1, .left, 60)
        else
          if a == 0 then some (0, .left, 54) else some (1, .left, 60)
      else
        if q.val < 55 then
          if a == 0 then some (0, .left, 55) else some (1, .left, 60)
        else
          if a == 0 then some (0, .left, 56) else some (1, .left, 60)
  else
    if q.val < 60 then
      if q.val < 58 then
        if q.val < 57 then
          if a == 0 then some (0, .right, 57) else some (1, .left, 60)
        else
          if a == 0 then some (0, .right, 57) else some (1, .right, 353)
      else
        if q.val < 59 then
          if a == 0 then some (1, .left, 60) else some (0, .left, 58)
        else
          if a == 0 then some (0, .left, 58) else some (0, .left, 59)
    else
      if q.val < 62 then
        if q.val < 61 then
          if a == 0 then some (0, .left, 49) else some (1, .left, 60)
        else
          if a == 0 then some (0, .left, 61) else some (0, .left, 60)
      else
        if q.val < 63 then
          if a == 0 then some (0, .left, 62) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 42) else some (0, .left, 62)

def zf354Trans_4 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if a == 0 then some (0, .right, 65) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 66)
      else
        if q.val < 67 then
          if a == 0 then some (0, .right, 67) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 30) else some (1, .right, 90)
    else
      if q.val < 70 then
        if q.val < 69 then
          if a == 0 then some (0, .right, 64) else some (1, .right, 69)
        else
          if a == 0 then some (0, .right, 116) else some (1, .right, 128)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 64) else some (1, .right, 71)
        else
          if a == 0 then some (0, .right, 118) else some (1, .right, 130)
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 133)
        else
          if a == 0 then some (0, .right, 74) else some (1, .right, 78)
      else
        if q.val < 75 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 75)
        else
          if a == 0 then some (0, .right, 76) else some (1, .right, 77)
    else
      if q.val < 78 then
        if q.val < 77 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 36)
      else
        if q.val < 79 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 73) else some (1, .right, 139)

def zf354Trans_5 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          if a == 0 then some (0, .right, 73) else some (1, .right, 95)
        else
          if a == 0 then some (0, .right, 82) else some (1, .right, 83)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 39) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 84)
    else
      if q.val < 86 then
        if q.val < 85 then
          if a == 0 then some (0, .right, 124) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 86)
      else
        if q.val < 87 then
          if a == 0 then some (0, .right, 87) else none
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 88)
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          if a == 0 then some (0, .right, 89) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 46)
      else
        if q.val < 91 then
          if a == 0 then some (0, .right, 104) else some (1, .right, 138)
        else
          if a == 0 then some (0, .right, 140) else some (1, .right, 92)
    else
      if q.val < 94 then
        if q.val < 93 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 93)
        else
          if a == 0 then some (0, .right, 94) else some (0, .left, 62)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 143)
        else
          if a == 0 then some (0, .right, 114) else some (1, .right, 126)

def zf354Trans_6 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          if a == 0 then some (0, .right, 97) else some (1, .right, 72)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 98)
      else
        if q.val < 99 then
          if a == 0 then some (0, .right, 121) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 43) else some (0, .left, 62)
    else
      if q.val < 102 then
        if q.val < 101 then
          if a == 0 then some (0, .right, 101) else some (1, .right, 102)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 99)
      else
        if q.val < 103 then
          if a == 0 then some (0, .right, 132) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 39) else some (1, .right, 100)
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 44) else some (0, .left, 61)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 48) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 46) else some (0, .left, 61)
    else
      if q.val < 110 then
        if q.val < 109 then
          if a == 0 then some (0, .right, 46) else some (1, .right, 63)
        else
          if a == 0 then some (0, .right, 44) else some (1, .right, 63)
      else
        if q.val < 111 then
          if a == 0 then some (0, .right, 29) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 31) else some (1, .right, 112)

def zf354Trans_7 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          if a == 0 then some (0, .right, 40) else some (1, .right, 63)
        else
          if a == 0 then some (0, .right, 33) else some (0, .left, 60)
      else
        if q.val < 115 then
          if a == 0 then some (0, .right, 33) else some (1, .right, 108)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 109)
    else
      if q.val < 118 then
        if q.val < 117 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 35) else some (1, .right, 108)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 37) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 37) else some (1, .right, 108)
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 109)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 60)
      else
        if q.val < 123 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 123)
        else
          if a == 0 then some (0, .right, 30) else some (0, .left, 61)
    else
      if q.val < 126 then
        if q.val < 125 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 32) else some (0, .left, 61)
      else
        if q.val < 127 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 61)

def zf354Trans_8 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 129)
        else
          if a == 0 then some (0, .right, 36) else some (0, .left, 61)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 38) else some (0, .left, 61)
    else
      if q.val < 134 then
        if q.val < 133 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 105)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 107)
      else
        if q.val < 135 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 106)
        else
          if a == 0 then some (0, .right, 43) else some (0, .left, 60)
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 137)
        else
          if a == 0 then some (0, .right, 40) else some (0, .left, 61)
      else
        if q.val < 139 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 106)
        else
          if a == 0 then some (0, .right, 45) else some (0, .left, 60)
    else
      if q.val < 142 then
        if q.val < 141 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 141)
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 63)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 105)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 107)

def zf354Trans_9 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 106)
        else
          if a == 0 then some (0, .right, 81) else some (1, .right, 110)
      else
        if q.val < 147 then
          if a == 0 then some (0, .right, 103) else some (1, .right, 136)
        else
          if a == 0 then some (0, .right, 113) else some (1, .right, 146)
    else
      if q.val < 150 then
        if q.val < 149 then
          if a == 0 then some (0, .right, 122) else some (1, .right, 146)
        else
          if a == 0 then some (0, .right, 126) else some (1, .right, 146)
      else
        if q.val < 151 then
          if a == 0 then some (0, .right, 149) else some (1, .right, 69)
        else
          if a == 0 then some (0, .right, 146) else some (1, .right, 71)
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          if a == 0 then some (0, .right, 150) else some (1, .right, 151)
        else
          if a == 0 then some (0, .right, 91) else some (1, .right, 134)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 46)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 154)
    else
      if q.val < 158 then
        if q.val < 157 then
          if a == 0 then some (0, .right, 89) else some (1, .right, 154)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 156)
      else
        if q.val < 159 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 156)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 95)

def zf354Trans_10 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          if a == 0 then some (0, .right, 144) else some (1, .right, 133)
        else
          if a == 0 then some (0, .right, 91) else some (1, .right, 133)
      else
        if q.val < 163 then
          if a == 0 then some (0, .right, 160) else some (1, .right, 161)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 138)
    else
      if q.val < 166 then
        if q.val < 165 then
          if a == 0 then some (0, .right, 104) else some (1, .right, 163)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 89)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 89) else some (1, .right, 164)
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          if a == 0 then some (0, .right, 166) else some (1, .right, 167)
        else
          if a == 0 then some (0, .right, 159) else some (1, .right, 168)
      else
        if q.val < 171 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 169)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 153)
    else
      if q.val < 174 then
        if q.val < 173 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 171) else some (1, .right, 167)
      else
        if q.val < 175 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 168)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 167)

def zf354Trans_11 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          if a == 0 then some (0, .right, 168) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 175) else some (1, .right, 176)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 153)
    else
      if q.val < 182 then
        if q.val < 181 then
          if a == 0 then some (0, .right, 179) else some (1, .right, 89)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 164)
      else
        if q.val < 183 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 181)
        else
          if a == 0 then some (0, .right, 158) else some (1, .right, 182)
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 183)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 184)
      else
        if q.val < 187 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 89)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 182)
    else
      if q.val < 190 then
        if q.val < 189 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 187)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 188)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 169)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 190)

def zf354Trans_12 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 175) else some (1, .right, 192)
      else
        if q.val < 195 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 191) else some (1, .right, 194)
    else
      if q.val < 198 then
        if q.val < 197 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 195)
      else
        if q.val < 199 then
          if a == 0 then some (0, .right, 197) else some (1, .right, 183)
        else
          if a == 0 then some (0, .right, 193) else some (1, .right, 168)
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 199)
        else
          if a == 0 then some (0, .right, 198) else some (1, .right, 200)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 201) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 202)
    else
      if q.val < 206 then
        if q.val < 205 then
          if a == 0 then some (0, .right, 90) else some (1, .right, 96)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 204)
      else
        if q.val < 207 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 206)

def zf354Trans_13 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 208)
      else
        if q.val < 211 then
          if a == 0 then some (0, .right, 203) else some (1, .right, 209)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 210)
    else
      if q.val < 214 then
        if q.val < 213 then
          if a == 0 then some (0, .right, 172) else some (1, .right, 211)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 188)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 212) else some (1, .right, 213)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 159)
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          if a == 0 then some (0, .right, 178) else some (1, .right, 215)
        else
          if a == 0 then some (0, .right, 183) else some (1, .right, 216)
      else
        if q.val < 219 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 217)
        else
          if a == 0 then some (0, .right, 214) else some (1, .right, 218)
    else
      if q.val < 222 then
        if q.val < 221 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 219)
        else
          if a == 0 then some (0, .right, 220) else some (1, .right, 175)
      else
        if q.val < 223 then
          if a == 0 then some (0, .right, 170) else some (1, .right, 221)
        else
          if a == 0 then some (0, .right, 159) else some (1, .right, 173)

def zf354Trans_14 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          if a == 0 then some (0, .right, 222) else some (1, .right, 223)
        else
          if a == 0 then some (0, .right, 157) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 117) else some (1, .right, 128)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 226)
    else
      if q.val < 230 then
        if q.val < 229 then
          if a == 0 then some (0, .right, 159) else some (1, .right, 227)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 119)
      else
        if q.val < 231 then
          if a == 0 then some (0, .right, 229) else some (1, .right, 130)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 168)
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          if a == 0 then some (0, .right, 228) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 227)
      else
        if q.val < 235 then
          if a == 0 then some (0, .right, 232) else some (1, .right, 233)
        else
          if a == 0 then some (0, .right, 159) else some (1, .right, 231)
    else
      if q.val < 238 then
        if q.val < 237 then
          if a == 0 then some (0, .right, 168) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 235) else some (1, .right, 236)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 234) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 238)

def zf354Trans_15 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          if a == 0 then some (0, .right, 239) else some (1, .right, 215)
        else
          if a == 0 then some (0, .right, 159) else some (1, .right, 240)
      else
        if q.val < 243 then
          if a == 0 then some (0, .right, 228) else some (1, .right, 172)
        else
          if a == 0 then some (0, .right, 242) else some (1, .right, 177)
    else
      if q.val < 246 then
        if q.val < 245 then
          if a == 0 then some (0, .right, 241) else some (1, .right, 243)
        else
          if a == 0 then some (0, .right, 244) else some (1, .right, 215)
      else
        if q.val < 247 then
          if a == 0 then some (0, .right, 225) else some (1, .right, 245)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 230)
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          if a == 0 then some (0, .right, 228) else some (1, .right, 168)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 205)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 159) else some (1, .right, 230)
        else
          if a == 0 then some (0, .right, 242) else some (1, .right, 250)
    else
      if q.val < 254 then
        if q.val < 253 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 251)
        else
          if a == 0 then some (0, .right, 252) else some (1, .right, 172)
      else
        if q.val < 255 then
          if a == 0 then some (0, .right, 235) else some (1, .right, 253)
        else
          if a == 0 then some (0, .right, 252) else some (1, .right, 182)

def zf354Trans_16 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          if a == 0 then some (0, .right, 182) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 256)
      else
        if q.val < 259 then
          if a == 0 then some (0, .right, 242) else some (1, .right, 230)
        else
          if a == 0 then some (0, .right, 257) else some (1, .right, 258)
    else
      if q.val < 262 then
        if q.val < 261 then
          if a == 0 then some (0, .right, 255) else some (1, .right, 259)
        else
          if a == 0 then some (0, .right, 172) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 261) else some (1, .right, 159)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 262)
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          if a == 0 then some (0, .right, 254) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 264)
      else
        if q.val < 267 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 265)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 230)
    else
      if q.val < 270 then
        if q.val < 269 then
          if a == 0 then some (0, .right, 227) else some (1, .right, 256)
        else
          if a == 0 then some (0, .right, 228) else some (1, .right, 173)
      else
        if q.val < 271 then
          if a == 0 then some (0, .right, 268) else some (1, .right, 269)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 173)

def zf354Trans_17 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          if a == 0 then some (0, .right, 270) else some (1, .right, 271)
        else
          if a == 0 then some (0, .right, 267) else some (1, .right, 272)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 266) else some (1, .right, 273)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 274)
    else
      if q.val < 278 then
        if q.val < 277 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 250) else some (1, .right, 276)
      else
        if q.val < 279 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 187)
        else
          if a == 0 then some (0, .right, 278) else some (1, .right, 183)
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 279)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 183)
      else
        if q.val < 283 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 172)
        else
          if a == 0 then some (0, .right, 282) else some (1, .right, 240)
    else
      if q.val < 286 then
        if q.val < 285 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 182)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 285)

def zf354Trans_18 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          if a == 0 then some (0, .right, 286) else some (1, .right, 287)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 183)
      else
        if q.val < 291 then
          if a == 0 then some (0, .right, 288) else some (1, .right, 289)
        else
          if a == 0 then some (0, .right, 180) else some (1, .right, 182)
    else
      if q.val < 294 then
        if q.val < 293 then
          if a == 0 then some (0, .right, 179) else some (1, .right, 172)
        else
          if a == 0 then some (0, .right, 291) else some (1, .right, 292)
      else
        if q.val < 295 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 293)
        else
          if a == 0 then some (0, .right, 292) else some (1, .right, 291)
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          if a == 0 then some (0, .right, 200) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 206)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 194) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 174) else some (1, .right, 298)
    else
      if q.val < 302 then
        if q.val < 301 then
          if a == 0 then some (0, .right, 296) else some (1, .right, 299)
        else
          if a == 0 then some (0, .right, 295) else some (1, .right, 300)
      else
        if q.val < 303 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 301)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 213)

def zf354Trans_19 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 303)
        else
          if a == 0 then some (0, .right, 302) else some (1, .right, 304)
      else
        if q.val < 307 then
          if a == 0 then some (0, .right, 294) else some (1, .right, 305)
        else
          if a == 0 then some (0, .right, 290) else some (1, .right, 306)
    else
      if q.val < 310 then
        if q.val < 309 then
          if a == 0 then some (0, .right, 205) else some (1, .right, 307)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 308)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 309) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 310) else some (1, .right, 217)
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          if a == 0 then some (0, .right, 284) else some (1, .right, 311)
        else
          if a == 0 then some (0, .right, 283) else some (1, .right, 312)
      else
        if q.val < 315 then
          if a == 0 then some (0, .right, 159) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 260)
    else
      if q.val < 318 then
        if q.val < 317 then
          if a == 0 then some (0, .right, 242) else some (1, .right, 236)
        else
          if a == 0 then some (0, .right, 315) else some (1, .right, 316)
      else
        if q.val < 319 then
          if a == 0 then some (0, .right, 314) else some (1, .right, 317)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 236)

def zf354Trans_20 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          if a == 0 then some (0, .right, 228) else some (1, .right, 319)
        else
          if a == 0 then some (0, .right, 267) else some (1, .right, 320)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 228) else some (1, .right, 321)
        else
          if a == 0 then some (0, .right, 318) else some (1, .right, 322)
    else
      if q.val < 326 then
        if q.val < 325 then
          if a == 0 then some (0, .right, 313) else some (1, .right, 323)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 324)
      else
        if q.val < 327 then
          if a == 0 then some (0, .right, 278) else some (1, .right, 325)
        else
          if a == 0 then some (0, .right, 281) else some (1, .right, 326)
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 327) else some (1, .right, 328)
      else
        if q.val < 331 then
          if a == 0 then some (0, .right, 280) else some (1, .right, 329)
        else
          if a == 0 then some (0, .right, 277) else some (1, .right, 330)
    else
      if q.val < 334 then
        if q.val < 333 then
          if a == 0 then some (0, .right, 275) else some (1, .right, 331)
        else
          if a == 0 then some (0, .right, 246) else some (1, .right, 332)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 152) else some (1, .right, 333)
        else
          if a == 0 then some (0, .right, 334) else some (1, .right, 79)

def zf354Trans_21 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 344 then
    if q.val < 340 then
      if q.val < 338 then
        if q.val < 337 then
          if a == 0 then some (0, .right, 148) else some (1, .right, 335)
        else
          if a == 0 then some (0, .right, 126) else some (1, .right, 79)
      else
        if q.val < 339 then
          if a == 0 then some (0, .right, 115) else some (1, .right, 337)
        else
          if a == 0 then some (0, .right, 69) else some (1, .right, 338)
    else
      if q.val < 342 then
        if q.val < 341 then
          if a == 0 then some (0, .right, 336) else some (1, .right, 339)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 70)
      else
        if q.val < 343 then
          if a == 0 then some (0, .right, 230) else some (1, .right, 223)
        else
          if a == 0 then some (0, .right, 68) else some (1, .right, 342)
  else
    if q.val < 348 then
      if q.val < 346 then
        if q.val < 345 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 343)
        else
          if a == 0 then some (0, .right, 142) else some (1, .right, 80)
      else
        if q.val < 347 then
          if a == 0 then some (0, .right, 344) else some (1, .right, 345)
        else
          if a == 0 then some (0, .right, 235) else some (1, .right, 346)
    else
      if q.val < 350 then
        if q.val < 349 then
          if a == 0 then some (0, .right, 341) else some (1, .right, 347)
        else
          if a == 0 then some (0, .right, 340) else some (1, .right, 348)
      else
        if q.val < 351 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 85)
        else
          if a == 0 then some (0, .right, 349) else some (1, .right, 350)

def zf354Trans_22 (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 353 then
    if a == 0 then some (0, .right, 147) else some (1, .right, 351)
  else
    if a == 0 then some (0, .right, 145) else some (1, .right, 352)

def zf354Trans (q : Fin 354) (a : Fin 2) : Option (Fin 2 × Dir × Fin 354) :=
  if q.val < 176 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          zf354Trans_0 q a
        else
          zf354Trans_1 q a
      else
        if q.val < 48 then
          zf354Trans_2 q a
        else
          if q.val < 64 then
            zf354Trans_3 q a
          else
            zf354Trans_4 q a
    else
      if q.val < 128 then
        if q.val < 96 then
          zf354Trans_5 q a
        else
          if q.val < 112 then
            zf354Trans_6 q a
          else
            zf354Trans_7 q a
      else
        if q.val < 144 then
          zf354Trans_8 q a
        else
          if q.val < 160 then
            zf354Trans_9 q a
          else
            zf354Trans_10 q a
  else
    if q.val < 272 then
      if q.val < 224 then
        if q.val < 192 then
          zf354Trans_11 q a
        else
          if q.val < 208 then
            zf354Trans_12 q a
          else
            zf354Trans_13 q a
      else
        if q.val < 240 then
          zf354Trans_14 q a
        else
          if q.val < 256 then
            zf354Trans_15 q a
          else
            zf354Trans_16 q a
    else
      if q.val < 320 then
        if q.val < 288 then
          zf354Trans_17 q a
        else
          if q.val < 304 then
            zf354Trans_18 q a
          else
            zf354Trans_19 q a
      else
        if q.val < 336 then
          zf354Trans_20 q a
        else
          if q.val < 352 then
            zf354Trans_21 q a
          else
            zf354Trans_22 q a

def zf354 : Machine 354 2 := ⟨zf354Trans⟩

theorem step_mkL_left354 {q q' : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf354 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf354, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right354 {q q' : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf354 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf354, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right354 {q q' : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf354 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf354, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left354 {q q' : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf354 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf354, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none354 {q : Fin 354} {a : Fin 2}
    (h : zf354Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf354 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf354, h, Tape.mk']

theorem nSteps_mkL_left_scan354 {q : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left354 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan354 {q : Fin 354} {a b : Fin 2}
    (h : zf354Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right354 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]

/-! ## 2. Canonical Root Configuration & 9-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg354 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 354 2 :=
  ⟨353, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf354ScanState : ℕ → Fin 354
  | 0 => 60
  | 1 => 49
  | 2 => 50
  | 3 => 51
  | 4 => 52
  | 5 => 53
  | 6 => 54
  | 7 => 55
  | 8 => 56
  | _ => 60

/-- Boolean check that scanning `rev` from `zf354ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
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

theorem zf354Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf354 rev.length ⟨zf354ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf354ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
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
        have htr0 : zf354Trans (zf354ScanState z) 0 = some (0, .left, zf354ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf354 ⟨zf354ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf354ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left354 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf354Trans (zf354ScanState z) 1 = some (1, .left, zf354ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf354 ⟨zf354ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf354ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left354 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf354Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf354 (2 * (8 - z) + 1) ⟨zf354ScanState z, Tape.mkL default R⟩ =
      some ⟨57, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right354 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf354Trans (zf354ScanState z) 0 = some (0, .left, zf354ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf354 ⟨zf354ScanState z, Tape.mkL default R⟩ =
        some ⟨zf354ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left354 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf354 ⟨57, Tape.mk' default (R.cons 0)⟩ =
        some ⟨57, Tape.mk' default R⟩ := by
      rw [step_mk'_right354 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_354 (R : ListBlank (Fin 2)) :
    step zf354 ⟨57, Tape.mk' default (R.cons 1)⟩ =
      some ⟨353, Tape.mk' LB01 R⟩ :=
  step_mk'_right354 (by rfl) default R

theorem scan_reaches_main0_354 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf354 s ⟨zf354ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨353, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf354Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf354Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_354 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState354 : ℕ → Fin 354
  | 0 => 58
  | _ => 59

def continueState354 : ℕ → Fin 354
  | 0 => 60
  | 1 => 61
  | _ => 62

def isLeafState354 (q : Fin 354) : Bool :=
  29 ≤ q.val && q.val ≤ 48

def isLeafInc354 (q : Fin 354) : Bool :=
  q.val % 2 == 0

def leafReg354 (q : Fin 354) : Fin 10 :=
  match q.val with
  | 43 | 44 => 0
  | 41 | 42 => 1
  | 37 | 38 => 2
  | 35 | 36 => 3
  | 33 | 34 => 4
  | 29 | 30 => 5
  | 47 | 48 => 6
  | 45 | 46 => 7
  | 31 | 32 => 8
  | _ => 9

inductive WalkRes354 where
  | halt (q : Fin 354) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 354) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 354) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape354 (q : Fin 354) (walked : List (Fin 2)) : List (Fin 2) → WalkRes354
  | [] => .outOfFuel
  | b :: rem =>
    match zf354Trans q b with
    | none => .halt q walked (b :: rem)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rem else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState354 q' then .regLeaf q' (walked ++ [w]) rem
        else walkTape354 q' (walked ++ [w]) rem
      else .outOfFuel

/-! ## 3. Ported Generic-Prefix Register-Machine Gadgets (`break`, `continue`, `sel`, `inc`, `decnz`) -/

def zf354SelRight (pre : List ℕ) (m : ℕ) (regs : List ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (encodeRegs (pre ++ regs.take (10 - m)))
    ((regsTape (regs.drop (10 - m))).cons 0)

theorem zf354SelRight_zero (pre : List ℕ) (regs : List ℕ) (h : regs.length = 10) :
    zf354SelRight pre 0 regs = ListBlank.append (encodeRegs pre) (regsTape regs) := by
  unfold zf354SelRight
  rw [Nat.sub_zero, List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
    regsTape_nil, default_cons_zero, encodeRegs_append, ListBlank.append_assoc]
  rfl

section GenericPrefix354

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]
theorem continueState_step0 (k : Fin 2) :
    zf354Trans (continueState354 (k.val + 1)) 0 = some (0, .left, continueState354 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 2) :
    zf354Trans (continueState354 (k.val + 1)) 1 = some (0, .left, continueState354 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk2 : k ≤ 2) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf354 s ⟨continueState354 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨60, Tape.mkL (ListBlank.append w'.reverse L)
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
        have hstep : step zf354
            ⟨continueState354 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState354 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left354 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk2 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf354
            ⟨continueState354 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState354 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left354 htr1 _ _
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
      nSteps zf354 s ⟨continueState354 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg354 pre slot ip' regs) := by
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
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_354 0 (by decide) raw.reverse hok_raw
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
    ∃ s, 1 ≤ s ∧ nSteps zf354 s ⟨breakState354 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨60, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf354 ⟨58, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨60, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left354 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'0 : k' = 0 := by omega
        have htr0 : zf354Trans (breakState354 (k' + 1)) 0 = some (0, .left, breakState354 k') := by
          subst hk'0; rfl
        have hstep : step zf354
            ⟨breakState354 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState354 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left354 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf354Trans (breakState354 k) 1 = some (0, .left, breakState354 k) := by
        match k with | 0 | 1 => rfl | _ + 2 => omega
      have hstep : step zf354 ⟨breakState354 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState354 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left354 htr1 _ _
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
      nSteps zf354 s ⟨breakState354 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg354 pre (breakSlot k slot P) ip' regs) := by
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
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_354 0 (by decide) ip'.reverse.tail.reverse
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
    have hbounce := zf354Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_354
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
## 4. Moving `00` Selector (`zf354SelRight`, `1.sel`), `1.inc`, `1.decnz`, & Leaf Gadgets
-/

/-- Selector tape suffix with `m` registers (`0 ≤ m ≤ 11`) shifted to the right of `00`:
`encodeRegs (pre ++ regs.take (10 - m))` followed by `(regsTape (regs.drop (10 - m))).cons 0`.
When `m = 0` (`regs.length = 10`), this equals
`ListBlank.append (encodeRegs pre) (regsTape regs)`. -/
theorem ret1_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf354
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have h2 : step zf354
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan354 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf354
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hz2 : step zf354
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan354 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf354
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨58, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf354
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have h2 : step zf354
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan354 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨59, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf354
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hz2 : step zf354
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan354 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf354
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨59, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf354
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan354 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf354
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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

/-- One pass of `1.sel` (`State 17`) on `zf354SelRight pre m regs` (`m < 10`) shifts one register
across `00` (`m ↦ m + 1`) and returns to `6.break.0` (`State 58`). -/
theorem sel_pass_to_61 (m : ℕ) (hm : m < 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨17, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf354SelRight pre m regs))⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (zf354SelRight pre (m + 1) regs))⟩ := by
  have htake : regs.take (10 - m) = regs.take (9 - m) ++ [regs[9 - m]] := by
    have h11 : 10 - m = (9 - m) + 1 := by omega
    rw [h11, List.take_add_one, getElem?_pos regs (9 - m) (by omega), Option.toList_some]
  set v := regs[9 - m]
  set rs_pre := pre ++ regs.take (9 - m)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  have hrs_split : pre ++ regs.take (10 - m) = rs_pre ++ [v] := by
    rw [htake, List.append_assoc]
  unfold zf354SelRight
  rw [hrs_split, encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil,
    ListBlank.append_assoc]
  set R_tail := regsTape (regs.drop (10 - m))
  have hs1 : step zf354
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan354 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf354 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf354 (u₀ + 2)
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
      have ha1 := step_mk'_right354 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan354 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right354 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf354 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left354 (by rfl) _ _
  have he0 : step zf354 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left354 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan354 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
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
  have hf0 : step zf354 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right354 (by rfl) _ _
  have he1 : step zf354 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left354 (by rfl) _ _
  obtain ⟨s_ret, _, hret⟩ := ret1_finish rs_pre z L ((ListBlank.append (encodeReg v) R_tail).cons 0)
  have hdrop : regs.drop (10 - (m + 1)) = v :: regs.drop (10 - m) := by
    have hsub1 : 10 - (m + 1) = 9 - m := by omega
    have hsub2 : 10 - m = (9 - m) + 1 := by omega
    rw [hsub1, hsub2]
    exact (List.getElem_cons_drop (by omega)).symm
  have hsub_take : 10 - (m + 1) = 9 - m := by omega
  rw [hdrop, hsub_take, regsTape_cons]
  exact ⟨_, by omega, step_nSteps hs1 (nSteps_bind_eq hscan0 (nSteps_bind_eq h18_to_20
    (nSteps_bind_eq hv_scan (step_nSteps hd0 (step_nSteps he0 (nSteps_bind_eq hf_ones
      (step_nSteps hf0 (step_nSteps he1 hret))))))))⟩

/-- Complete single selector pass (`1.sel` + `2.ret1` + `6.break.0`): shifts `m ↦ m + 1`
and appends `[1]` to `walked ++ List.replicate m 1`. -/
theorem sel_step_reaches_main0 (m : ℕ) (hm : m < 10) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + m + 4 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf354SelRight pre m regs))⟩ =
      some ⟨353, Tape.mk' LB01
        (ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++
          List.replicate (slot - (walked.length + m + 1)) 0)
          (zf354SelRight pre (m + 1) regs))⟩ := by
  set P := walked ++ List.replicate m 1 ++ [0]
  set z := slot - (walked.length + m + 1) - 3
  have hz_eq : slot - (walked.length + m + 1) = z + 3 := by omega
  rw [hz_eq]
  obtain ⟨s₁, _, hs₁⟩ := @sel_pass_to_61 pre hpre m hm z regs hregs
    (ListBlank.append P.reverse LB01)
  set R_sel := ListBlank.append (List.replicate (z + 3) 0) (zf354SelRight pre (m + 1) regs)
  have hP_rev : ListBlank.append P.reverse LB01 =
      (ListBlank.append (walked ++ List.replicate m 1).reverse LB01).cons 0 := by
    simp [P, List.reverse_append]
  have hb0 : step zf354 ⟨58, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨60, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left354 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_354 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf354SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf354
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan354 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf354
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf354 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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

/-- `1.inc` (`State 13`) on `zf354SelRight pre (10 - r.val) regs` increments `regs[r.val]`
and returns to `6.break.0` (`State 58`). -/
theorem inc_pass_to_61 (r : Fin 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨13, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf354SelRight pre (10 - r.val) regs))⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0)
          (ListBlank.append (encodeRegs pre) (regsTape (regs.set r.val (regs[r.val] + 1)))))⟩ := by
  have hsub : 10 - (10 - r.val) = r.val := by omega
  unfold zf354SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf354
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan354 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf354 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf354 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right354 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan354 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right354 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf354
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left354 (by rfl) _ _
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

theorem inc_step_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
          (zf354SelRight pre (10 - r.val) regs))⟩ =
      some (@rootCfg354 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  set m := 10 - r.val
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
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right354 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf354 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right354 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan354 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right354 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf354 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf354 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right354 (by rfl) L default
    have h2 : step zf354 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left354 (by rfl), default_cons_zero]
    have h3 : step zf354 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left354 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf354
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right354 (by rfl) _ _
    have h2 : step zf354
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right354 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan354 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf354 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left354 (by rfl) _ _
    have h4 : step zf354 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left354 (by rfl) _ _
    have h5 : step zf354
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right354 (by rfl) _ _
    have h6 : step zf354
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right354 (by rfl) _ _
    rw [hL_u_eq] at hscan h3
    obtain ⟨s_rest, _, hrest⟩ := ih (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0)
    have henc_u : (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) =
        ListBlank.append (encodeReg u).reverse L := by
      rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
    rw [henc_u] at h6
    rw [henc_u, ← ListBlank.append_assoc, ← List.reverse_append, ← encodeRegs_cons] at hrest
    exact ⟨_, by omega, step_nSteps h1 (step_nSteps h2 (nSteps_bind_eq hscan
      (step_nSteps h3 (step_nSteps h4 (step_nSteps h5 (step_nSteps h6 hrest))))))⟩

/-- `1.decnz` (`State 5`) on `zf354SelRight pre (10 - r.val) regs` shifts `slot` right by `+ 1`,
returning to `59` (`6.break.1`) with `regs` when `regs[r.val] = 0`, or to `58` (`6.break.0`)
with `regs.set r.val (regs[r.val] - 1)` when `0 < regs[r.val]`. -/
theorem decnz_pass_to_break (r : Fin 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨5, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf354SelRight pre (10 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        ⟨59, Tape.mkL L
          (ListBlank.append (List.replicate (z + 4) 0)
            (ListBlank.append (encodeRegs pre) (regsTape regs)))⟩
      else
        ⟨58, Tape.mkL L
          (ListBlank.append (List.replicate (z + 4) 0)
            (ListBlank.append (encodeRegs pre)
              (regsTape (regs.set r.val (regs[r.val] - 1)))))⟩) := by
  have hsub : 10 - (10 - r.val) = r.val := by omega
  unfold zf354SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf354
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right354 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan354 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf354
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf354
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right354 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right354 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf354 s_sh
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
  have hscan_v := nSteps_mk'_right_scan354 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf354
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left354 (by rfl) _ _
  have hd1 : step zf354
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left354 (by rfl) _ _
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
    have hg0 : step zf354 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left354 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan354 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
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
    have hg1 : step zf354
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right354 (by rfl) _ _
    have hh1 : step zf354
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right354 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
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

/-- Complete `decnz_step_reaches_main0` on `m = 10 - r.val`: shifts `slot` right by `+ 1`,
erases all selector `1`s, and updates stack & registers for both `regs[r.val] = 0` (`break.1`)
and `0 < regs[r.val]` (`break.0` with `regs[r.val] - 1`). -/
theorem decnz_step_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧ nSteps zf354 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
          (zf354SelRight pre (10 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg354 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg354 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  set m := 10 - r.val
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

/-- Stage-3 `inc` leaf state for tape register `r : Fin 10` (`0=scratch2 .. 9=prooflist`). -/
def regIncStage3_354 : Fin 10 → Fin 354
  | 0 => 44
  | 1 => 42
  | 2 => 38
  | 3 => 36
  | 4 => 34
  | 5 => 30
  | 6 => 48
  | 7 => 46
  | 8 => 32
  | 9 => 40

/-- Stage-3 `decnz` leaf state for tape register `r : Fin 10` (`0=scratch2 .. 9=prooflist`). -/
def regDecnzStage3_354 : Fin 10 → Fin 354
  | 0 => 43
  | 1 => 41
  | 2 => 37
  | 3 => 35
  | 4 => 33
  | 5 => 29
  | 6 => 47
  | 7 => 45
  | 8 => 31
  | 9 => 39

theorem isLeafState_iff (q : Fin 354) :
    (29 ≤ q.val ∧ q.val ≤ 48) ↔
      (∃ r : Fin 10, q = regIncStage3_354 r) ∨ (∃ r : Fin 10, q = regDecnzStage3_354 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 9) :
    zf354Trans (regIncStage3_354 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_354 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 9) :
    zf354Trans (regDecnzStage3_354 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_354 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 10) :
    zf354Trans (regIncStage3_354 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 10) :
    zf354Trans (regDecnzStage3_354 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 10) (j : ℕ) (hj : r.val + j ≤ 9)
    (L R : ListBlank (Fin 2)) :
    nSteps zf354 j ⟨regIncStage3_354 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_354 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf354Trans (regIncStage3_354 r) 1 =
        some (1, .right, regIncStage3_354 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right354 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 10).val + j ≤ 9 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 10).val + j, by omega⟩ : Fin 10) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 10) (j : ℕ) (hj : r.val + j ≤ 9)
    (L R : ListBlank (Fin 2)) :
    nSteps zf354 j ⟨regDecnzStage3_354 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_354 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf354Trans (regDecnzStage3_354 r) 1 =
        some (1, .right, regDecnzStage3_354 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right354 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 10).val + j ≤ 9 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 10).val + j, by omega⟩ : Fin 10) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf354 ↔ Zf393RegHalts`
-/

theorem leafReg354_inc_spec (q : Fin 354) (hl : isLeafState354 q = true) (hi : isLeafInc354 q = true) :
    q = regIncStage3_354 (leafReg354 q) := by
  revert q hl hi; decide

theorem leafReg354_decnz_spec (q : Fin 354) (hl : isLeafState354 q = true) (hi : isLeafInc354 q = false) :
    q = regDecnzStage3_354 (leafReg354 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 354) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 354 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape354_sound (q : Fin 354) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape354 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf354 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf354 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf354 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf354 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape354]
    rcases htr : zf354Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none354 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left354 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf354 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right354 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState354 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape354 q' (walked ++ [w]) rem' with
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

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 353`):
runs all `(10 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 10 - r.val`) followed by
`1.inc`, landing at `@rootCfg354 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape354 353 [] walked = .regLeaf (regIncStage3_354 r) walked [])
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧
      nSteps zf354 s
        ⟨353, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg354 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf354 sw
        ⟨353, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_354 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape354_sound 353 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 10 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf354 s
        ⟨353, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf354SelRight pre m regs))))⟩ =
        some (@rootCfg354 pre (breakSlot 0 slot walked) (retStack walked)
          (regs.set r.val (regs[r.val] + 1))) := by
    intro m k hmk
    induction k generalizing m with
    | zero =>
      have hm_eq : m = 10 - r.val := by omega
      subst hm_eq
      have hrep_split : List.replicate (10 - r.val) (1 : Fin 2) =
          List.replicate (9 - r.val) 1 ++ [1] := by
        have h11 : 10 - r.val = (9 - r.val) + 1 := by omega
        rw [h11, List.replicate_succ']
      rw [hrep_split, ListBlank.append_assoc]
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate (9 - r.val) 1)
          (ListBlank.append [1]
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf354SelRight pre (10 - r.val) regs))))
      have hones := stage3_walk_ones_inc r (9 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf354SelRight pre (10 - r.val) regs)))
      have hr10 : (⟨r.val + (9 - r.val), by omega⟩ : Fin 10) = 9 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf354
          ⟨regIncStage3_354 9, Tape.mk'
            (ListBlank.append (List.replicate (9 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
                (zf354SelRight pre (10 - r.val) regs)))⟩ =
          some ⟨13, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf354SelRight pre (10 - r.val) regs))⟩ := by
        have h := step_mk'_right354 (q := regIncStage3_354 9) (q' := 13) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf354SelRight pre (10 - r.val) regs))
        have hL_eq : ((ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01)).cons 1) =
            ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01 := by
          rw [hrep_split, List.reverse_append, List.reverse_append, List.reverse_replicate,
            ListBlank.append_assoc, ListBlank.append_assoc]
          rfl
        rwa [hL_eq] at h
      obtain ⟨sinc, _, hinc⟩ := @inc_step_reaches_main0 pre hpre r slot walked hsl hok regs hregs
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones (step_nSteps hs10 hinc))⟩
    | succ k' ih =>
      have hrm : r.val + m < 10 := by omega
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate m 1)
          (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
            (zf354SelRight pre m regs)))
      have hones := stage3_walk_ones_inc r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf354SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf354Trans (regIncStage3_354 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf354
          ⟨regIncStage3_354 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf354SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf354SelRight pre m regs))⟩ := by
        have h := step_mk'_right354 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf354SelRight pre m regs))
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
  obtain ⟨s, hs1, hs⟩ := loop 0 (10 - r.val) (Nat.zero_add _)
  simp only [List.replicate_zero, Nat.add_zero, zf354SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 353`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape354 353 [] walked = .regLeaf (regDecnzStage3_354 r) walked [])
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧
      nSteps zf354 s
        ⟨353, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg354 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg354 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf354 sw
        ⟨353, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_354 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape354_sound 353 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 10 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf354 s
        ⟨353, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf354SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg354 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg354 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
            (regs.set r.val (regs[r.val] - 1))) := by
    intro m k hmk
    induction k generalizing m with
    | zero =>
      have hm_eq : m = 10 - r.val := by omega
      subst hm_eq
      have hrep_split : List.replicate (10 - r.val) (1 : Fin 2) =
          List.replicate (9 - r.val) 1 ++ [1] := by
        have h11 : 10 - r.val = (9 - r.val) + 1 := by omega
        rw [h11, List.replicate_succ']
      rw [hrep_split, ListBlank.append_assoc]
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate (9 - r.val) 1)
          (ListBlank.append [1]
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf354SelRight pre (10 - r.val) regs))))
      have hones := stage3_walk_ones_decnz r (9 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf354SelRight pre (10 - r.val) regs)))
      have hr10 : (⟨r.val + (9 - r.val), by omega⟩ : Fin 10) = 9 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf354
          ⟨regDecnzStage3_354 9, Tape.mk'
            (ListBlank.append (List.replicate (9 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
                (zf354SelRight pre (10 - r.val) regs)))⟩ =
          some ⟨5, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf354SelRight pre (10 - r.val) regs))⟩ := by
        have h := step_mk'_right354 (q := regDecnzStage3_354 9) (q' := 5) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf354SelRight pre (10 - r.val) regs))
        have hL_eq : ((ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01)).cons 1) =
            ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01 := by
          rw [hrep_split, List.reverse_append, List.reverse_append, List.reverse_replicate,
            ListBlank.append_assoc, ListBlank.append_assoc]
          rfl
        rwa [hL_eq] at h
      obtain ⟨sdec, _, hdec⟩ := @decnz_step_reaches_main0 pre hpre r slot walked hsl hok regs hregs
      exact ⟨_, by omega, nSteps_bind_eq hsw (nSteps_bind_eq hones (step_nSteps hs10 hdec))⟩
    | succ k' ih =>
      have hrm : r.val + m < 10 := by omega
      obtain ⟨sw, _, hsw⟩ := walk_exact
        (ListBlank.append (List.replicate m 1)
          (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
            (zf354SelRight pre m regs)))
      have hones := stage3_walk_ones_decnz r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf354SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf354Trans (regDecnzStage3_354 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf354
          ⟨regDecnzStage3_354 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf354SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf354SelRight pre m regs))⟩ := by
        have h := step_mk'_right354 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf354SelRight pre m regs))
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
  obtain ⟨s, hs1, hs⟩ := loop 0 (10 - r.val) (Nat.zero_add _)
  simp only [List.replicate_zero, Nat.add_zero, zf354SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩



/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 56`), `zf354RegStep`, and `slot 20 -> 56` -/

def staysInDag354 : Fin 354 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf354Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState354 q') && staysInDag354 q' xs
    | _ => false

theorem staysInDag354_prefix (q : Fin 354) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag354 q w = true) :
    staysInDag354 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag354] at hw ⊢
      rcases htr : zf354Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape354_staysInDag (q : Fin 354) (walked p rest : List (Fin 2))
    (hp : staysInDag354 q p = true) :
    ∃ q', walkTape354 q walked (p ++ rest) = walkTape354 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag354] at hp
    rcases htr : zf354Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape354, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape354_zeros_tail (q : Fin 354) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape354 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape354]
    rcases zf354Trans q 0 with _ | ⟨w, d, q'⟩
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
          by_cases hleaf : isLeafState354 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape354_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag354 353 ip.dropLast = true) :
    match walkTape354 353 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape354_zeros_tail 353 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape354 353 [] (ip ++ List.replicate n 0) =
        walkTape354 353 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape354_staysInDag 353 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape354]
    rcases zf354Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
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
          by_cases hleaf : isLeafState354 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape354_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed354 : WalkRes354 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (10 - (leafReg354 q).val) + 3
  | .outOfFuel => 1000

def trailZeros354 : List (Fin 2) → ℕ
  | [] => 0
  | b :: xs => if b == 0 then trailZeros354 xs + 1 else 0

theorem scanZerosOk8_cons_rev (z : ℕ) (xs : List (Fin 2))
    (hok : scanZerosOk8 0 (xs ++ [1]) = true)
    (hz : ∀ k, k ≤ trailZeros354 xs → k + z ≤ 8) :
    scanZerosOk8 z (xs ++ [1]) = true := by
  induction xs generalizing z with
  | nil => simp [scanZerosOk8]
  | cons a rest ih =>
    rcases fin2_cases a with rfl | rfl
    · have htz : trailZeros354 (0 :: rest) = trailZeros354 rest + 1 := rfl
      have hz8 : ¬ (8 ≤ z) := by have := hz 1 (by rw [htz]; omega); omega
      simp only [List.cons_append, scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte, hz8]
      exact ih (z + 1) (scanZerosOk8_tail hok) (fun k hk => by
        have := hz (k + 1) (by rw [htz]; omega); omega)
    · exact hok

theorem scanZerosOk8_snoc_bit (walked : List (Fin 2)) (w : Fin 2)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (htz : (if w = 0 then trailZeros354 walked.reverse + 1 else 0) ≤ 8) :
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

def dagSafe354 : ℕ → Fin 354 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf354Trans q b with
      | none => depth + 1 ≤ 56
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 56 &&
        ((58 ≤ q'.val && q'.val ≤ 59) || (60 ≤ q'.val && q'.val ≤ 62 && q'.val - 60 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState354 q' then
          depth + 1 + (10 - (leafReg354 q').val) + 3 ≤ 56
        else
          dagSafe354 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

set_option maxHeartbeats 0 in
-- Exhaustive static DAG safety check across all paths from main().0.
theorem dagSafe354_root : dagSafe354 68 353 0 0 0 = true := by
  decide

theorem dagSafe354_sound (fuel : ℕ) (q : Fin 354) (walked rest : List (Fin 2))
    (hsafe : dagSafe354 fuel q walked.length (trailZeros354 walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape354 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 56 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape354 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape354 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 56 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag354 q suf = true) ∧
      ((58 ≤ q'.val ∧ q'.val ≤ 59) ∨ (60 ≤ q'.val ∧ q'.val ≤ 62 ∧ q'.val - 60 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape354 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape354 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState354 q' = true ∧
      w_l.length + (10 - (leafReg354 q').val) + 3 ≤ 56 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag354 q suf.dropLast = true ∧
        walkTape354 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape354 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape354 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe354] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe354, Bool.and_eq_true] at hsafe
      have hb : (match zf354Trans q b with
        | none => walked.length + 1 ≤ 56
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 56 &&
          ((58 ≤ q'.val && q'.val ≤ 59) || (60 ≤ q'.val && q'.val ≤ 62 && q'.val - 60 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros354 walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState354 q' then
            walked.length + 1 + (10 - (leafReg354 q').val) + 3 ≤ 56
          else
            dagSafe354 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape354]
      rcases htr : zf354Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape354, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape354, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape354, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape354, htr]⟩
        | right =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨hwb, hnz, hrest⟩ := hb
          subst hwb
          simp only [BEq.rfl, ↓reduceIte]
          have hok' : scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true :=
            scanZerosOk8_snoc_bit walked w hok hnz
          have hlen' : (walked ++ [w]).length = walked.length + 1 := by simp
          have htz' : trailZeros354 (walked ++ [w]).reverse =
              if w = 0 then trailZeros354 walked.reverse + 1 else 0 := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            rcases fin2_cases w with rfl | rfl <;> rfl
          have hcnt' : (walked ++ [w]).count 1 =
              if w = 1 then walked.count 1 + 1 else walked.count 1 := by
            rw [List.count_append]
            rcases fin2_cases w with rfl | rfl
            · exact Nat.add_zero _
            · rfl
          by_cases hleaf : isLeafState354 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape354, htr, hleaf]⟩,
              fun ext => by simp [walkTape354, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape354, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape354 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape354, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape354_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape354, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag354, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape354, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape354, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape354] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag354, htr, hleaf, hsuf_st], by
                  simp [walkTape354, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape354, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape354, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf354RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape354 353 [] (c.ip ++ List.replicate 68 0) with
  | .halt _ _ _ => none
  | .outOfFuel => none
  | .jumpLeft q' w _ =>
    match q'.val with
    | 58 => some ⟨(popBreakRev 0 w.reverse).reverse, c.regs⟩
    | 59 => some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    | 60 => some ⟨(popContinueRev 0 w.reverse).reverse, c.regs⟩
    | 61 => some ⟨(popContinueRev 1 w.reverse).reverse, c.regs⟩
    | 62 => some ⟨(popContinueRev 2 w.reverse).reverse, c.regs⟩
    | _ => none
  | .regLeaf q' w _ =>
    let r := (leafReg354 q').val
    let v := c.regs.getD r 0
    if isLeafInc354 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf354RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf354RegStep c).bind (zf354RegNSteps n)

def Zf354RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf354RegNSteps n c₀ = some c ∧ zf354RegStep c = none

def zf354RegInit : Zf393RegCfg := ⟨[], List.replicate 10 0⟩

def Zf354RegHalts : Prop :=
  Zf354RegHaltsFrom zf354RegInit

theorem zf354RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf354RegNSteps n c₀ = some c) (h2 : zf354RegStep c = some c') :
    zf354RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf354RegNSteps, h2]
  | succ m ih =>
    simp only [zf354RegNSteps] at h1 ⊢
    rcases hst : zf354RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf354RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf354RegNSteps (m + n) c₀ = (zf354RegNSteps m c₀).bind (zf354RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf354RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf354RegNSteps]
    rcases zf354RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot354 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape354 353 [] (c.ip ++ List.replicate 68 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 58 => breakSlot 0 slot w
    | 59 => breakSlot 1 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg354 q').val
    let v := c.regs.getD r 0
    if isLeafInc354 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk354 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed354 (walkTape354 353 [] (ip ++ List.replicate 68 0)) ≤ slot

theorem stepSlotOk354_of_ge_56 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 56) (hsl : 56 ≤ slot) :
    stepSlotOk354 ip slot = true := by
  have hs := dagSafe354_sound 68 353 [] (ip ++ List.replicate 68 0) dagSafe354_root rfl (by simp)
  unfold stepSlotOk354
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape354 353 [] (ip ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed354]; omega
  · rw [hwalk] at hs; simp only [walkNeed354]; omega
  · rw [hwalk] at hs; simp only [walkNeed354]; omega
  · rw [hwalk] at hs; exact False.elim hs

theorem tm_simulates_zf354RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 10) (hdag_in : staysInDag354 353 c.ip.dropLast = true)
    (hok_sl : stepSlotOk354 c.ip slot = true) :
    match zf354RegStep c with
    | none =>
      ∃ s ch, nSteps zf354 s (@rootCfg354 pre slot c.ip c.regs) = some ch ∧ step zf354 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 10 ∧ c'.ip.length ≤ 56 ∧
        staysInDag354 353 c'.ip.dropLast = true ∧ slot ≤ nextSlot354 c slot ∧
        nSteps zf354 s (@rootCfg354 pre slot c.ip c.regs) =
          some (@rootCfg354 pre (nextSlot354 c slot) c'.ip c'.regs) := by
  have hs := dagSafe354_sound 68 353 [] (c.ip ++ List.replicate 68 0) dagSafe354_root rfl (by simp)
  unfold stepSlotOk354 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf354RegStep nextSlot354
  rcases hwalk : walkTape354 353 [] (c.ip ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed354] at hneed_sl
    have hmatch : ∃ r_s, walkTape354 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .halt q_h w_h r_s := by
      by_cases hpad : slot - c.ip.length ≤ 68
      · have hsplit : c.ip ++ List.replicate 68 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (68 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 68 0) ++ List.replicate (slot - c.ip.length - 68) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hws := walkTape354_sound 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg354 pre slot c.ip c.regs =
        treeWalkCfg 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg354, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_lepad, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed354] at hneed_sl
    have hmatch : ∃ r_s, walkTape354 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .jumpLeft q' w_j r_s := by
      by_cases hpad : slot - c.ip.length ≤ 68
      · have hsplit : c.ip ++ List.replicate 68 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (68 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 68 0) ++ List.replicate (slot - c.ip.length - 68) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape354_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape354_sound 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg354 pre slot c.ip c.regs =
        treeWalkCfg 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg354, treeWalkCfg, ListBlank.append_assoc]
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
    · have hmatch_q : q'.val = 58 ∨ q'.val = 59 :=
        if h0 : q'.val = 58 then Or.inl h0
        else if h1 : q'.val = 59 then Or.inr h1
        else False.elim (by omega)
      rcases hmatch_q with hq | hq
      · simp only [hq]
        have hq_eq : q' = breakState354 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag354_prefix 353 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag354_prefix 353 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState354 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag354_prefix 353 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag354_prefix 353 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · have hmatch_q : q'.val = 60 ∨ q'.val = 61 ∨ q'.val = 62 :=
        if h0 : q'.val = 60 then Or.inl h0
        else if h1 : q'.val = 61 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 62 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState354 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag354_prefix 353 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState354 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag354_prefix 353 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState354 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag354_prefix 353 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, hw_need, hw_lepad, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed354] at hneed_sl
    have hmatch : ∃ r_s, walkTape354 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .regLeaf q' w_l r_s := by
      by_cases hpad : slot - c.ip.length ≤ 68
      · have hsplit : c.ip ++ List.replicate 68 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (68 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 68 0) ++ List.replicate (slot - c.ip.length - 68) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape354_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape354_sound 353 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg354 pre slot c.ip c.regs =
        ⟨353, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg354; rw [hcat]
    have hlt_r : (leafReg354 q').val < c.regs.length := hregs.symm ▸ (leafReg354 q').isLt
    have hgetD : c.regs.getD (leafReg354 q').val 0 = c.regs[(leafReg354 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg354 q').val hlt_r]
    have hw_l_le : w_l.length ≤ 56 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hw_need)
    have hip0_len : (retStack w_l).length ≤ 56 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
    have hdag0 : staysInDag354 353 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag354_prefix 353 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc354 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg354_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg354 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg354_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg354 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg354 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 56 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
        have hdag1 : staysInDag354 353 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag354_prefix 353 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

def simStepWithSlot354 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk354 st.1.ip st.2 then
    match zf354RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot354 st.1 st.2)
  else none

def simNWithSlot354 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot354 st).bind (simNWithSlot354 n)

def ip61 : List (Fin 2) := [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]
def regs61 : List ℕ := [0, 6, 0, 0, 0, 0, 2, 0, 1, 0]
def cfg61 : Zf393RegCfg := ⟨ip61, regs61⟩

set_option maxHeartbeats 0 in
-- Concrete 61-step register simulation verifying slot growth from 20 to 56.
theorem sim61_reaches_56 :
    simNWithSlot354 61 (zf354RegInit, 20) = some (cfg61, 56) := by
  decide

theorem simNWithSlot354_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 10) (hip0 : c₀.ip.length ≤ 56)
    (hdag : staysInDag354 353 c₀.ip.dropLast = true)
    (hsim : simNWithSlot354 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf354RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 10 ∧ c₁.ip.length ≤ 56 ∧
    staysInDag354 353 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf354 s (@rootCfg354 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg354 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot354, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot354, simStepWithSlot354] at hsim
    by_cases hok : stepSlotOk354 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf354RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf354RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot354 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf354RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot56_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 10) (hip0 : c₀.ip.length ≤ 56)
    (hdag0 : staysInDag354 353 c₀.ip.dropLast = true) (hsl0 : 56 ≤ sl₀) :
    (eval (step zf354) (@rootCfg354 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf354RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf354RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 56 ≤ sl ∧
        c.regs.length = 10 ∧ c.ip.length ≤ 56 ∧ staysInDag354 353 c.ip.dropLast = true ∧
        zf354RegNSteps n c₀ = some c ∧
        nSteps zf354 s (@rootCfg354 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg354 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ m ih =>
        rcases ih with h | ⟨sl, s, c, hms, hsl, hregs, hip, hdag, hnm, htm⟩
        · exact Or.inl h
        · have hok := stepSlotOk354_of_ge_56 c.ip sl hip hsl
          have hstep := tm_simulates_zf354RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf354RegStep c with _ | c'
          · exact Or.inl ⟨m, c, hnm, hst⟩
          · rw [hst] at hstep
            obtain ⟨ds, hds, hregs', hip', hdag', hsl', hds_tm⟩ := hstep
            exact Or.inr ⟨nextSlot354 c sl, s + ds, c', by omega, le_trans hsl hsl',
              hregs', hip', hdag', zf354RegNSteps_snoc m c₀ c c' hnm hst,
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
    have hreach : ∀ k : ℕ, ∀ ck, zf354RegNSteps k c₀ = some ck →
        ∃ sl s, 56 ≤ sl ∧ ck.regs.length = 10 ∧ ck.ip.length ≤ 56 ∧
          staysInDag354 353 ck.ip.dropLast = true ∧
          nSteps zf354 s (@rootCfg354 pre sl₀ c₀.ip c₀.regs) =
            some (@rootCfg354 pre sl ck.ip ck.regs) := by
      intro k
      induction k with
      | zero =>
        intro ck h0; obtain rfl := Option.some.inj h0
        exact ⟨sl₀, 0, hsl0, hregs0, hip0, hdag0, rfl⟩
      | succ m ih =>
        intro ck hmk
        have hstep_dec : ∃ cm, zf354RegNSteps m c₀ = some cm ∧ zf354RegStep cm = some ck := by
          rw [show m + 1 = m + 1 from rfl, zf354RegNSteps_add] at hmk
          rcases hm : zf354RegNSteps m c₀ with _ | cm
          · rw [hm] at hmk; cases hmk
          · rw [hm, Option.bind_some] at hmk
            simp only [zf354RegNSteps] at hmk
            rcases hst : zf354RegStep cm with _ | c'
            · rw [hst] at hmk; cases hmk
            · rw [hst, Option.bind_some] at hmk
              exact ⟨cm, rfl, by rw [hst, Option.some.inj hmk]⟩
        obtain ⟨cm, hm, hst⟩ := hstep_dec
        obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := ih cm hm
        have hok := stepSlotOk354_of_ge_56 cm.ip sl hip hsl
        have hsim := tm_simulates_zf354RegStep_of_slot (pre := pre) hregs hdag hok
        rw [hst] at hsim
        obtain ⟨ds, _, hregs', hip', hdag', hsl', hds_tm⟩ := hsim
        exact ⟨nextSlot354 cm sl, s + ds, le_trans hsl hsl', hregs', hip', hdag',
          nSteps_bind_eq htm hds_tm⟩
    obtain ⟨sl, s₁, hsl, hregs, hip, hdag, htm₁⟩ := hreach n cf hnf
    have hok := stepSlotOk354_of_ge_56 cf.ip sl hip hsl
    have hsim := tm_simulates_zf354RegStep_of_slot (pre := pre) hregs hdag hok
    rw [hnone] at hsim
    obtain ⟨s₂, ch, hs₂, hhalt⟩ := hsim
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq htm₁ hs₂, hhalt⟩

theorem zf354RegHaltsFrom_shift {n : ℕ} {c₀ c₁ : Zf393RegCfg}
    (hn : zf354RegNSteps n c₀ = some c₁) :
    Zf354RegHaltsFrom c₀ ↔ Zf354RegHaltsFrom c₁ := by
  constructor
  · rintro ⟨m, cf, hm, hnone⟩
    by_cases hle : n ≤ m
    · have hsplit : m = n + (m - n) := by omega
      rw [hsplit, zf354RegNSteps_add, hn, Option.bind_some] at hm
      exact ⟨m - n, cf, hm, hnone⟩
    · exfalso
      have hsplit : n = m + (n - m) := by omega
      rw [hsplit, zf354RegNSteps_add, hm, Option.bind_some] at hn
      obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
      rw [hk, zf354RegNSteps, hnone, Option.bind_none] at hn
      cases hn
  · rintro ⟨m, cf, hm, hnone⟩
    exact ⟨n + m, cf, by rw [zf354RegNSteps_add, hn, Option.bind_some, hm], hnone⟩

theorem zf354_halts_from_root20_iff_zf354RegHalts :
    (eval (step zf354) ⟨353, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf354RegHalts := by
  let _ := ‹Fact (pre ≠ [])›
  have hpre0 : Fact (pre ++ [0] ≠ []) := ⟨by simp⟩
  have hroot0 : ⟨353, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩ =
      @rootCfg354 (pre ++ [0]) 20 zf354RegInit.ip zf354RegInit.regs := by
    have hrep11 : List.replicate 11 (0 : ℕ) = [0] ++ List.replicate 10 0 := rfl
    simp only [ConjectureMachines.ZfRootEntry.rootTape, Zf393.Layer1.rootCfg, rootCfg354,
      zf354RegInit, regsTape, hrep11, encodeRegs_append, List.append_assoc, ListBlank.append_assoc]
  rw [hroot0]
  obtain ⟨hreg42, hregs61, hip61, hdag61, s42, htm61⟩ :=
    @simNWithSlot354_sound (pre ++ [0]) hpre0 61 zf354RegInit cfg61 20 56
      rfl (by decide) rfl sim61_reaches_56
  rw [nSteps_eval_dom htm61,
    @halts_from_slot56_iff (pre ++ [0]) hpre0 _ _ hregs61 hip61 hdag61 (le_refl 56),
    ← zf354RegHaltsFrom_shift hreg42]
  rfl

end GenericPrefix354

/-! ## 5. Logical 10-Register Machine & Equivalence with `Zf393MainHalts` (`Zf393RegHalts`) -/

def logLeafReg354 (q : Fin 354) : ℕ :=
  match q.val with
  | 44 | 43 => 9
  | 42 | 41 => 8
  | 38 | 37 => 7
  | 36 | 35 => 6
  | 34 | 33 => 5
  | 30 | 29 => 4
  | 48 | 47 => 3
  | 46 | 45 => 2
  | 32 | 31 => 1
  | _ => 0

theorem nine_sub_leafReg354_eq_logLeafReg354 (q : Fin 354) :
    9 - (leafReg354 q).val = logLeafReg354 q := by
  revert q; decide

def evalStack354 (ip : List (Fin 2)) : StackInstr :=
  match walkTape354 353 [] (ip ++ List.replicate 68 0) with
  | .halt _ _ _ => .halt
  | .outOfFuel => .halt
  | .jumpLeft q' walked _ =>
    match q'.val with
    | 58 => .jump (popBreakRev 0 walked.reverse).reverse
    | 59 => .jump (popBreakRev 1 walked.reverse).reverse
    | 60 => .jump (popContinueRev 0 walked.reverse).reverse
    | 61 => .jump (popContinueRev 1 walked.reverse).reverse
    | 62 => .jump (popContinueRev 2 walked.reverse).reverse
    | _ => .halt
  | .regLeaf q' walked _ =>
    if isLeafInc354 q' then
      .inc (logLeafReg354 q') (retStack walked)
    else
      .decnz (logLeafReg354 q') (retStack walked) (popBreakRev 1 walked.reverse).reverse

def zf354LogStep (c : ZfLogCfg) : Option ZfLogCfg :=
  match evalStack354 c.stack with
  | .halt => none
  | .jump s' => some ⟨s', c.regs⟩
  | .inc r s_succ => some ⟨s_succ, c.regs.set r (c.regs.getD r 0 + 1)⟩
  | .decnz r s_succ s_fail =>
    let v := c.regs.getD r 0
    if v == 0 then some ⟨s_fail, c.regs⟩
    else some ⟨s_succ, c.regs.set r (v - 1)⟩

def zf354LogNSteps : ℕ → ZfLogCfg → Option ZfLogCfg
  | 0, c => some c
  | n + 1, c => (zf354LogStep c).bind (zf354LogNSteps n)

def zf354LogInit : ZfLogCfg := ⟨[], List.replicate 10 0⟩

theorem rev10_getD_set {regs : List ℕ} (hlen : regs.length = 10) (k : Fin 10) :
    regs.reverse.getD k.val 0 = regs.getD (9 - k.val) 0 ∧
    ∀ v, regs.reverse.set k.val v = (regs.set (9 - k.val) v).reverse := by
  rcases regs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ |
    ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exfalso; omega

def Zf354LogHalts : Prop :=
  ∃ n c, zf354LogNSteps n zf354LogInit = some c ∧ zf354LogStep c = none

theorem zf354LogNSteps_zero (c : ZfLogCfg) : zf354LogNSteps 0 c = some c := rfl
theorem zf354LogNSteps_succ (n : ℕ) (c : ZfLogCfg) :
    zf354LogNSteps (n + 1) c = (zf354LogStep c).bind (zf354LogNSteps n) := rfl
theorem zf354LogStep_one {c c' : ZfLogCfg} (h : zf354LogStep c = some c') :
    zf354LogNSteps 1 c = some c' := by simp [zf354LogNSteps, h]
theorem step_zf354LogNSteps {n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf354LogStep c₁ = some c₂) (h2 : zf354LogNSteps n c₂ = some c₃) :
    zf354LogNSteps (n + 1) c₁ = some c₃ := by simp [zf354LogNSteps, h1, h2]
theorem zf354LogNSteps_add (m n : ℕ) (c : ZfLogCfg) :
    zf354LogNSteps (m + n) c = (zf354LogNSteps m c).bind (zf354LogNSteps n) := by
  induction m generalizing c with
  | zero => simp [zf354LogNSteps]
  | succ m ih =>
    rw [Nat.succ_add, zf354LogNSteps_succ, zf354LogNSteps_succ]
    cases zf354LogStep c with
    | none => rfl
    | some c' => exact ih c'
theorem zf354LogNSteps_bind_eq {m n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf354LogNSteps m c₁ = some c₂) (h2 : zf354LogNSteps n c₂ = some c₃) :
    zf354LogNSteps (m + n) c₁ = some c₃ := by rw [zf354LogNSteps_add, h1, Option.bind_some, h2]
theorem zf354LogNSteps_of_halt {c : ZfLogCfg} (h : zf354LogStep c = none) {k : ℕ} (hk : 1 ≤ k) :
    zf354LogNSteps k c = none := by
  cases k with
  | zero => omega
  | succ k => simp [zf354LogNSteps_succ, h]

theorem zf354RegStep_eq_zf354LogStep (ip : List (Fin 2)) {regs : List ℕ}
    (hlen : regs.length = 10) :
    zf354RegStep ⟨ip, regs.reverse⟩ =
      (zf354LogStep ⟨ip, regs⟩).map (fun c' => ⟨c'.stack, c'.regs.reverse⟩) := by
  unfold zf354RegStep zf354LogStep evalStack354
  generalize walkTape354 353 [] (ip ++ List.replicate 68 0) = out
  cases out with
  | halt _ _ _ => rfl
  | outOfFuel => rfl
  | jumpLeft q' walked _ =>
    dsimp only
    split <;> simp [Option.map]
  | regLeaf q' walked _ =>
    dsimp only
    obtain ⟨hget, hset⟩ := rev10_getD_set hlen (leafReg354 q')
    rw [nine_sub_leafReg354_eq_logLeafReg354 q'] at hget hset
    rcases isLeafInc354 q' with _ | _
    · rw [hget]
      by_cases hz : regs.getD (logLeafReg354 q') 0 = 0
      · simp only [Bool.false_eq_true, ↓reduceIte, hz, BEq.rfl, Option.map]
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, Option.map, hset]
    · simp only [↓reduceIte, Option.map, hget, hset]

theorem zf354LogStep_length {c c' : ZfLogCfg} (hlen : c.regs.length = 10)
    (hs : zf354LogStep c = some c') : c'.regs.length = 10 := by
  unfold zf354LogStep at hs
  rcases h : evalStack354 c.stack with _ | s' | ⟨r, s_succ⟩ | ⟨r, s_succ, s_fail⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; injection hs with h'; rw [← h']; exact hlen
  · rw [h] at hs; injection hs with h'; rw [← h']; simp [hlen]
  · rw [h] at hs
    dsimp only at hs
    rcases hz : (c.regs.getD r 0 == 0) with _ | _
    · rw [hz] at hs; injection hs with h'; rw [← h']; simp [hlen]
    · rw [hz] at hs; injection hs with h'; rw [← h']; exact hlen

theorem zf354RegHalts_iff_zf354LogHalts :
    Zf354RegHalts ↔ Zf354LogHalts := by
  have hinit : zf354RegInit = ⟨zf354LogInit.stack, zf354LogInit.regs.reverse⟩ := rfl
  constructor
  · rintro ⟨n, ch, hn, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 10 →
        zf354RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ch →
        ∃ chL, zf354LogNSteps m cL = some chL ∧ chL.regs.length = 10 ∧
          ch = ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; exact ⟨cL, rfl, hlen, hm'.symm⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf354RegNSteps, zf354RegStep_eq_zf354LogStep cL.stack hlen] at hm
        rcases hs : zf354LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs] at hm
          rw [zf354LogNSteps_succ, hs, Option.bind_some]
          exact ih cL' (zf354LogStep_length hlen hs) hm
    obtain ⟨chL, hnL, hlenL, rfl⟩ := aux n zf354LogInit rfl (by rwa [← hinit])
    rw [zf354RegStep_eq_zf354LogStep chL.stack hlenL] at hnone
    rcases hs : zf354LogStep chL with _ | _
    · exact ⟨n, chL, hnL, hs⟩
    · rw [hs] at hnone; cases hnone
  · rintro ⟨n, chL, hnL, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 10 →
        zf354LogNSteps m cL = some chL →
        chL.regs.length = 10 ∧
          zf354RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; subst hm'; exact ⟨hlen, rfl⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf354LogNSteps] at hm
        rcases hs : zf354LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs, Option.bind_some] at hm
          simp only [zf354RegNSteps, zf354RegStep_eq_zf354LogStep cL.stack hlen, hs]
          exact ih cL' (zf354LogStep_length hlen hs) hm
    obtain ⟨hlenL, hn⟩ := aux n zf354LogInit rfl hnL
    refine ⟨n, ⟨chL.stack, chL.regs.reverse⟩, by rwa [hinit], ?_⟩
    rw [zf354RegStep_eq_zf354LogStep chL.stack hlenL, hnone]
    rfl

/-! ### 5.1 Call-Tree Walking (`walkReach354`) & `SubEval354` Combinators -/

def walkReach354 (q : Fin 354) : List (Fin 2) → Option (Fin 354)
  | [] => some q
  | b :: bs =>
    if 63 ≤ q.val then
      match zf354Trans q b with
      | some (w, .right, q') =>
        if w == b then walkReach354 q' bs else none
      | _ => none
    else none

theorem walkReach354_append (q : Fin 354) (P Q : List (Fin 2)) :
    walkReach354 q (P ++ Q) = (walkReach354 q P).bind (fun q' => walkReach354 q' Q) := by
  induction P generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, walkReach354]
    split
    · rcases htr : zf354Trans q b with _ | ⟨w, d, q1⟩
      · rfl
      · cases d with
        | left => rfl
        | right =>
          dsimp only
          split
          · exact ih q1
          · rfl
    · rfl

theorem walkReach354_snoc {q q_mid q_end : Fin 354} {P : List (Fin 2)} {b : Fin 2}
    (hP : walkReach354 q P = some q_mid) (hmid : 63 ≤ q_mid.val)
    (htr : zf354Trans q_mid b = some (b, .right, q_end)) :
    walkReach354 q (P ++ [b]) = some q_end := by
  rw [walkReach354_append, hP, Option.bind_some]
  simp [walkReach354, hmid, htr]

theorem walkTape354_of_walkReach354 {q q' : Fin 354} {P : List (Fin 2)}
    (h : walkReach354 q P = some q') (hq : 63 ≤ q.val) (walked rest : List (Fin 2)) :
    if isLeafState354 q' then
      walkTape354 q walked (P ++ rest) = .regLeaf q' (walked ++ P) rest
    else
      walkTape354 q walked (P ++ rest) = walkTape354 q' (walked ++ P) rest := by
  induction P generalizing q walked with
  | nil =>
    simp only [walkReach354, Option.some.injEq] at h; subst h
    have hnot : isLeafState354 q = false := by
      unfold isLeafState354; simp; omega
    simp [hnot]
  | cons b bs ih =>
    simp only [walkReach354, hq, ↓reduceIte] at h
    rcases htr : zf354Trans q b with _ | ⟨w, d, q1⟩
    · rw [htr] at h; cases h
    · rw [htr] at h
      cases d with
      | left => cases h
      | right =>
        dsimp only at h
        split at h
        · rename_i hwb
          have hwb' : w = b := beq_iff_eq.mp hwb; subst hwb'
          by_cases hleaf1 : isLeafState354 q1 = true
          · have hlt63 : ¬ (63 ≤ q1.val) := by
              unfold isLeafState354 at hleaf1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf1; omega
            cases bs with
            | nil =>
              simp only [walkReach354, Option.some.injEq] at h; subst h
              simp [walkTape354, htr, hleaf1]
            | cons _ _ => simp [walkReach354, hlt63] at h
          · simp only [Bool.not_eq_true] at hleaf1
            by_cases h63_1 : 63 ≤ q1.val
            · have hih := ih h h63_1 (walked ++ [w])
              have hstep : walkTape354 q walked (w :: bs ++ rest) =
                  walkTape354 q1 (walked ++ [w]) (bs ++ rest) := by
                simp [walkTape354, htr, hleaf1]
              rw [hstep]
              simpa [List.append_assoc] using hih
            · cases bs with
              | nil =>
                simp only [walkReach354, Option.some.injEq] at h; subst h
                simp [walkTape354, htr, hleaf1]
              | cons _ _ => simp [walkReach354, h63_1] at h
        · cases h

theorem evalStack354_trimZeros (P : List (Fin 2)) :
    evalStack354 (trimZeros P) = evalStack354 P := by
  have hk := eq_trimZeros_append_replicate P
  set k := P.length - (trimZeros P).length
  have hs := dagSafe354_sound 68 353 [] (trimZeros P ++ List.replicate 68 0)
    dagSafe354_root rfl (by simp)
  have hcat : P ++ List.replicate 68 0 =
      (trimZeros P ++ List.replicate 68 0) ++ List.replicate k 0 := by
    conv_lhs => rw [hk]
    rw [List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.replicate_add,
      Nat.add_comm]
  unfold evalStack354
  rw [hcat]
  rcases hout : walkTape354 353 [] (trimZeros P ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hout] at hs; rw [hs.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; exact False.elim hs

theorem evalStack354_leaf_inc {P : List (Fin 2)} {q : Fin 354}
    (hP : walkReach354 353 P = some q)
    (hleaf : isLeafState354 q = true) (hinc : isLeafInc354 q = true) :
    evalStack354 P = .inc (logLeafReg354 q) (retStack P) := by
  have hw := walkTape354_of_walkReach354 hP (by decide) [] (List.replicate 68 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  unfold evalStack354
  rw [hw]
  simp [hinc]

theorem evalStack354_leaf0 {P : List (Fin 2)} {q q' : Fin 354}
    (hP : walkReach354 353 P = some q) (hq : 63 ≤ q.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q'))
    (hleaf : isLeafState354 q' = true) :
    evalStack354 P =
      if isLeafInc354 q' then .inc (logLeafReg354 q') (P ++ [1])
      else .decnz (logLeafReg354 q') (P ++ [1]) (retStack P) := by
  have hP0 : walkReach354 353 (P ++ [0]) = some q' := walkReach354_snoc hP hq htr0
  have hw := walkTape354_of_walkReach354 hP0 (by decide) [] (List.replicate (68 - 1) 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  have hcat : P ++ List.replicate 68 0 = (P ++ [0]) ++ List.replicate (68 - 1) 0 := by
    rw [List.append_assoc]; rfl
  unfold evalStack354
  rw [hcat, hw]
  dsimp only
  rw [retStack_append_zero]
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [hbrk]

theorem evalStack354_leaf1_inc {P : List (Fin 2)} {q q' : Fin 354}
    (hP : walkReach354 353 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf354Trans q 1 = some (1, .right, q'))
    (hleaf : isLeafState354 q' = true) (hinc : isLeafInc354 q' = true) :
    evalStack354 (P ++ [1]) = .inc (logLeafReg354 q') (retStack P) := by
  have hP1 : walkReach354 353 (P ++ [1]) = some q' := walkReach354_snoc hP hq htr1
  rw [evalStack354_leaf_inc hP1 hleaf hinc, retStack_append_one]

theorem evalStack354_break1 {P : List (Fin 2)} {q : Fin 354} {k : ℕ} (hk : k ≤ 1)
    (hP : walkReach354 353 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf354Trans q 1 = some (0, .left, breakState354 k)) :
    evalStack354 (P ++ [1]) = .jump (popBreakRev k P.reverse).reverse := by
  have hnot : isLeafState354 q = false := by unfold isLeafState354; simp; omega
  have hw := walkTape354_of_walkReach354 hP (by decide) [] (1 :: List.replicate 68 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack354
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape354, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem evalStack354_continue1 {P : List (Fin 2)} {q : Fin 354} {k : ℕ} (hk : k ≤ 2)
    (hP : walkReach354 353 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf354Trans q 1 = some (0, .left, continueState354 k)) :
    evalStack354 (P ++ [1]) = .jump (popContinueRev k P.reverse).reverse := by
  have hnot : isLeafState354 q = false := by unfold isLeafState354; simp; omega
  have hw := walkTape354_of_walkReach354 hP (by decide) [] (1 :: List.replicate 68 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack354
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape354, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem zf354LogStep_of_jump {s s' : List (Fin 2)} {regs : List ℕ}
    (h : evalStack354 s = .jump s') : zf354LogStep ⟨s, regs⟩ = some ⟨s', regs⟩ := by
  unfold zf354LogStep; dsimp only; rw [h]

theorem zf354LogStep_of_inc {s s' : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack354 s = .inc r s') :
    zf354LogStep ⟨s, regs⟩ = some ⟨s', regs.set r (regs.getD r 0 + 1)⟩ := by
  unfold zf354LogStep; dsimp only; rw [h]

theorem zf354LogStep_of_decnz_zero {s s_succ s_fail : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack354 s = .decnz r s_succ s_fail) (hz : regs.getD r 0 = 0) :
    zf354LogStep ⟨s, regs⟩ = some ⟨s_fail, regs⟩ := by
  unfold zf354LogStep; dsimp only; rw [h]; dsimp only; rw [hz]; rfl

theorem zf354LogStep_of_decnz_succ {s s_succ s_fail : List (Fin 2)} {r v : ℕ} {regs : List ℕ}
    (h : evalStack354 s = .decnz r s_succ s_fail) (hv : regs.getD r 0 = v + 1) :
    zf354LogStep ⟨s, regs⟩ = some ⟨s_succ, regs.set r v⟩ := by
  unfold zf354LogStep; dsimp only; rw [h]; dsimp only; rw [hv]; rfl

def SubEval354 (q : Fin 354) (f : List ℕ → List ℕ) : Prop :=
  ∀ (P : List (Fin 2)),
    walkReach354 353 P = some q →
    ∀ (regs : List ℕ), regs.length = 10 →
      ∃ steps ≥ 1, zf354LogNSteps steps ⟨trimZeros P, regs⟩ = some ⟨retStack P, f regs⟩ ∧
        (f regs).length = 10

theorem SubEval354.congr {q : Fin 354} {f g : List ℕ → List ℕ}
    (hf : SubEval354 q f) (heq : ∀ regs, regs.length = 10 → f regs = g regs) :
    SubEval354 q g := by
  intro P hP regs hlen
  obtain ⟨steps, hsteps, heval, hlen'⟩ := hf P hP regs hlen
  rw [heq regs hlen] at heval hlen'
  exact ⟨steps, hsteps, heval, hlen'⟩

theorem subEval354_leaf_inc {q : Fin 354}
    (hleaf : isLeafState354 q = true) (hinc : isLeafInc354 q = true) :
    SubEval354 q (fun regs => regs.set (logLeafReg354 q) (regs.getD (logLeafReg354 q) 0 + 1)) := by
  intro P hP regs hlen
  have hev : evalStack354 (trimZeros P) = .inc (logLeafReg354 q) (retStack P) := by
    rw [evalStack354_trimZeros, evalStack354_leaf_inc hP hleaf hinc]
  exact ⟨1, le_refl 1, zf354LogStep_one (zf354LogStep_of_inc hev), by simp [hlen]⟩

theorem subEval354_seq {q q₀ q₁ : Fin 354} {f₀ f₁ : List ℕ → List ℕ}
    (hq : 63 ≤ q.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q₀))
    (htr1 : zf354Trans q 1 = some (1, .right, q₁))
    (h₀ : SubEval354 q₀ f₀) (h₁ : SubEval354 q₁ f₁) :
    SubEval354 q (fun regs => f₁ (f₀ regs)) := by
  intro P hP regs hlen
  have hP0 := walkReach354_snoc hP hq htr0
  have hP1 := walkReach354_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h₀ (P ++ [0]) hP0 regs hlen
  rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
  obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h₁ (P ++ [1]) hP1 (f₀ regs) hlen₀
  rw [trimZeros_append_one, retStack_append_one] at hsteps₁
  exact ⟨s₀ + s₁, by omega, zf354LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩

theorem subEval354_cond {q q₀ q₁ : Fin 354} {cond : List ℕ → Prop} [DecidablePred cond]
    {f₀ f₁ : List ℕ → List ℕ}
    (hq : 63 ≤ q.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q₀))
    (htr1 : zf354Trans q 1 = some (1, .right, q₁))
    (h0 : ∀ (Q : List (Fin 2)), walkReach354 353 Q = some q₀ →
      ∀ (regs : List ℕ), regs.length = 10 →
        ∃ s ≥ 1,
          zf354LogNSteps s ⟨trimZeros Q, regs⟩ =
            some ⟨if cond regs then retStack Q else (popBreakRev 1 Q.reverse).reverse, f₀ regs⟩ ∧
          (f₀ regs).length = 10)
    (h1 : SubEval354 q₁ f₁) :
    SubEval354 q (fun regs => if cond regs then f₁ (f₀ regs) else f₀ regs) := by
  intro P hP regs hlen
  have hP0 := walkReach354_snoc hP hq htr0
  have hP1 := walkReach354_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h0 (P ++ [0]) hP0 regs hlen
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [trimZeros_append_zero, retStack_append_zero, hbrk] at hsteps₀
  by_cases hc : cond regs
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h1 (P ++ [1]) hP1 (f₀ regs) hlen₀
    rw [trimZeros_append_one, retStack_append_one] at hsteps₁
    exact ⟨s₀ + s₁, by omega, zf354LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    exact ⟨s₀, hs₀, hsteps₀, hlen₀⟩

theorem subEval354_while_clear {q q_dec : Fin 354} (r : ℕ) (hr : r < 10) (hq : 63 ≤ q.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState354 q_dec = true) (hdec : isLeafInc354 q_dec = false)
    (hlr : logLeafReg354 q_dec = r)
    (htr1 : zf354Trans q 1 = some (0, .left, 60)) :
    SubEval354 q (fun regs => regs.set r 0) := by
  intro P hP
  have hev0 : evalStack354 (trimZeros P) = .decnz r (P ++ [1]) (retStack P) := by
    rw [evalStack354_trimZeros, evalStack354_leaf0 hP hq htr0 hleaf]
    simp [hdec, hlr]
  have hev1 : evalStack354 (P ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P) (k := 0) (by decide) hP hq htr1
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r 0 = v →
      ∃ s ≥ 1, zf354LogNSteps s ⟨trimZeros P, regs⟩ = some ⟨retStack P, regs.set r 0⟩ ∧
        (regs.set r 0).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      rw [set_eq_self_of_getD_eq hv]
      exact ⟨1, le_refl 1, zf354LogStep_one (zf354LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf354LogStep_of_decnz_succ hev0 hv
      have h2 := zf354LogStep_of_jump (regs := regs.set r v) hev1
      obtain ⟨s, hs, hrest, _⟩ := ih (regs.set r v) (by simp [hlen]) (getD_set_self regs r v (by omega))
      rw [List.set_set] at hrest
      exact ⟨s + 2, by omega, step_zf354LogNSteps h1 (step_zf354LogNSteps h2 hrest), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r 0) regs hlen rfl

theorem subEval354_while_move1 {q q_dec q₁ q_inc : Fin 354} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 10) (hr₂ : r₂ < 10) (hne : r₁ ≠ r₂)
    (hq : 63 ≤ q.val) (hq₁ : 63 ≤ q₁.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState354 q_dec = true) (hdec : isLeafInc354 q_dec = false)
    (hlr1 : logLeafReg354 q_dec = r₁)
    (htr1 : zf354Trans q 1 = some (1, .right, q₁))
    (htr10 : zf354Trans q₁ 0 = some (0, .right, q_inc))
    (hleaf_i : isLeafState354 q_inc = true) (hinc : isLeafInc354 q_inc = true)
    (hlr2 : logLeafReg354 q_inc = r₂)
    (htr11 : zf354Trans q₁ 1 = some (0, .left, 61)) :
    SubEval354 q (fun regs => (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach354_snoc hP hq htr1
  have hev0 : evalStack354 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack354_trimZeros, evalStack354_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack354 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack354_leaf0 hP1 hq₁ htr10 hleaf_i]; simp [hinc, hlr2]
  have hev11 : evalStack354 (P ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P ++ [1]) (k := 1) (by decide) hP1 hq₁ htr11
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf354LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)⟩ ∧
        ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0) = regs := by
        rw [Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf354LogStep_one (zf354LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf354LogStep_of_decnz_succ hev0 hv
      have h2 := zf354LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne] at h2
      let regs₁ := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)
      have h3 := zf354LogStep_of_jump (regs := regs₁) hev11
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
        step_zf354LogNSteps h1 (step_zf354LogNSteps h2 (step_zf354LogNSteps h3 hrest)),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

theorem subEval354_while_move2_right {q q_dec q₁ q_inc1 : Fin 354} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 10) (hr₂ : r₂ < 10)
    (hne12 : r₁ ≠ r₂) (hne18 : r₁ ≠ 8) (hne28 : r₂ ≠ 8)
    (hq : 63 ≤ q.val) (hq₁ : 63 ≤ q₁.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState354 q_dec = true) (hdec : isLeafInc354 q_dec = false)
    (hlr1 : logLeafReg354 q_dec = r₁)
    (htr1 : zf354Trans q 1 = some (1, .right, q₁))
    (htr10 : zf354Trans q₁ 0 = some (0, .right, q_inc1))
    (hleaf_i1 : isLeafState354 q_inc1 = true) (hinc1 : isLeafInc354 q_inc1 = true)
    (hlr2 : logLeafReg354 q_inc1 = r₂)
    (htr11 : zf354Trans q₁ 1 = some (1, .right, 63)) :
    SubEval354 q (fun regs =>
      ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)).set
        8 (regs.getD 8 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach354_snoc hP hq htr1
  have hP11 := walkReach354_snoc hP1 hq₁ htr11
  have hev0 : evalStack354 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack354_trimZeros, evalStack354_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack354 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack354_leaf0 hP1 hq₁ htr10 hleaf_i1]; simp [hinc1, hlr2]
  have hev65_0 : evalStack354 (P ++ [1] ++ [1]) = .inc 8 (P ++ [1] ++ [1] ++ [1]) := by
    rw [evalStack354_leaf0 hP11 (by decide) rfl (by decide)]; rfl
  have hev65_1 : evalStack354 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf354LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)⟩ ∧
        (((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0)).set 8 (regs.getD 8 0 + 0) = regs := by
        rw [Nat.add_zero, Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf354LogStep_one (zf354LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf354LogStep_of_decnz_succ hev0 hv
      have h2 := zf354LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne12] at h2
      have h3 := zf354LogStep_of_inc (regs := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)) hev65_0
      rw [getD_set_ne _ _ hne28, getD_set_ne _ _ hne18] at h3
      let regs₁ := ((regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)).set 8 (regs.getD 8 0 + 1)
      have h4 := zf354LogStep_of_jump (regs := regs₁) hev65_1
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
        step_zf354LogNSteps h1 (step_zf354LogNSteps h2 (step_zf354LogNSteps h3 (step_zf354LogNSteps h4 hrest))),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

/-! ### 5.2 Concrete `SubEval354` Instantiations for All 33 Non-Halt Leaves -/

theorem subEval354_46 : SubEval354 46 (fun regs => regs.set 2 (regs.getD 2 0 + 1)) :=
  subEval354_leaf_inc (by decide) (by decide)

theorem subEval354_89 : SubEval354 89 (fun regs => regs.set 2 (regs.getD 2 0 + 2)) := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_46 subEval354_46).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 _ (by omega), List.set_set]

theorem subEval354_110 : SubEval354 110 (fun regs => regs.set 4 0) :=
  subEval354_while_clear 4 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_113 : SubEval354 113 (fun regs => regs.set 5 0) :=
  subEval354_while_clear 5 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_116 : SubEval354 116 (fun regs => regs.set 6 0) :=
  subEval354_while_clear 6 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_118 : SubEval354 118 (fun regs => regs.set 7 0) :=
  subEval354_while_clear 7 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_121 : SubEval354 121 (fun regs => regs.set 8 0) :=
  subEval354_while_clear 8 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_135 : SubEval354 135 (fun regs => regs.set 9 0) :=
  subEval354_while_clear 9 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval354_139 : SubEval354 139 (fun regs => regs.set 2 0) :=
  subEval354_while_clear 2 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval354_122 : SubEval354 122 (fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 4 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_124 : SubEval354 124 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 1 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_126 : SubEval354 126 (fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 5 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_128 : SubEval354 128 (fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 6 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_130 : SubEval354 130 (fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 7 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_132 : SubEval354 132 (fun regs => (regs.set 8 0).set 9 (regs.getD 9 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_133 : SubEval354 133 (fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_134 : SubEval354 134 (fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)) :=
  subEval354_while_move1 8 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_136 : SubEval354 136 (fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)) :=
  subEval354_while_move1 9 0 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_138 : SubEval354 138 (fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)) :=
  subEval354_while_move1 9 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_142 : SubEval354 142 (fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)) :=
  subEval354_while_move1 2 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_143 : SubEval354 143 (fun regs => (regs.set 3 0).set 2 (regs.getD 2 0 + regs.getD 3 0)) :=
  subEval354_while_move1 3 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_144 : SubEval354 144 (fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)) :=
  subEval354_while_move1 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval354_111 : SubEval354 111 (fun regs => ((regs.set 1 0).set 0 (regs.getD 0 0 + regs.getD 1 0)).set 8 (regs.getD 8 0 + regs.getD 1 0)) :=
  subEval354_while_move2_right 1 0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_114 : SubEval354 114 (fun regs => ((regs.set 5 0).set 2 (regs.getD 2 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval354_while_move2_right 5 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_115 : SubEval354 115 (fun regs => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval354_while_move2_right 5 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_117 : SubEval354 117 (fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval354_while_move2_right 6 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_119 : SubEval354 119 (fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval354_while_move2_right 7 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_120 : SubEval354 120 (fun regs => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval354_while_move2_right 7 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval354_140 : SubEval354 140 (fun regs => ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)) :=
  subEval354_while_move2_right 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval354_95 : SubEval354 95 reg299Op := by
  unfold reg299Op
  exact subEval354_seq (by decide) rfl rfl subEval354_114 subEval354_126

theorem subEval354_69 : SubEval354 69 (fun regs => (regs.set 8 0).set 6 (regs.getD 8 0)) := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_116 subEval354_128).congr ?_
  intro regs hlen
  rw [getD_set_self regs 6 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval354_71 : SubEval354 71 (fun regs => (regs.set 8 0).set 7 (regs.getD 8 0)) := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_118 subEval354_130).congr ?_
  intro regs hlen
  rw [getD_set_self regs 7 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval354_72 : SubEval354 72 (fun regs => (regs.set 8 0).set 2 (regs.getD 8 0)) := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_139 subEval354_133).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval354_94 :
    SubEval354 94 (fun regs =>
      let r₀ := regs.set 8 (regs.getD 8 0 + 1)
      (r₀.set 3 0).set 2 (r₀.getD 2 0 + r₀.getD 3 0)) :=
  subEval354_seq (by decide) rfl rfl (subEval354_leaf_inc (q := 42) (by decide) (by decide)) subEval354_143

theorem subEval354_91 : SubEval354 91 (regPairOp 8 2 3) := by
  intro P hP
  have hP0 := walkReach354_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach354_snoc hP (by decide) (b := 1) rfl
  have hP11 := walkReach354_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach354_snoc hP11 (by decide) (b := 0) rfl
  have hev10 : evalStack354 (P ++ [1]) = .decnz 3 (P ++ [1] ++ [1]) (retStack P) := by
    rw [evalStack354_leaf0 hP1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev21 : evalStack354 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (n : ℕ) (regs : List ℕ), regs.length = 10 →
      regs.getD 2 0 + regs.getD 3 0 = n →
      ∃ s ≥ 1, zf354LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))⟩ ∧
        (((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))).length = 10 := by
    intro n; induction n with
    | zero =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval354_140 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf354LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_zero : regs₁.getD 3 0 = 0 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf354LogStep_of_decnz_zero (regs := regs₁) hev10 hr3_zero
      have hregs_eq : regs₁ = ((regs.set 2 0).set 3 0).set 8 (triLoop 0 (regs.getD 8 0 + regs.getD 2 0)) := by
        dsimp [regs₁, triLoop]
        have hsum : regs.getD 3 0 + regs.getD 2 0 = 0 := by omega
        rw [hsum]
      rw [hregs_eq] at hsteps₀ hstep1
      exact ⟨s₀ + 1, by omega, zf354LogNSteps_bind_eq hsteps₀ (zf354LogStep_one hstep1), by simp [hlen]⟩
    | succ m ih =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval354_140 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf354LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_succ : regs₁.getD 3 0 = m + 1 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf354LogStep_of_decnz_succ (regs := regs₁) hev10 hr3_succ
      obtain ⟨s₃, hs₃, hsteps₃, _⟩ := subEval354_94 (P ++ [1] ++ [1] ++ [0]) hP110 (regs₁.set 3 m) (by simp [regs₁, hlen])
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
      have hstep_jmp := zf354LogStep_of_jump (regs := regs₂) hev21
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
      have hc1 := zf354LogNSteps_bind_eq hsteps₀ (step_zf354LogNSteps hstep1 hsteps₃)
      exact ⟨(s₀ + (s₃ + 1)) + (s_ih + 1), by omega,
        zf354LogNSteps_bind_eq hc1 (step_zf354LogNSteps hstep_jmp hsteps_ih), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 2 0 + regs.getD 3 0) regs hlen rfl

/-- Left-associated `unpair(scratch1, scratch2, rin)` (`110` for `rin = 0`, `111` for `rin = 3`),
eliminating `6.continue.3`. -/
theorem subEval354_unpair_left {q q_dec : Fin 354} (rin : ℕ)
    (hrin : rin < 10) (hne8 : rin ≠ 8) (hne9 : rin ≠ 9) (hq : 63 ≤ q.val)
    (htr0 : zf354Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState354 q_dec = true) (hdec : isLeafInc354 q_dec = false)
    (hlr : logLeafReg354 q_dec = rin)
    (htr1 : zf354Trans q 1 = some (1, .right, 100)) :
    SubEval354 q (regUnpairGen 8 9 rin) := by
  intro P hP
  have hP1 := walkReach354_snoc hP hq htr1
  have hP10 := walkReach354_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach354_snoc hP10 (by decide) (b := 1) rfl
  have hP11 := walkReach354_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach354_snoc hP11 (by decide) (b := 0) rfl
  have hev0 : evalStack354 (trimZeros P) = .decnz rin (P ++ [1]) (retStack P) := by
    rw [evalStack354_trimZeros, evalStack354_leaf0 hP hq htr0 hleaf]; simp [hdec, hlr]
  have hev100 : evalStack354 (P ++ [1]) = .inc 8 (P ++ [1] ++ [0] ++ [1]) := by
    have h1 := evalStack354_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack354_trimZeros (P ++ [1] ++ [0]), trimZeros_append_zero, trimZeros_append_one] at h1
    exact h1
  have hev101 : evalStack354 (P ++ [1] ++ [0] ++ [1]) =
      .decnz 9 (P ++ [1] ++ [0] ++ [1] ++ [1]) (P ++ [1] ++ [1]) := by
    have h1 := evalStack354_leaf0 hP101 (by decide) rfl (by decide)
    rw [retStack_append_one, retStack_append_zero] at h1
    exact h1
  have hev1011 : evalStack354 (P ++ [1] ++ [0] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P ++ [1] ++ [0] ++ [1]) (k := 2) (by decide) hP101 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev111 : evalStack354 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack354_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (z : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD rin 0 = z →
      ∃ s ≥ 1, zf354LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, regUnpairGen 8 9 rin regs⟩ ∧
        (regUnpairGen 8 9 rin regs).length = 10 := by
    intro z; induction z with
    | zero =>
      intro regs hlen hz
      have hstep := zf354LogStep_of_decnz_zero hev0 hz
      have hset : regUnpairGen 8 9 rin regs = regs := by
        unfold regUnpairGen; rw [hz]; dsimp [unpairLoop]
        rw [set_eq_self_of_getD_eq hz, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf354LogStep_one hstep, hlen⟩
    | succ z ih =>
      intro regs hlen hz
      have hstep1 := zf354LogStep_of_decnz_succ hev0 hz
      let regs₁ := (regs.set rin z).set 8 (regs.getD 8 0 + 1)
      have hstep2 : zf354LogStep ⟨P ++ [1], regs.set rin z⟩ =
          some ⟨P ++ [1] ++ [0] ++ [1], regs₁⟩ := by
        rw [zf354LogStep_of_inc hev100, getD_set_ne _ _ hne8]
      have hr9_1 : regs₁.getD 9 0 = regs.getD 9 0 := by
        dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ hne9]
      rcases hy : regs.getD 9 0 with _ | y
      · have hstep3 := zf354LogStep_of_decnz_zero (regs := regs₁) hev101 (by rw [hr9_1, hy])
        obtain ⟨sm, hsm, hsteps_m, _⟩ := subEval354_132 (P ++ [1] ++ [1] ++ [0]) hP110 regs₁ (by simp [regs₁, hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_m
        dsimp only at hsteps_m
        let regs₂ := ((regs.set rin z).set 8 0).set 9 (regs.getD 8 0 + 1)
        have hm_eq : (regs₁.set 8 0).set 9 (regs₁.getD 9 0 + regs₁.getD 8 0) = regs₂ := by
          rw [hr9_1, hy, Nat.zero_add]; dsimp [regs₁, regs₂]
          rw [getD_set_self _ 8 _ (by simp; omega), List.set_set]
        rw [hm_eq] at hsteps_m
        have hstep_jmp := zf354LogStep_of_jump (regs := regs₂) hev111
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
        have hc1 := step_zf354LogNSteps hstep1 (step_zf354LogNSteps hstep2 (step_zf354LogNSteps hstep3 hsteps_m))
        exact ⟨(sm + 3) + (s_ih + 1), by omega,
          zf354LogNSteps_bind_eq hc1 (step_zf354LogNSteps hstep_jmp hsteps_ih), by simp [regUnpairGen, hlen]⟩
      · have hstep3 := zf354LogStep_of_decnz_succ (regs := regs₁) hev101 (by rw [hr9_1, hy])
        let regs₂ := regs₁.set 9 y
        have hstep_jmp := zf354LogStep_of_jump (regs := regs₂) hev1011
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
          step_zf354LogNSteps hstep1 (step_zf354LogNSteps hstep2
            (step_zf354LogNSteps hstep3 (step_zf354LogNSteps hstep_jmp hsteps_ih))),
          by simp [regUnpairGen, hlen]⟩
  intro regs hlen; exact hloop (regs.getD rin 0) regs hlen rfl

theorem subEval354_103 : SubEval354 103 (regUnpairGen 8 9 0) :=
  subEval354_unpair_left 0 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval354_104 : SubEval354 104 (regUnpairGen 8 9 3) :=
  subEval354_unpair_left 3 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval354_90 : SubEval354 90 reg289Op := by
  unfold reg289Op
  exact subEval354_seq (by decide) rfl rfl subEval354_104 subEval354_138

def regCparam2Ge1Op (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 > 0 then
    ((reg289Op regs).set 8 0).set 6 ((reg289Op regs).getD 8 0)
  else regs

def regCparam3Ge1Op (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 > 0 then
    ((reg289Op regs).set 8 0).set 7 ((reg289Op regs).getD 8 0)
  else regs

theorem subEval354_67 : SubEval354 67 (fun regs => reg289Op (regs.set 4 (regs.getD 4 0 + 1))) :=
  subEval354_seq (by decide) rfl rfl (subEval354_leaf_inc (q := 30) (by decide) (by decide)) subEval354_90

theorem subEval354_64 (Q : List (Fin 2)) (hQ : walkReach354 353 Q = some 64)
    (regs : List ℕ) (hlen : regs.length = 10) :
    ∃ s ≥ 1,
      zf354LogNSteps s ⟨trimZeros Q, regs⟩ =
        some ⟨if regs.getD 4 0 > 0 then retStack Q else (popBreakRev 1 Q.reverse).reverse,
              if regs.getD 4 0 > 0 then reg289Op regs else regs⟩ ∧
      (if regs.getD 4 0 > 0 then reg289Op regs else regs).length = 10 := by
  have hQ0 := walkReach354_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach354_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach354_snoc hQ01 (by decide) (b := 0) rfl
  have hev0 : evalStack354 (trimZeros Q) = .decnz 4 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack354_trimZeros, evalStack354_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev_brk : evalStack354 (Q ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse :=
    evalStack354_break1 (k := 1) (by decide) hQ (by decide) rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
    exact ⟨2, by omega, step_zf354LogNSteps (zf354LogStep_of_decnz_zero hev0 hv)
      (zf354LogStep_one (zf354LogStep_of_jump hev_brk)), hlen⟩
  · simp only [gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte]
    have h1 := zf354LogStep_of_decnz_succ hev0 hv
    have hv' : (regs.set 4 v).getD 4 0 = v := getD_set_self regs 4 v (by omega)
    obtain ⟨s, hs, hsteps_69, hlen_69⟩ := subEval354_67 (Q ++ [0] ++ [1] ++ [0]) hQ010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_69
    dsimp only at hsteps_69 hlen_69
    have hrestore : (regs.set 4 v).set 4 ((regs.set 4 v).getD 4 0 + 1) = regs := by
      rw [hv', List.set_set, set_eq_self_of_getD_eq hv]
    rw [hrestore] at hsteps_69 hlen_69
    have hev_ret : evalStack354 (Q ++ [0] ++ [1] ++ [1]) = .jump (retStack Q) := by
      have h := evalStack354_break1 (P := Q ++ [0] ++ [1]) (k := 1) (by decide) hQ01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf354LogStep_of_jump (regs := reg289Op regs) hev_ret
    exact ⟨s + 2, by omega, step_zf354LogNSteps h1
      (zf354LogNSteps_bind_eq hsteps_69 (zf354LogStep_one h3)), hlen_69⟩

theorem subEval354_68 : SubEval354 68 regCparam2Ge1Op := by
  refine (subEval354_cond (cond := fun regs => regs.getD 4 0 > 0) (by decide) rfl rfl subEval354_64 subEval354_69).congr ?_
  intro regs _hlen; unfold regCparam2Ge1Op; split_ifs <;> rfl

theorem subEval354_70 : SubEval354 70 regCparam3Ge1Op := by
  refine (subEval354_cond (cond := fun regs => regs.getD 4 0 > 0) (by decide) rfl rfl subEval354_64 subEval354_71).congr ?_
  intro regs _hlen; unfold regCparam3Ge1Op; split_ifs <;> rfl

/-- `select().1` (State `96`): if `axiomcode = 0`, moves `scratch1` (`8`) to `topwff` (`2`);
otherwise decrements `axiomcode` (`4`) and clears `scratch1` (`8`). -/
def regSelect1Op354 (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 = 0 then
    (regs.set 8 0).set 2 (regs.getD 8 0)
  else
    (regs.set 4 (regs.getD 4 0 - 1)).set 8 0

theorem subEval354_96 : SubEval354 96 regSelect1Op354 := by
  intro P hP regs hlen
  unfold regSelect1Op354
  have hP0 := walkReach354_snoc hP (by decide) (b := 0) rfl
  have hP01 := walkReach354_snoc hP0 (by decide) (b := 1) rfl
  have hP010 := walkReach354_snoc hP01 (by decide) (b := 0) rfl
  have hP1 := walkReach354_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack354 (trimZeros P) = .decnz 4 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack354_trimZeros, evalStack354_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf354LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps_78, hlen_78⟩ := subEval354_72 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps_78
    exact ⟨s + 1, by omega, step_zf354LogNSteps h1 hsteps_78, hlen_78⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf354LogStep_of_decnz_succ hev0 hv
    obtain ⟨s, hs, hsteps_131, _⟩ := subEval354_121 (P ++ [0] ++ [1] ++ [0]) hP010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_131
    have hev_brk : evalStack354 (P ++ [0] ++ [1] ++ [1]) = .jump (retStack P) := by
      have h := evalStack354_break1 (P := P ++ [0] ++ [1]) (k := 1) (by decide) hP01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf354LogStep_of_jump (regs := (regs.set 4 v).set 8 0) hev_brk
    exact ⟨s + 2, by omega, step_zf354LogNSteps h1 (zf354LogNSteps_bind_eq hsteps_131 (zf354LogStep_one h3)), by simp [hlen]⟩

/-- `if_eq().n_097.0` (State `73`) without `6.break.2`: zeroes `scratch2` (`9`) and `scratch3` (`10`),
returning normally to `retStack Q` iff equal, else breaking 1 level via `83 -> 84 -> 85 -> 61`. -/
def dirtyRem (p2 sc2 : ℕ) : ℕ :=
  if p2 ≤ sc2 then 0 else p2 - sc2 - 1

def regIfEq62Op (regs : List ℕ) : List ℕ :=
  let regs₁ := (regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) (regs.getD 9 0))
  if regs.getD 9 0 = regs.getD 6 0 then regs₁.set 2 0 else regs₁

def regIfEq88Op (regs : List ℕ) : List ℕ :=
  let regs₁ := (regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) (regs.getD 9 0))
  if regs.getD 9 0 = regs.getD 6 0 then reg299Op regs₁ else regs₁

theorem subEval354_73 (Q : List (Fin 2)) (hQ : walkReach354 353 Q = some 73)
    (regs : List ℕ) (hlen : regs.length = 10) :
    ∃ s ≥ 1,
      zf354LogNSteps s ⟨trimZeros Q, regs⟩ =
        some ⟨if regs.getD 9 0 = regs.getD 6 0 then retStack Q
              else (popBreakRev 1 Q.reverse).reverse,
              (regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) (regs.getD 9 0))⟩ ∧
      ((regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) (regs.getD 9 0))).length = 10 := by
  have hQ0 := walkReach354_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach354_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach354_snoc hQ01 (by decide) (b := 0) rfl
  have hQ011 := walkReach354_snoc hQ01 (by decide) (b := 1) rfl
  have hQ0110 := walkReach354_snoc hQ011 (by decide) (b := 0) rfl
  have hQ1 := walkReach354_snoc hQ (by decide) (b := 1) rfl
  have hev74 : evalStack354 (trimZeros Q) = .decnz 9 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack354_trimZeros, evalStack354_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev76 : evalStack354 (Q ++ [0] ++ [1]) = .decnz 6 (Q ++ [0] ++ [1] ++ [0] ++ [1]) (Q ++ [0] ++ [1] ++ [1]) := by
    have h := evalStack354_leaf0 hQ010 (by decide) rfl (by decide)
    rw [← evalStack354_trimZeros (Q ++ [0] ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev76_cont : evalStack354 (Q ++ [0] ++ [1] ++ [0] ++ [1]) = .jump (trimZeros Q) := by
    have h := evalStack354_continue1 (P := Q ++ [0] ++ [1] ++ [0]) (k := 1) (by decide) hQ010 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev77_inc : evalStack354 (Q ++ [0] ++ [1] ++ [1] ++ [1]) = .inc 6 (Q ++ [1]) := by
    have h := evalStack354_leaf1_inc hQ011 (by decide) rfl (by decide) (by decide)
    rw [retStack_append_one, retStack_append_one, retStack_append_zero] at h
    exact h
  have hev78 : evalStack354 (Q ++ [1]) = .decnz 6 (Q ++ [1] ++ [1]) (retStack Q) := by
    rw [evalStack354_leaf0 hQ1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev78_brk : evalStack354 (Q ++ [1] ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse := by
    have h := evalStack354_break1 (P := Q ++ [1]) (k := 1) (by decide) hQ1 (by decide) rfl
    simpa using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD 9 0 = v →
      ∃ s ≥ 1,
        zf354LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if v = regs.getD 6 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) v)⟩ ∧
        ((regs.set 9 0).set 6 (dirtyRem (regs.getD 6 0) v)).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have h1 := zf354LogStep_of_decnz_zero hev74 hv
      rcases hw : regs.getD 6 0 with _ | w
      · simp only [dirtyRem, Nat.le_refl, ↓reduceIte]
        have h2 := zf354LogStep_of_decnz_zero hev78 hw
        rw [set_eq_self_of_getD_eq hv, set_eq_self_of_getD_eq hw]
        exact ⟨2, by omega, step_zf354LogNSteps h1 (zf354LogStep_one h2), hlen⟩
      · have hne : 0 ≠ w + 1 := by omega
        have hrem : dirtyRem (w + 1) 0 = w := by simp [dirtyRem]
        simp only [hne, hrem, ↓reduceIte]
        have h2 := zf354LogStep_of_decnz_succ hev78 hw
        have h3 := zf354LogStep_of_jump (regs := regs.set 6 w) hev78_brk
        rw [set_eq_self_of_getD_eq hv]
        exact ⟨3, by omega, step_zf354LogNSteps h1 (step_zf354LogNSteps h2 (zf354LogStep_one h3)), by simp [hlen]⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf354LogStep_of_decnz_succ hev74 hv
      rcases hw : regs.getD 6 0 with _ | w
      · have hne : v + 1 ≠ 0 := by omega
        have hrem : dirtyRem 0 (v + 1) = 0 := by simp [dirtyRem]
        simp only [hne, hrem, ↓reduceIte]
        have hw' : (regs.set 9 v).getD 6 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf354LogStep_of_decnz_zero hev76 hw'
        obtain ⟨s1, hs1, hsteps_135, _⟩ := subEval354_135 (Q ++ [0] ++ [1] ++ [1] ++ [0]) hQ0110 (regs.set 9 v) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_135
        dsimp only at hsteps_135; rw [List.set_set] at hsteps_135
        have h3 := zf354LogStep_of_inc (regs := regs.set 9 0) hev77_inc
        have hw0 : (regs.set 9 0).getD 6 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        rw [hw0, Nat.zero_add] at h3
        have hw1 : ((regs.set 9 0).set 6 1).getD 6 0 = 1 := getD_set_self _ 6 1 (by simp [hlen])
        have h4 := zf354LogStep_of_decnz_succ (regs := (regs.set 9 0).set 6 1) hev78 hw1
        rw [List.set_set] at h4
        have h5 := zf354LogStep_of_jump (regs := (regs.set 9 0).set 6 0) hev78_brk
        have hc := step_zf354LogNSteps h1 (step_zf354LogNSteps h2
          (zf354LogNSteps_bind_eq hsteps_135 (step_zf354LogNSteps h3
            (step_zf354LogNSteps h4 (zf354LogStep_one h5)))))
        exact ⟨_, by omega, hc, by simp [hlen]⟩
      · have hw' : (regs.set 9 v).getD 6 0 = w + 1 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf354LogStep_of_decnz_succ hev76 hw'
        let regs₁ := (regs.set 9 v).set 6 w
        have h3 := zf354LogStep_of_jump (regs := regs₁) hev76_cont
        have hv₁ : regs₁.getD 9 0 = v := by
          dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_self regs 9 v (by omega)]
        have hw₁ : regs₁.getD 6 0 = w := getD_set_self (regs.set 9 v) 6 w (by simp [hlen])
        obtain ⟨s, hs, hsteps_ih, _⟩ := ih regs₁ (by simp [regs₁, hlen]) hv₁
        have hrem : dirtyRem w v = dirtyRem (w + 1) (v + 1) := by
          unfold dirtyRem; split_ifs <;> omega
        have hset_eq : (regs₁.set 9 0).set 6 (dirtyRem w v) = (regs.set 9 0).set 6 (dirtyRem (w + 1) (v + 1)) := by
          dsimp only [regs₁]
          rw [set_comm_of_ne (regs.set 9 v) w 0 (by decide), List.set_set, List.set_set, hrem]
        have heq_iff : (v = w) ↔ (v + 1 = w + 1) := ⟨congrArg (· + 1), Nat.succ.inj⟩
        rw [hw₁, hset_eq] at hsteps_ih
        have hcond : (if v = w then retStack Q else (popBreakRev 1 Q.reverse).reverse) =
            (if v + 1 = w + 1 then retStack Q else (popBreakRev 1 Q.reverse).reverse) := by simp only [heq_iff]
        rw [hcond] at hsteps_ih
        exact ⟨s + 3, by omega,
          step_zf354LogNSteps h1 (step_zf354LogNSteps h2 (step_zf354LogNSteps h3 hsteps_ih)), by simp [hlen]⟩
  exact hloop (regs.getD 9 0) regs hlen rfl

theorem subEval354_79 : SubEval354 79 regIfEq62Op :=
  subEval354_cond (cond := fun regs => regs.getD 9 0 = regs.getD 6 0) (by decide) rfl rfl subEval354_73 subEval354_139

theorem subEval354_80 : SubEval354 80 regIfEq88Op :=
  subEval354_cond (cond := fun regs => regs.getD 9 0 = regs.getD 6 0) (by decide) rfl rfl subEval354_73 subEval354_95

theorem subEval354_84 : SubEval354 84 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)) := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_124 (subEval354_leaf_inc (q := 32) (by decide) (by decide))).congr ?_
  intro regs hlen
  change ((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).set 1
    (((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).getD 1 0 + 1) =
    (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)
  rw [getD_set_self _ 1 _ (by simp [hlen]), List.set_set]

theorem subEval354_83 : SubEval354 83 reg97Op := by
  refine (subEval354_seq (by decide) rfl rfl subEval354_111 subEval354_84).congr ?_
  intro regs _hlen
  unfold reg97Op
  simp only [set_comm_of_ne _ _ _ (by decide : (0 : ℕ) ≠ 8)]

theorem subEval354_81 : SubEval354 81 reg95Op := by
  intro P hP regs hlen
  unfold reg95Op
  have hP0 := walkReach354_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach354_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack354 (trimZeros P) = .decnz 0 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack354_trimZeros, evalStack354_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 0 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf354LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps, hlen'⟩ := subEval354_83 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps
    exact ⟨s + 1, by omega, step_zf354LogNSteps h1 hsteps, hlen'⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf354LogStep_of_decnz_succ hev0 hv
    have hev_brk : evalStack354 (P ++ [0] ++ [1]) = .jump (retStack P) := by
      have h := evalStack354_break1 (P := P ++ [0]) (k := 1) (by decide) hP0 (by decide) rfl
      simpa [retStack] using h
    exact ⟨2, by omega, step_zf354LogNSteps h1 (zf354LogStep_one (zf354LogStep_of_jump hev_brk)), by simp [hlen]⟩

/-! ### 5.3 Binary Call-Tree Flattening (`BTree354`) & Clause Dispatch (`zf354ClauseDispatch`) -/

def evalOp354 (q : Fin 354) : List ℕ → List ℕ :=
  match q.val with
  | 46 => fun regs => regs.set 2 (regs.getD 2 0 + 1)
  | 68 => regCparam2Ge1Op
  | 69 => fun regs => (regs.set 8 0).set 6 (regs.getD 8 0)
  | 70 => regCparam3Ge1Op
  | 71 => fun regs => (regs.set 8 0).set 7 (regs.getD 8 0)
  | 79 => regIfEq62Op
  | 80 => regIfEq88Op
  | 81 => reg95Op
  | 89 => fun regs => regs.set 2 (regs.getD 2 0 + 2)
  | 90 => reg289Op
  | 91 => regPairOp 8 2 3
  | 95 => reg299Op
  | 96 => regSelect1Op354
  | 103 => regUnpairGen 8 9 0
  | 104 => regUnpairGen 8 9 3
  | 110 => fun regs => regs.set 4 0
  | 113 => fun regs => regs.set 5 0
  | 115 => fun regs => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)
  | 117 => fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 119 => fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 120 => fun regs => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 122 => fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)
  | 126 => fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)
  | 128 => fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)
  | 130 => fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)
  | 133 => fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)
  | 134 => fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)
  | 136 => fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)
  | 138 => fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)
  | 142 => fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)
  | 144 => fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)
  | _ => id

def evalList354 (L : List (Fin 354)) (regs : List ℕ) : List ℕ :=
  L.foldl (fun r q => evalOp354 q r) regs

theorem evalList354_append (L₁ L₂ : List (Fin 354)) (regs : List ℕ) :
    evalList354 (L₁ ++ L₂) regs = evalList354 L₂ (evalList354 L₁ regs) := by
  simp [evalList354, List.foldl_append]

def isEvalLeaf354 (q : Fin 354) : Bool :=
  q.val == 46 || q.val == 68 || q.val == 69 || q.val == 70 || q.val == 71 || q.val == 79 || q.val == 80 || q.val == 81 || q.val == 89 || q.val == 90 || q.val == 91 || q.val == 95 || q.val == 96 || q.val == 103 || q.val == 104 || q.val == 110 || q.val == 113 || q.val == 115 || q.val == 117 || q.val == 119 || q.val == 120 || q.val == 122 || q.val == 126 || q.val == 128 || q.val == 130 || q.val == 133 || q.val == 134 || q.val == 136 || q.val == 138 || q.val == 142 || q.val == 144

theorem subEval354_evalOp354 {q : Fin 354} (hok : isEvalLeaf354 q = true) :
    SubEval354 q (evalOp354 q) := by
  have hmem : q.val = 46 ∨ q.val = 68 ∨ q.val = 69 ∨ q.val = 70 ∨ q.val = 71 ∨ q.val = 79 ∨ q.val = 80 ∨ q.val = 81 ∨ q.val = 89 ∨ q.val = 90 ∨ q.val = 91 ∨ q.val = 95 ∨ q.val = 96 ∨ q.val = 103 ∨ q.val = 104 ∨ q.val = 110 ∨ q.val = 113 ∨ q.val = 115 ∨ q.val = 117 ∨ q.val = 119 ∨ q.val = 120 ∨ q.val = 122 ∨ q.val = 126 ∨ q.val = 128 ∨ q.val = 130 ∨ q.val = 133 ∨ q.val = 134 ∨ q.val = 136 ∨ q.val = 138 ∨ q.val = 142 ∨ q.val = 144 := by
    revert hok; revert q; decide
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have : q = 46 := by ext; exact h
    subst this; exact subEval354_leaf_inc (q := 46) (by decide) (by decide)
  · have : q = 68 := by ext; exact h
    subst this; exact subEval354_68
  · have : q = 69 := by ext; exact h
    subst this; exact subEval354_69
  · have : q = 70 := by ext; exact h
    subst this; exact subEval354_70
  · have : q = 71 := by ext; exact h
    subst this; exact subEval354_71
  · have : q = 79 := by ext; exact h
    subst this; exact subEval354_79
  · have : q = 80 := by ext; exact h
    subst this; exact subEval354_80
  · have : q = 81 := by ext; exact h
    subst this; exact subEval354_81
  · have : q = 89 := by ext; exact h
    subst this; exact subEval354_89
  · have : q = 90 := by ext; exact h
    subst this; exact subEval354_90
  · have : q = 91 := by ext; exact h
    subst this; exact subEval354_91
  · have : q = 95 := by ext; exact h
    subst this; exact subEval354_95
  · have : q = 96 := by ext; exact h
    subst this; exact subEval354_96
  · have : q = 103 := by ext; exact h
    subst this; exact subEval354_103
  · have : q = 104 := by ext; exact h
    subst this; exact subEval354_104
  · have : q = 110 := by ext; exact h
    subst this; exact subEval354_110
  · have : q = 113 := by ext; exact h
    subst this; exact subEval354_113
  · have : q = 115 := by ext; exact h
    subst this; exact subEval354_115
  · have : q = 117 := by ext; exact h
    subst this; exact subEval354_117
  · have : q = 119 := by ext; exact h
    subst this; exact subEval354_119
  · have : q = 120 := by ext; exact h
    subst this; exact subEval354_120
  · have : q = 122 := by ext; exact h
    subst this; exact subEval354_122
  · have : q = 126 := by ext; exact h
    subst this; exact subEval354_126
  · have : q = 128 := by ext; exact h
    subst this; exact subEval354_128
  · have : q = 130 := by ext; exact h
    subst this; exact subEval354_130
  · have : q = 133 := by ext; exact h
    subst this; exact subEval354_133
  · have : q = 134 := by ext; exact h
    subst this; exact subEval354_134
  · have : q = 136 := by ext; exact h
    subst this; exact subEval354_136
  · have : q = 138 := by ext; exact h
    subst this; exact subEval354_138
  · have : q = 142 := by ext; exact h
    subst this; exact subEval354_142
  · have : q = 144 := by ext; exact h
    subst this; exact subEval354_144

inductive BTree354 where
  | leaf (q : Fin 354)
  | node (q : Fin 354) (l r : BTree354)

def BTree354.root : BTree354 → Fin 354
  | .leaf q => q
  | .node q _ _ => q

def BTree354.flat : BTree354 → List (Fin 354)
  | .leaf q => [q]
  | .node _ l r => l.flat ++ r.flat

def BTree354.rightDepth : BTree354 → ℕ
  | .leaf _ => 0
  | .node _ _ r => r.rightDepth + 1

def BTree354.fullOk : BTree354 → Bool
  | .leaf q => isEvalLeaf354 q
  | .node q l r =>
    decide (63 ≤ q.val) &&
    decide (zf354Trans q 0 = some (0, .right, l.root)) &&
    decide (zf354Trans q 1 = some (1, .right, r.root)) &&
    l.fullOk && r.fullOk

def BTree354.rightmostOk : BTree354 → Bool
  | .leaf q => decide (q.val = 85)
  | .node q l r =>
    decide (63 ≤ q.val) &&
    decide (zf354Trans q 0 = some (0, .right, l.root)) &&
    decide (zf354Trans q 1 = some (1, .right, r.root)) &&
    l.fullOk && r.rightmostOk

theorem BTree354.eval_full (t : BTree354) (hok : t.fullOk = true) :
    SubEval354 t.root (evalList354 t.flat) := by
  induction t with
  | leaf q =>
    exact (subEval354_evalOp354 hok).congr (fun _ _ => rfl)
  | node q l r ihl ihr =>
    simp only [BTree354.fullOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    exact (subEval354_seq hq h0 h1 (ihl hl) (ihr hr)).congr
      (fun regs _ => (evalList354_append l.flat r.flat regs).symm)

theorem BTree354.eval_rightmost (t : BTree354) (hok : t.rightmostOk = true) :
    ∀ (Q : List (Fin 2)), walkReach354 353 Q = some t.root →
      ∀ (regs : List ℕ), regs.length = 10 →
        ∃ s, zf354LogNSteps s ⟨trimZeros Q, regs⟩ =
              some ⟨trimZeros (Q ++ List.replicate t.rightDepth 1),
                    evalList354 t.flat.dropLast regs⟩ ∧
            (evalList354 t.flat.dropLast regs).length = 10 := by
  induction t with
  | leaf q =>
    intro Q _ regs hlen
    exact ⟨0, by simp [BTree354.rightDepth, BTree354.flat, evalList354, zf354LogNSteps], hlen⟩
  | node q l r _ ihr =>
    simp only [BTree354.rightmostOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    have hr_ne : r.flat ≠ [] := by
      clear * -; induction r with
      | leaf _ => simp [BTree354.flat]
      | node _ _ _ _ ih => simp [BTree354.flat, ih]
    intro Q hQ regs hlen
    have hQ0 := walkReach354_snoc hQ hq h0
    have hQ1 := walkReach354_snoc hQ hq h1
    obtain ⟨s₁, _, hsteps₁, hlen₁⟩ := BTree354.eval_full l hl (Q ++ [0]) hQ0 regs hlen
    rw [trimZeros_append_zero, retStack_append_zero] at hsteps₁
    obtain ⟨s₂, hsteps₂, hlen₂⟩ := ihr hr (Q ++ [1]) hQ1 (evalList354 l.flat regs) hlen₁
    rw [trimZeros_append_one] at hsteps₂
    have hdrop : (l.flat ++ r.flat).dropLast = l.flat ++ r.flat.dropLast :=
      List.dropLast_append_of_ne_nil hr_ne
    have hrep : Q ++ [1] ++ List.replicate r.rightDepth 1 =
        Q ++ List.replicate (r.rightDepth + 1) 1 := by
      rw [List.append_assoc]; congr 1
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · rw [BTree354.flat, hdrop, evalList354_append, BTree354.rightDepth, ← hrep]
      exact zf354LogNSteps_bind_eq hsteps₁ hsteps₂
    · rw [BTree354.flat, hdrop, evalList354_append]; exact hlen₂

def buildTree354 : ℕ → Fin 354 → BTree354
  | 0, q => .leaf q
  | fuel + 1, q =>
    if q.val < 145 then .leaf q
    else
      match zf354Trans q 0, zf354Trans q 1 with
      | some (_, _, q0), some (_, _, q1) =>
        .node q (buildTree354 fuel q0) (buildTree354 fuel q1)
      | _, _ => .leaf q

def tree354 : BTree354 := buildTree354 50 353

set_option maxHeartbeats 0 in
-- Kernel verification of the 209-node binary call tree against `zf354Trans`.
theorem tree354_rightmostOk : tree354.rightmostOk = true := by
  decide

theorem tree354_root : tree354.root = 353 := rfl
theorem tree354_rightDepth : tree354.rightDepth = 4 := by decide

/-- 10-register layout (`[pl, np, top, stk, ac, p1, p2, p3, 0, 0]`, `scratch3` eliminated). -/
def wffStateToRegs10 (pl np : ℕ) (s : WffState) : List ℕ :=
  [pl, np, s.topwff, s.wffstack, s.axiomcode, s.param1, s.param2, s.param3, 0, 0]

def WffList354 (L : List (Fin 354)) (f : WffState → WffState) : Prop :=
  ∀ pl np s, evalList354 L (wffStateToRegs10 pl np s) = wffStateToRegs10 pl np (f s)

theorem wffList354_append {L₁ L₂ : List (Fin 354)} {f₁ f₂ f : WffState → WffState}
    (h₁ : WffList354 L₁ f₁) (h₂ : WffList354 L₂ f₂)
    (heq : (fun s => f₂ (f₁ s)) = f := by rfl) :
    WffList354 (L₁ ++ L₂) f := by
  subst heq; intro pl np s
  rw [evalList354_append, h₁, h₂]

def L354_cons : List (Fin 354) := [104, 144, 133, 91, 133, 138]
theorem wffList354_cons : WffList354 L354_cons rpnCons := by
  intro pl np s
  simp [L354_cons, evalList354, evalOp354, regUnpairGen, regPairOp, wffStateToRegs10, rpnCons,
    unpairLoop_zero_zero, pairLoop_eq_cantorPair]

def L354_304 : List (Fin 354) := [91, 134]
theorem wffList354_304 : WffList354 L354_304 (rpnVk 0) := by
  intro pl np s
  simp [L354_304, evalList354, evalOp354, regPairOp, wffStateToRegs10, rpnVk, pairLoop_eq_cantorPair]

def L354_319 : List (Fin 354) := L354_304 ++ [46]
theorem wffList354_319 : WffList354 L354_319 (rpnVk 1) := by
  intro pl np s; rw [L354_319, evalList354_append, wffList354_304]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnVk]

def L354_320 : List (Fin 354) := L354_304 ++ [89]
theorem wffList354_320 : WffList354 L354_320 (rpnVk 2) := by
  intro pl np s; rw [L354_320, evalList354_append, wffList354_304]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnVk]

def L354_321 : List (Fin 354) := L354_319 ++ [89]
theorem wffList354_321 : WffList354 L354_321 (rpnVk 3) := by
  intro pl np s; rw [L354_321, evalList354_append, wffList354_319]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnVk]

def L354_322 : List (Fin 354) := L354_320 ++ [89]
theorem wffList354_322 : WffList354 L354_322 (rpnVk 4) := by
  intro pl np s; rw [L354_322, evalList354_append, wffList354_320]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnVk]

def L354_392 : List (Fin 354) := L354_321 ++ L354_cons
theorem wffList354_392 : WffList354 L354_392 rpnWn :=
  wffList354_append wffList354_321 wffList354_cons

def L354_329 : List (Fin 354) := L354_cons ++ L354_304 ++ L354_cons
theorem wffList354_329 : WffList354 L354_329 rpnWeq :=
  wffList354_append (wffList354_append wffList354_cons wffList354_304) wffList354_cons

def L354_327 : List (Fin 354) := L354_cons ++ L354_319 ++ L354_cons
theorem wffList354_327 : WffList354 L354_327 rpnWel :=
  wffList354_append (wffList354_append wffList354_cons wffList354_319) wffList354_cons

def L354_390 : List (Fin 354) := L354_cons ++ L354_320 ++ L354_cons
theorem wffList354_390 : WffList354 L354_390 rpnWim :=
  wffList354_append (wffList354_append wffList354_cons wffList354_320) wffList354_cons

def L354_325 : List (Fin 354) := L354_cons ++ L354_322 ++ L354_cons
theorem wffList354_325 : WffList354 L354_325 rpnWal :=
  wffList354_append (wffList354_append wffList354_cons wffList354_322) wffList354_cons

def L354_331 : List (Fin 354) := L354_392 ++ L354_325 ++ L354_392
theorem wffList354_331 : WffList354 L354_331 rpnWex :=
  wffList354_append (wffList354_append wffList354_392 wffList354_325) wffList354_392

def L354_323 : List (Fin 354) := L354_392 ++ L354_390 ++ L354_392
theorem wffList354_323 : WffList354 L354_323 rpnWa :=
  wffList354_append (wffList354_append wffList354_392 wffList354_390) wffList354_392

def L354_298 : List (Fin 354) := L354_304 ++ [95]
theorem wffList354_298 : WffList354 L354_298 rpnPar1 := by
  intro pl np s; rw [L354_298, evalList354_append, wffList354_304]
  simp [evalList354, evalOp354, reg299Op, wffStateToRegs10, rpnPar1, rpnVk]

def L354_300 : List (Fin 354) := L354_304 ++ [117, 128]
theorem wffList354_300 : WffList354 L354_300 rpnPar2 := by
  intro pl np s; rw [L354_300, evalList354_append, wffList354_304]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnPar2, rpnVk]

def L354_302 : List (Fin 354) := L354_304 ++ [119, 130]
theorem wffList354_302 : WffList354 L354_302 rpnPar3 := by
  intro pl np s; rw [L354_302, evalList354_append, wffList354_304]
  simp [evalList354, evalOp354, wffStateToRegs10, rpnPar3, rpnVk]

def rpnCparam2Ge1 (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    ⟨s.topwff, u.2, s.axiomcode, s.param1, u.1, s.param3⟩
  else s

def rpnCparam3Ge1 (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    ⟨s.topwff, u.2, s.axiomcode, s.param1, s.param2, u.1⟩
  else s

def L354_79_ge1 : List (Fin 354) := [68]
theorem wffList354_79_ge1 : WffList354 L354_79_ge1 rpnCparam2Ge1 := by
  intro pl np s
  simp only [L354_79_ge1, evalList354, List.foldl]
  change regCparam2Ge1Op (wffStateToRegs10 pl np s) = wffStateToRegs10 pl np (rpnCparam2Ge1 s)
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac with
  | zero => simp [regCparam2Ge1Op, wffStateToRegs10, rpnCparam2Ge1]
  | succ ac' =>
    simp [regCparam2Ge1Op, reg289Op, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnCparam2Ge1]

def L354_81_ge1 : List (Fin 354) := [70]
theorem wffList354_81_ge1 : WffList354 L354_81_ge1 rpnCparam3Ge1 := by
  intro pl np s
  simp only [L354_81_ge1, evalList354, List.foldl]
  change regCparam3Ge1Op (wffStateToRegs10 pl np s) = wffStateToRegs10 pl np (rpnCparam3Ge1 s)
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac with
  | zero => simp [regCparam3Ge1Op, wffStateToRegs10, rpnCparam3Ge1]
  | succ ac' =>
    simp [regCparam3Ge1Op, reg289Op, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnCparam3Ge1]

def L354_305 : List (Fin 354) := [90, 96]
theorem wffList354_305 : WffList354 L354_305 rpnSelect := by
  intro pl np s
  simp only [L354_305, evalList354, List.foldl]
  change regSelect1Op354 (reg289Op (wffStateToRegs10 pl np s)) = wffStateToRegs10 pl np (rpnSelect s)
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac <;>
    simp [reg289Op, regSelect1Op354, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnSelect]

abbrev rpn276Ge1 (s : WffState) : WffState := rpnCparam3Ge1 (rpnSelect s)
def L354_276_ge1 : List (Fin 354) := L354_305 ++ L354_81_ge1
theorem wffList354_276_ge1 : WffList354 L354_276_ge1 rpn276Ge1 :=
  wffList354_append wffList354_305 wffList354_81_ge1

def rpnB6aChk10 (s : WffState) : WffState :=
  let top1 := if s.param3 = s.param2 then 0 else s.topwff
  let top2 := if s.param1 = s.param3 then 0 else top1
  ⟨top2, s.wffstack, s.axiomcode, s.param1, dirtyRem s.param3 s.param1, 0⟩

def L354_b6a_chk : List (Fin 354) := [120, 79, 69, 115, 126, 79]
theorem wffList354_b6a_chk : WffList354 L354_b6a_chk rpnB6aChk10 := by
  intro pl np s
  simp only [L354_b6a_chk, evalList354, List.foldl]
  change regIfEq62Op (evalOp354 126 (evalOp354 115 (evalOp354 69
    (regIfEq62Op (evalOp354 120 (wffStateToRegs10 pl np s)))))) =
    wffStateToRegs10 pl np (rpnB6aChk10 s)
  by_cases h1 : s.param3 = s.param2 <;> by_cases h2 : s.param1 = s.param3
  · simp [evalOp354, regIfEq62Op, wffStateToRegs10, rpnB6aChk10, h1, h2]
  · simp [evalOp354, regIfEq62Op, wffStateToRegs10, rpnB6aChk10, h1]
  · simp [evalOp354, regIfEq62Op, wffStateToRegs10, rpnB6aChk10, h1, h2]
  · simp [evalOp354, regIfEq62Op, wffStateToRegs10, rpnB6aChk10, h1, h2]

def rpnDetChk10 (s : WffState) : WffState :=
  ⟨if s.topwff = s.param2 then s.param1 else 0, s.wffstack, s.axiomcode,
   s.param1, dirtyRem s.param2 s.topwff, s.param3⟩

def L354_det_chk : List (Fin 354) := [142, 80]
theorem wffList354_det_chk : WffList354 L354_det_chk rpnDetChk10 := by
  intro pl np s
  simp only [L354_det_chk, evalList354, List.foldl]
  change regIfEq88Op (evalOp354 142 (wffStateToRegs10 pl np s)) =
    wffStateToRegs10 pl np (rpnDetChk10 s)
  by_cases h : s.topwff = s.param2
  · simp [evalOp354, regIfEq88Op, reg299Op, wffStateToRegs10, rpnDetChk10, h]
  · simp [evalOp354, regIfEq88Op, wffStateToRegs10, rpnDetChk10, h]

def L354_277 : List (Fin 354) := L354_319 ++ L354_320
theorem wffList354_277 : WffList354 L354_277 wffOp_277 := wffList354_append wffList354_319 wffList354_320
def L354_266 : List (Fin 354) := L354_298 ++ L354_325
theorem wffList354_266 : WffList354 L354_266 wffOp_266 := wffList354_append wffList354_298 wffList354_325
def L354_265 : List (Fin 354) := L354_319 ++ L354_266
theorem wffList354_265 : WffList354 L354_265 wffOp_265 := wffList354_append wffList354_319 wffList354_266
def L354_258 : List (Fin 354) := L354_329 ++ L354_390
theorem wffList354_258 : WffList354 L354_258 wffOp_258 := wffList354_append wffList354_329 wffList354_390
def L354_257 : List (Fin 354) := L354_319 ++ L354_258
theorem wffList354_257 : WffList354 L354_257 wffOp_257 := wffList354_append wffList354_319 wffList354_258
def L354_270 : List (Fin 354) := L354_325 ++ L354_331
theorem wffList354_270 : WffList354 L354_270 wffOp_270 := wffList354_append wffList354_325 wffList354_331
def L354_280 : List (Fin 354) := L354_319 ++ L354_327
theorem wffList354_280 : WffList354 L354_280 wffOp_280 := wffList354_append wffList354_319 wffList354_327
def L354_263 : List (Fin 354) := L354_320 ++ L354_280
theorem wffList354_263 : WffList354 L354_263 wffOp_263 := wffList354_append wffList354_320 wffList354_280
def L354_249 : List (Fin 354) := L354_320 ++ L354_263
theorem wffList354_249 : WffList354 L354_249 wffOp_249 := wffList354_append wffList354_320 wffList354_263
def L354_287 : List (Fin 354) := L354_304 ++ L354_327
theorem wffList354_287 : WffList354 L354_287 wffOp_287 := wffList354_append wffList354_304 wffList354_327
def L354_264 : List (Fin 354) := L354_321 ++ L354_287
theorem wffList354_264 : WffList354 L354_264 wffOp_264 := wffList354_append wffList354_321 wffList354_287
def L354_278 : List (Fin 354) := L354_323 ++ L354_331
theorem wffList354_278 : WffList354 L354_278 wffOp_278 := wffList354_append wffList354_323 wffList354_331
def L354_240 : List (Fin 354) := L354_265 ++ L354_278
theorem wffList354_240 : WffList354 L354_240 wffOp_240 := wffList354_append wffList354_265 wffList354_278
def L354_239 : List (Fin 354) := L354_264 ++ L354_240
theorem wffList354_239 : WffList354 L354_239 wffOp_239 := wffList354_append wffList354_264 wffList354_240
def L354_238 : List (Fin 354) := L354_321 ++ L354_239
theorem wffList354_238 : WffList354 L354_238 wffOp_238 := wffList354_append wffList354_321 wffList354_239
def L354_248 : List (Fin 354) := L354_263 ++ L354_390
theorem wffList354_248 : WffList354 L354_248 wffOp_248 := wffList354_append wffList354_263 wffList354_390
def L354_281 : List (Fin 354) := L354_390 ++ L354_305
theorem wffList354_281 : WffList354 L354_281 wffOp_281 := wffList354_append wffList354_390 wffList354_305
def L354_267 : List (Fin 354) := L354_281 ++ L354_319
theorem wffList354_267 : WffList354 L354_267 wffOp_267 := wffList354_append wffList354_281 wffList354_319
def L354_285 : List (Fin 354) := L354_320 ++ L354_321
theorem wffList354_285 : WffList354 L354_285 wffOp_285 := wffList354_append wffList354_320 wffList354_321
def L354_245 : List (Fin 354) := L354_267 ++ L354_285
theorem wffList354_245 : WffList354 L354_245 wffOp_245 := wffList354_append wffList354_267 wffList354_285
def L354_247 : List (Fin 354) := L354_327 ++ L354_264
theorem wffList354_247 : WffList354 L354_247 wffOp_247 := wffList354_append wffList354_327 wffList354_264
def L354_272 : List (Fin 354) := L354_390 ++ L354_325
theorem wffList354_272 : WffList354 L354_272 wffOp_272 := wffList354_append wffList354_390 wffList354_325
def L354_283 : List (Fin 354) := L354_305 ++ L354_298
theorem wffList354_283 : WffList354 L354_283 wffOp_283 := wffList354_append wffList354_305 wffList354_298
def L354_242 : List (Fin 354) := L354_270 ++ L354_283
theorem wffList354_242 : WffList354 L354_242 wffOp_242 := wffList354_append wffList354_270 wffList354_283
def L354_241 : List (Fin 354) := L354_248 ++ L354_242
theorem wffList354_241 : WffList354 L354_241 wffOp_241 := wffList354_append wffList354_248 wffList354_242
def L354_274 : List (Fin 354) := L354_390 ++ L354_298
theorem wffList354_274 : WffList354 L354_274 wffOp_274 := wffList354_append wffList354_390 wffList354_298
def L354_268 : List (Fin 354) := L354_390 ++ L354_281
theorem wffList354_268 : WffList354 L354_268 wffOp_268 := wffList354_append wffList354_390 wffList354_281
def L354_279 : List (Fin 354) := L354_298 ++ L354_300
theorem wffList354_279 : WffList354 L354_279 wffOp_279 := wffList354_append wffList354_298 wffList354_300
def L354_246 : List (Fin 354) := L354_268 ++ L354_279
theorem wffList354_246 : WffList354 L354_246 wffOp_246 := wffList354_append wffList354_268 wffList354_279
def L354_284 : List (Fin 354) := L354_298 ++ L354_302
theorem wffList354_284 : WffList354 L354_284 wffOp_284 := wffList354_append wffList354_298 wffList354_302
def L354_286 : List (Fin 354) := L354_329 ++ L354_284
theorem wffList354_286 : WffList354 L354_286 wffOp_286 := wffList354_append wffList354_329 wffList354_284
def L354_243 : List (Fin 354) := L354_246 ++ L354_286
theorem wffList354_243 : WffList354 L354_243 wffOp_243 := wffList354_append wffList354_246 wffList354_286
def L354_273 : List (Fin 354) := L354_300 ++ L354_302
theorem wffList354_273 : WffList354 L354_273 wffOp_273 := wffList354_append wffList354_300 wffList354_302
def L354_244 : List (Fin 354) := L354_327 ++ L354_246
theorem wffList354_244 : WffList354 L354_244 wffOp_244 := wffList354_append wffList354_327 wffList354_246
def L354_282 : List (Fin 354) := L354_302 ++ L354_298
theorem wffList354_282 : WffList354 L354_282 wffOp_282 := wffList354_append wffList354_302 wffList354_298
def L354_230 : List (Fin 354) := L354_329 ++ L354_282
theorem wffList354_230 : WffList354 L354_230 wffOp_230 := wffList354_append wffList354_329 wffList354_282
def L354_229 : List (Fin 354) := L354_244 ++ L354_230
theorem wffList354_229 : WffList354 L354_229 wffOp_229 := wffList354_append wffList354_244 wffList354_230
def L354_228 : List (Fin 354) := L354_273 ++ L354_229
theorem wffList354_228 : WffList354 L354_228 wffOp_228 := wffList354_append wffList354_273 wffList354_229
def L354_227 : List (Fin 354) := L354_327 ++ L354_228
theorem wffList354_227 : WffList354 L354_227 wffOp_227 := wffList354_append wffList354_327 wffList354_228
def L354_226 : List (Fin 354) := L354_243 ++ L354_227
theorem wffList354_226 : WffList354 L354_226 wffOp_226 := wffList354_append wffList354_243 wffList354_227
def L354_271 : List (Fin 354) := L354_325 ++ L354_390
theorem wffList354_271 : WffList354 L354_271 wffOp_271 := wffList354_append wffList354_325 wffList354_390
def L354_254 : List (Fin 354) := L354_279 ++ L354_327
theorem wffList354_254 : WffList354 L354_254 wffOp_254 := wffList354_append wffList354_279 wffList354_327
def L354_253 : List (Fin 354) := L354_283 ++ L354_273
theorem wffList354_253 : WffList354 L354_253 wffOp_253 := wffList354_append wffList354_283 wffList354_273
def L354_259 : List (Fin 354) := L354_284 ++ L354_325
theorem wffList354_259 : WffList354 L354_259 wffOp_259 := wffList354_append wffList354_284 wffList354_325
def L354_237 : List (Fin 354) := L354_283 ++ L354_279
theorem wffList354_237 : WffList354 L354_237 wffOp_237 := wffList354_append wffList354_283 wffList354_279
def L354_236 : List (Fin 354) := L354_271 ++ L354_237
theorem wffList354_236 : WffList354 L354_236 wffOp_236 := wffList354_append wffList354_271 wffList354_237
def L354_235 : List (Fin 354) := L354_259 ++ L354_236
theorem wffList354_235 : WffList354 L354_235 wffOp_235 := wffList354_append wffList354_259 wffList354_236
def L354_234 : List (Fin 354) := L354_300 ++ L354_235
theorem wffList354_234 : WffList354 L354_234 wffOp_234 := wffList354_append wffList354_300 wffList354_235
def L354_233 : List (Fin 354) := L354_325 ++ L354_234
theorem wffList354_233 : WffList354 L354_233 wffOp_233 := wffList354_append wffList354_325 wffList354_234
def L354_232 : List (Fin 354) := L354_325 ++ L354_233
theorem wffList354_232 : WffList354 L354_232 wffOp_232 := wffList354_append wffList354_325 wffList354_233
def L354_231 : List (Fin 354) := L354_253 ++ L354_232
theorem wffList354_231 : WffList354 L354_231 wffOp_231 := wffList354_append wffList354_253 wffList354_232
def L354_275 : List (Fin 354) := L354_320 ++ L354_304
theorem wffList354_275 : WffList354 L354_275 wffOp_275 := wffList354_append wffList354_320 wffList354_304
def L354_252 : List (Fin 354) := L354_323 ++ L354_325
theorem wffList354_252 : WffList354 L354_252 wffOp_252 := wffList354_append wffList354_323 wffList354_325
def L354_251 : List (Fin 354) := L354_390 ++ L354_252
theorem wffList354_251 : WffList354 L354_251 wffOp_251 := wffList354_append wffList354_390 wffList354_252
def L354_250 : List (Fin 354) := L354_327 ++ L354_251
theorem wffList354_250 : WffList354 L354_250 wffOp_250 := wffList354_append wffList354_327 wffList354_251
def L354_260 : List (Fin 354) := L354_304 ++ L354_280
theorem wffList354_260 : WffList354 L354_260 wffOp_260 := wffList354_append wffList354_304 wffList354_280
def L354_262 : List (Fin 354) := L354_304 ++ L354_329
theorem wffList354_262 : WffList354 L354_262 wffOp_262 := wffList354_append wffList354_304 wffList354_329
def L354_261 : List (Fin 354) := L354_319 ++ L354_262
theorem wffList354_261 : WffList354 L354_261 wffOp_261 := wffList354_append wffList354_319 wffList354_262

def L354_13_21 : List (Fin 354) := L354_304 ++ L354_321 ++ L354_277 ++ L354_265 ++ L354_320 ++ L354_257 ++ L354_270 ++ L354_325
theorem wffList354_13_21 : WffList354 L354_13_21 wffSpineOp_13_21 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_304) wffList354_321) wffList354_277) wffList354_265) wffList354_320) wffList354_257) wffList354_270) wffList354_325
def L354_21_29 : List (Fin 354) := L354_319 ++ L354_249 ++ L354_238 ++ L354_390 ++ L354_238 ++ L354_248 ++ L354_323 ++ L354_270
theorem wffList354_21_29 : WffList354 L354_21_29 wffSpineOp_21_29 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_319) wffList354_249) wffList354_238) wffList354_390) wffList354_238) wffList354_248) wffList354_323) wffList354_270
def L354_29_37 : List (Fin 354) := L354_245 ++ L354_321 ++ L354_320 ++ L354_247 ++ L354_272 ++ L354_241 ++ L354_392 ++ L354_298
theorem wffList354_29_37 : WffList354 L354_29_37 wffSpineOp_29_37 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_245) wffList354_321) wffList354_320) wffList354_247) wffList354_272) wffList354_241) wffList354_392) wffList354_298
def L354_45_55 : List (Fin 354) := L354_300 ++ L354_226 ++ L354_300 ++ L354_329 ++ L354_271 ++ L354_254 ++ L354_302 ++ L354_254 ++ L354_271 ++ L354_323
theorem wffList354_45_55 : WffList354 L354_45_55 wffSpineOp_45_55 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_300) wffList354_226) wffList354_300) wffList354_329) wffList354_271) wffList354_254) wffList354_302) wffList354_254) wffList354_271) wffList354_323
def L354_65_73 : List (Fin 354) := L354_272 ++ L354_279 ++ L354_325 ++ L354_259 ++ L354_243 ++ L354_329 ++ L354_273 ++ L354_329
theorem wffList354_65_73 : WffList354 L354_65_73 wffSpineOp_65_73 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_272) wffList354_279) wffList354_325) wffList354_259) wffList354_243) wffList354_329) wffList354_273) wffList354_329
def L354_73_81 : List (Fin 354) := L354_226 ++ L354_327 ++ L354_302 ++ L354_300 ++ L354_244 ++ L354_390 ++ L354_273 ++ L354_274
theorem wffList354_73_81 : WffList354 L354_73_81 wffSpineOp_73_81 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_226) wffList354_327) wffList354_302) wffList354_300) wffList354_244) wffList354_390) wffList354_273) wffList354_274
def L354_81_89 : List (Fin 354) := L354_302 ++ L354_390 ++ L354_268 ++ L354_320 ++ L354_275 ++ L354_327 ++ L354_248 ++ L354_263
theorem wffList354_81_89 : WffList354 L354_81_89 wffSpineOp_81_89 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_302) wffList354_390) wffList354_268) wffList354_320) wffList354_275) wffList354_327) wffList354_248) wffList354_263
def L354_106_114 : List (Fin 354) := L354_267 ++ L354_260 ++ L354_304 ++ L354_260 ++ L354_249 ++ L354_319 ++ L354_277 ++ L354_327
theorem wffList354_106_114 : WffList354 L354_106_114 wffSpineOp_106_114 :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_267) wffList354_260) wffList354_304) wffList354_260) wffList354_249) wffList354_319) wffList354_277) wffList354_327

abbrev rpn245NoWim (s : WffState) : WffState :=
  rpnVk 3 (rpnVk 2 (rpnVk 1 (rpnSelect s)))
def L354_245_no_wim : List (Fin 354) := L354_305 ++ L354_319 ++ L354_320 ++ L354_321
theorem wffList354_245_no_wim : WffList354 L354_245_no_wim rpn245NoWim :=
  wffList354_append (wffList354_append (wffList354_append wffList354_305 wffList354_319) wffList354_320) wffList354_321

def L354_b2_end_to_ext : List (Fin 354) := L354_274 ++ L354_390 ++ L354_231 ++ L354_329 ++ L354_331 ++ L354_253 ++ L354_65_73 ++ L354_73_81 ++ L354_81_89 ++ L354_275 ++ L354_250 ++ L354_304 ++ L354_257 ++ L354_231 ++ L354_270 ++ L354_300 ++ L354_106_114 ++ L354_261 ++ L354_390 ++ L354_261 ++ L354_277 ++ L354_250 ++ L354_278 ++ L354_272 ++ L354_278
abbrev rpnB2EndToExtOp : WffState → WffState := fun s => wffOp_278 (wffOp_272 (wffOp_278 (wffOp_250 (wffOp_277 (wffOp_261 (rpnWim (wffOp_261 (wffSpineOp_106_114 (rpnPar2 (wffOp_270 (wffOp_231 (wffOp_257 ((rpnVk 0) (wffOp_250 (wffOp_275 (wffSpineOp_81_89 (wffSpineOp_73_81 (wffSpineOp_65_73 (wffOp_253 (rpnWex (rpnWeq (wffOp_231 (rpnWim (wffOp_274 (s)))))))))))))))))))))))))
theorem wffList354_b2_end_to_ext : WffList354 L354_b2_end_to_ext rpnB2EndToExtOp :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_274) wffList354_390) wffList354_231) wffList354_329) wffList354_331) wffList354_253) wffList354_65_73) wffList354_73_81) wffList354_81_89) wffList354_275) wffList354_250) wffList354_304) wffList354_257) wffList354_231) wffList354_270) wffList354_300) wffList354_106_114) wffList354_261) wffList354_390) wffList354_261) wffList354_277) wffList354_250) wffList354_278) wffList354_272) wffList354_278

def L354_uni_to_b6a : List (Fin 354) := L354_245_no_wim ++ L354_285 ++ L354_247 ++ L354_278 ++ L354_241 ++ L354_298 ++ L354_392 ++ L354_45_55 ++ L354_b6a_chk
abbrev rpnUniToB6aOp : WffState → WffState := fun s => rpnB6aChk10 (wffSpineOp_45_55 (rpnWn (rpnPar1 (wffOp_241 (wffOp_278 (wffOp_247 (wffOp_285 (rpn245NoWim (s)))))))))
theorem wffList354_uni_to_b6a : WffList354 L354_uni_to_b6a rpnUniToB6aOp :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_245_no_wim) wffList354_285) wffList354_247) wffList354_278) wffList354_241) wffList354_298) wffList354_392) wffList354_45_55) wffList354_b6a_chk

def L354_tail_gd : List (Fin 354) := L354_276_ge1 ++ L354_259 ++ L354_305 ++ L354_79_ge1 ++ L354_282 ++ L354_390 ++ L354_det_chk ++ L354_305
abbrev rpnTailGdOp : WffState → WffState := fun s => rpnSelect (rpnDetChk10 (rpnWim (wffOp_282 (rpnCparam2Ge1 (rpnSelect (wffOp_259 (rpn276Ge1 (s))))))))
theorem wffList354_tail_gd : WffList354 L354_tail_gd rpnTailGdOp :=
  wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_append (wffList354_276_ge1) wffList354_259) wffList354_305) wffList354_79_ge1) wffList354_282) wffList354_390) wffList354_det_chk) wffList354_305

def header354 : List (Fin 354) := [81, 110, 113, 103, 136, 122, 103, 136, 126, 103, 136, 69, 103, 136, 71]

def L354_all : List (Fin 354) :=
  L354_13_21 ++ L354_21_29 ++ L354_29_37 ++ L354_b2_end_to_ext ++ L354_uni_to_b6a ++ L354_tail_gd

/-! #### Algebraic Clause Evaluation (`rpnZf354AllClauses_eq_zf354ClauseDispatch`) -/

def rpnClauseB6a_354 (s : WffState) : WffState :=
  let s1 :=
    rpnWim (rpnWal (rpnWeq (rpnPar2 (rpnPar1 (rpnPar3 (rpnWeq (rpnPar2 (rpnPar1 s))))))))
  let s2 :=
    rpnWa (rpnWim (rpnWal (rpnWel (rpnPar2 (rpnPar1 (rpnPar3 (rpnWel (rpnPar2 (rpnPar1 s1)))))))))
  rpnSelect (rpnB6aChk10 s2)

def rpnClauseGEN_354 (s : WffState) : WffState :=
  rpnSelect (rpnWal (rpnPar3 (rpnPar1 (rpnCparam3Ge1 s))))

def rpnClauseDET_354 (s : WffState) : WffState :=
  rpnSelect (rpnDetChk10 (rpnWim (rpnPar1 (rpnPar3 (rpnCparam2Ge1 s)))))

def rpnZf354AllClausesOp (s : WffState) : WffState :=
  let s0 := rpnVk 0 s
  rpnClauseDET_354 (rpnClauseGEN_354 (rpnClauseB6a_354 (rpnClauseB8b (rpnClauseB3 (rpnClauseUNI
    (rpnClauseINF (rpnClauseB6c (rpnClauseB6b (rpnClauseEXT (rpnClauseB1 (rpnClauseB8c
      (rpnClauseB8b (rpnClauseB8a (rpnClauseB4 (rpnClauseB7 (rpnClauseB6b
        (rpnClauseB2 (rpnClausePOW (rpnClauseREP s0)))))))))))))))))))

theorem wffList354_all : WffList354 L354_all rpnZf354AllClausesOp :=
  wffList354_append
    (wffList354_append
      (wffList354_append
        (wffList354_append
          (wffList354_append wffList354_13_21 wffList354_21_29)
          wffList354_29_37)
        wffList354_b2_end_to_ext)
      wffList354_uni_to_b6a)
    wffList354_tail_gd

set_option maxHeartbeats 0 in
-- Kernel verification flattening the 2,883-leaf call tree to `header354 ++ L354_all`.
theorem tree354_flat_eq :
    tree354.flat.dropLast = header354 ++ L354_all := by
  decide

@[simp] theorem rpnClauseB6a_354_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClauseB6a_354 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (if p1 = p3 ∨ p2 = p3 then 0 else axB6a p1 p2 p3) else top,
       stk, ac - 1, p1, dirtyRem p3 p1, 0⟩ := by
  by_cases hp1 : p1 = p3 <;> by_cases hp2 : p2 = p3 <;>
    simp [rpnClauseB6a_354, rpnB6aChk10, rpnPar1, rpnPar2, rpnPar3, axB6a, hp1, hp2, Ne.symm]

@[simp] theorem rpnClauseGEN_354_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClauseGEN_354 ⟨top, stk, ac, p1, p2, p3⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨zfAll p1 u.1, u.2, ac - 1, p1, p2, u.1⟩
      else ⟨top, stk, 0, p1, p2, p3⟩ := by
  cases ac with
  | zero =>
    simp [rpnClauseGEN_354, rpnCparam3Ge1, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk]
  | succ ac' =>
    simp [rpnClauseGEN_354, rpnCparam3Ge1, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk, zfAll]

@[simp] theorem rpnClauseDET_354_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClauseDET_354 ⟨top, stk, ac, p1, p2, p3⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨if zfImp p3 p1 = u.1 then p1 else 0, u.2, ac - 1, p1, dirtyRem u.1 (zfImp p3 p1), p3⟩
      else ⟨top, stk, 0, p1, dirtyRem p2 (zfImp p3 p1), p3⟩ := by
  cases ac with
  | zero =>
    simp only [rpnClauseDET_354, rpnCparam2Ge1, rpnDetChk10, rpnPar3, rpnPar1, rpnWim,
      rpnSelect, rpnCons, rpnVk, zfImp, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
      cantorUnpair_cantorPair]
  | succ ac' =>
    simp only [rpnClauseDET_354, rpnCparam2Ge1, rpnDetChk10, rpnPar3, rpnPar1, rpnWim,
      rpnSelect, rpnCons, rpnVk, zfImp, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel, cantorUnpair_cantorPair]
    by_cases h : cantorPair (cantorPair p3 p1) 2 = (cantorUnpair stk).1 <;> simp [h]

def zf354ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) : ℕ × ℕ :=
  let stk0 := cantorPair topwff wffstack
  match ac with
  | 0 => (0, stk0)
  | 1 => (axRep p1, stk0)
  | 2 => (axPow, stk0)
  | 3 => (axB2 p1, stk0)
  | 4 => (axB6b p1 p2 p3, stk0)
  | 5 => (axB7 p1 p2, stk0)
  | 6 => (axB4 p1 p2 p3, stk0)
  | 7 => (axB8a p1 p2 p3, stk0)
  | 8 => (axB8b p1 p2 p3, stk0)
  | 9 => (axB8c p1 p2 p3, stk0)
  | 10 => (axB1 p1 p2 p3, stk0)
  | 11 => (axExt, stk0)
  | 12 => (axB6b p1 p2 p3, stk0)
  | 13 => (axB6c p1 p2, stk0)
  | 14 => (axInf, stk0)
  | 15 => (axUni, stk0)
  | 16 => (axB3 p1 p2, stk0)
  | 17 => (axB8b p1 p2 p3, stk0)
  | 18 => if p1 = p3 ∨ p2 = p3 then (0, stk0) else (axB6a p1 p2 p3, stk0)
  | 19 =>
    let pop1 := cantorUnpair stk0
    (zfAll p1 pop1.1, pop1.2)
  | _ + 20 =>
    let pop1 := cantorUnpair stk0
    let φ := pop1.1
    let pop2 := cantorUnpair pop1.2
    let maj := pop2.1
    let stk2 := pop2.2
    if zfImp φ p1 = maj then (p1, stk2) else (0, stk2)

set_option linter.flexible false in
theorem rpnZf354AllClauses_eq_zf354ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) :
    let out := rpnZf354AllClausesOp ⟨topwff, wffstack, ac, p1, p2, p3⟩
    (out.topwff, out.wffstack) = zf354ClauseDispatch topwff wffstack ac p1 p2 p3 := by
  dsimp only
  unfold rpnZf354AllClausesOp zf354ClauseDispatch
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  all_goals (simp [rpnVk]; try (split_ifs <;> rfl))

def zf354MainNext (c : ZfMainCfg) : ZfMainCfg :=
  let pl1 := if c.prooflist = 0 then c.nextproof else c.prooflist - 1
  let np' := if c.prooflist = 0 then c.nextproof + 1 else c.nextproof
  let u1 := cantorUnpair pl1
  let u2 := cantorUnpair u1.2
  let u3 := cantorUnpair u2.2
  let u4 := cantorUnpair u3.2
  let res := zf354ClauseDispatch c.topwff c.wffstack u1.1 u2.1 u3.1 u4.1
  ⟨u4.2, np', res.1, res.2⟩

def zf354MainStep (c : ZfMainCfg) : Option ZfMainCfg :=
  let c' := zf354MainNext c
  if c'.topwff = 1 then none else some c'

def zf354MainNSteps : ℕ → ZfMainCfg → Option ZfMainCfg
  | 0, c => some c
  | n + 1, c => (zf354MainStep c).bind (zf354MainNSteps n)

theorem zf354MainNSteps_add (a b : ℕ) (c : ZfMainCfg) :
    zf354MainNSteps (a + b) c = (zf354MainNSteps a c).bind (zf354MainNSteps b) := by
  induction a generalizing c with
  | zero => simp [zf354MainNSteps]
  | succ a ih =>
    rw [Nat.succ_add, zf354MainNSteps, zf354MainNSteps]
    cases h : zf354MainStep c with
    | none => rfl
    | some c1 => exact ih c1

theorem zf354MainNSteps_bind_eq {a b : ℕ} {c c₁ c₂ : ZfMainCfg}
    (h1 : zf354MainNSteps a c = some c₁) (h2 : zf354MainNSteps b c₁ = some c₂) :
    zf354MainNSteps (a + b) c = some c₂ := by
  rw [zf354MainNSteps_add, h1, Option.bind_some, h2]

def Zf354MainHalts : Prop :=
  ∃ n c, zf354MainNSteps n zfMainInit = some c ∧ zf354MainStep c = none

def RegsInv10 (regs : List ℕ) : Prop :=
  regs.length = 10 ∧ regs.getD 8 0 = 0 ∧ regs.getD 9 0 = 0

theorem regs_eq_of_regsInv10 {regs : List ℕ} (h : RegsInv10 regs) :
    regs = [regs.getD 0 0, regs.getD 1 0, regs.getD 2 0, regs.getD 3 0, regs.getD 4 0,
            regs.getD 5 0, regs.getD 6 0, regs.getD 7 0, 0, 0] := by
  obtain ⟨hlen, h8, h9⟩ := h
  rcases regs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all [List.getD]

theorem header354_eval_aux (pl np top stk ac0 p1_0 p2_0 p3_0 : ℕ) :
    let prooflist₁ := if pl = 0 then np else pl - 1
    let nextproof' := if pl = 0 then np + 1 else np
    let u1 := cantorUnpair prooflist₁
    let u2 := cantorUnpair u1.2
    let u3 := cantorUnpair u2.2
    let u4 := cantorUnpair u3.2
    evalList354 header354 [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0] =
      wffStateToRegs10 u4.2 nextproof' ⟨top, stk, u1.1, u2.1, u3.1, u4.1⟩ := by
  intro prooflist₁ nextproof' u1 u2 u3 u4
  have hhead : evalList354 [81, 110, 113] [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0] =
      [prooflist₁, nextproof', top, stk, 0, 0, p2_0, p3_0, 0, 0] := by
    by_cases hpl : pl = 0 <;>
      simp [evalList354, evalOp354, reg95Op, reg97Op, prooflist₁, nextproof', hpl]
  have hsplit : header354 = [81, 110, 113] ++ [103, 136, 122, 103, 136, 126, 103, 136, 69, 103, 136, 71] := rfl
  rw [hsplit, evalList354_append, hhead]
  simp [evalList354, evalOp354, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10,
    u1, u2, u3, u4]

theorem header354_eval {regs : List ℕ} (hInv : RegsInv10 regs) :
    let prooflist₁ := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
    let nextproof' := if regs.getD 0 0 = 0 then regs.getD 1 0 + 1 else regs.getD 1 0
    let u1 := cantorUnpair prooflist₁
    let u2 := cantorUnpair u1.2
    let u3 := cantorUnpair u2.2
    let u4 := cantorUnpair u3.2
    evalList354 header354 regs =
      wffStateToRegs10 u4.2 nextproof' ⟨regs.getD 2 0, regs.getD 3 0, u1.1, u2.1, u3.1, u4.1⟩ := by
  intro prooflist₁ nextproof' u1 u2 u3 u4
  conv_lhs => rw [regs_eq_of_regsInv10 hInv]
  exact header354_eval_aux _ _ _ _ _ _ _ _

def projMainCfg10 (regs : List ℕ) : ZfMainCfg :=
  ⟨regs.getD 0 0, regs.getD 1 0, regs.getD 2 0, regs.getD 3 0⟩

theorem tree354_main_eval {regs : List ℕ} (hInv : RegsInv10 regs) :
    let out := evalList354 (header354 ++ L354_all) regs
    RegsInv10 out ∧ projMainCfg10 out = zf354MainNext (projMainCfg10 regs) := by
  dsimp only
  rw [evalList354_append, header354_eval hInv, wffList354_all]
  let pl1 := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
  let np' := if regs.getD 0 0 = 0 then regs.getD 1 0 + 1 else regs.getD 1 0
  let u1 := cantorUnpair pl1
  let u2 := cantorUnpair u1.2
  let u3 := cantorUnpair u2.2
  let u4 := cantorUnpair u3.2
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  have h := rpnZf354AllClauses_eq_zf354ClauseDispatch (regs.getD 2 0) (regs.getD 3 0) u1.1 u2.1 u3.1 u4.1
  dsimp only at h
  rw [Prod.mk.injEq] at h
  have hcfg : ∀ pl np st,
      projMainCfg10 (wffStateToRegs10 pl np st) = ⟨pl, np, st.topwff, st.wffstack⟩ :=
    fun _ _ _ => rfl
  rw [hcfg, h.1, h.2]
  rfl

/-! ### 5.4 Halt Check (`main().123` at `List.replicate 4 1`) & Constructive `ZFInconsistent` Equivalence -/

theorem main123_eval_354 (regs : List ℕ) (hlen : regs.length = 10) :
    match regs.getD 2 0 with
    | 1 => ∃ s, zf354LogNSteps s ⟨List.replicate 4 1, regs⟩ =
              some ⟨List.replicate 4 1 ++ [1] ++ [1], regs.set 2 0⟩ ∧
           zf354LogStep ⟨List.replicate 4 1 ++ [1] ++ [1], regs.set 2 0⟩ = none
    | _ => ∃ s ≥ 1, zf354LogNSteps s ⟨List.replicate 4 1, regs⟩ = some ⟨[], regs⟩ := by
  have hP : walkReach354 353 (List.replicate 4 1) = some 85 := by decide
  have hP1 := walkReach354_snoc hP (by decide) (b := 1) rfl
  have hP10 := walkReach354_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach354_snoc hP10 (by decide) (b := 1) rfl
  have hP1010 := walkReach354_snoc hP101 (by decide) (b := 0) rfl
  have hev0 : evalStack354 (List.replicate 4 1) = .decnz 2 (List.replicate 4 1 ++ [1]) [] := by
    have h := evalStack354_leaf0 hP (by decide) rfl (by decide)
    have hret : retStack (List.replicate 4 1) = [] := by decide
    rw [hret] at h; exact h
  have hev10 : evalStack354 (List.replicate 4 1 ++ [1]) =
      .decnz 2 (List.replicate 4 1 ++ [1] ++ [0] ++ [1]) (List.replicate 4 1 ++ [1] ++ [1]) := by
    have h := evalStack354_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack354_trimZeros (List.replicate 4 1 ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev_halt : evalStack354 (List.replicate 4 1 ++ [1] ++ [1]) = .halt := by
    have hw := walkTape354_of_walkReach354 hP1 (by decide) [] ((1 : Fin 2) :: List.replicate 68 0)
    simp only [isLeafState354, List.nil_append] at hw
    have hstep : walkTape354 86 (List.replicate 4 (1 : Fin 2) ++ [1]) ((1 : Fin 2) :: List.replicate 68 0) =
        .halt 86 (List.replicate 4 1 ++ [1]) ((1 : Fin 2) :: List.replicate 68 0) := rfl
    rw [hstep] at hw
    unfold evalStack354
    have hcat : List.replicate 4 (1 : Fin 2) ++ [1] ++ [1] ++ List.replicate 68 0 =
        (List.replicate 4 1 ++ [1]) ++ ((1 : Fin 2) :: List.replicate 68 0) := by simp
    rw [hcat, hw]
  have hev_brk : evalStack354 (List.replicate 4 1 ++ [1] ++ [0] ++ [1] ++ [1]) = .jump [] := by
    have h := evalStack354_break1 (P := List.replicate 4 1 ++ [1] ++ [0] ++ [1]) (k := 1) (by decide) hP101 (by decide) rfl
    have hpop : (popBreakRev 1 (List.replicate 4 (1 : Fin 2) ++ [1] ++ [0] ++ [1]).reverse).reverse = [] := by decide
    rw [hpop] at h; exact h
  rcases hv : regs.getD 2 0 with _ | v
  · exact ⟨1, le_refl 1, zf354LogStep_one (zf354LogStep_of_decnz_zero hev0 hv)⟩
  · rcases v with _ | v'
    · have h1 := zf354LogStep_of_decnz_succ hev0 hv
      have hv0 : (regs.set 2 0).getD 2 0 = 0 := getD_set_self regs 2 0 (by omega)
      have h2 := zf354LogStep_of_decnz_zero hev10 hv0
      refine ⟨2, step_zf354LogNSteps h1 (zf354LogStep_one h2), ?_⟩
      simp only [zf354LogStep, hev_halt]
    · have h1 := zf354LogStep_of_decnz_succ hev0 hv
      have hv1 : (regs.set 2 (v' + 1)).getD 2 0 = v' + 1 := getD_set_self regs 2 (v' + 1) (by omega)
      have h2 := zf354LogStep_of_decnz_succ hev10 hv1
      rw [List.set_set] at h2
      obtain ⟨s, hs, hsteps_89, _⟩ := subEval354_89 (List.replicate 4 1 ++ [1] ++ [0] ++ [1] ++ [0]) hP1010 (regs.set 2 v') (by simp [hlen])
      dsimp only at hsteps_89
      rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_89
      have hrest : (regs.set 2 v').set 2 ((regs.set 2 v').getD 2 0 + 2) = regs := by
        rw [getD_set_self regs 2 v' (by omega), List.set_set]
        exact set_eq_self_of_getD_eq hv
      rw [hrest] at hsteps_89
      have h4 := zf354LogStep_of_jump (regs := regs) hev_brk
      exact ⟨s + 3, by omega, step_zf354LogNSteps h1 (step_zf354LogNSteps h2
        (zf354LogNSteps_bind_eq hsteps_89 (zf354LogStep_one h4)))⟩

theorem log_one_iter_354 {regs : List ℕ} (hInv : RegsInv10 regs) :
    match zf354MainStep (projMainCfg10 regs) with
    | none => ∃ s ch, zf354LogNSteps s ⟨[], regs⟩ = some ch ∧ zf354LogStep ch = none
    | some c' => ∃ s ≥ 1, ∃ regs', RegsInv10 regs' ∧ projMainCfg10 regs' = c' ∧
        zf354LogNSteps s ⟨[], regs⟩ = some ⟨[], regs'⟩ := by
  have hroot_reach : walkReach354 353 [] = some tree354.root := by rw [tree354_root]; rfl
  obtain ⟨s₁, hsteps₁, hlen₁⟩ := tree354.eval_rightmost tree354_rightmostOk [] hroot_reach regs hInv.1
  rw [tree354_rightDepth, tree354_flat_eq, List.nil_append] at hsteps₁
  rw [tree354_flat_eq] at hlen₁
  have htrim : trimZeros (List.replicate 4 (1 : Fin 2)) = List.replicate 4 1 := by decide
  rw [htrim] at hsteps₁
  have ⟨hInv_out, hproj_out⟩ := tree354_main_eval hInv
  generalize evalList354 (header354 ++ L354_all) regs = out at hsteps₁ hlen₁ hInv_out hproj_out
  have hmain := main123_eval_354 out hlen₁
  have htop_eq : out.getD 2 0 = (zf354MainNext (projMainCfg10 regs)).topwff := by
    rw [← hproj_out]; rfl
  unfold zf354MainStep
  dsimp only
  rcases ht : out.getD 2 0 with _ | v
  · rw [ht] at hmain htop_eq
    have hne : (zf354MainNext (projMainCfg10 regs)).topwff ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    obtain ⟨s₂, hs₂, hsteps₂⟩ := hmain
    exact ⟨s₁ + s₂, by omega, out, hInv_out, hproj_out, zf354LogNSteps_bind_eq hsteps₁ hsteps₂⟩
  · rcases v with _ | v'
    · rw [ht] at hmain htop_eq
      simp only [← htop_eq, ↓reduceIte]
      obtain ⟨s₂, hsteps₂, hnone⟩ := hmain
      exact ⟨s₁ + s₂, _, zf354LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩
    · rw [ht] at hmain htop_eq
      have hne : (zf354MainNext (projMainCfg10 regs)).topwff ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      obtain ⟨s₂, hs₂, hsteps₂⟩ := hmain
      exact ⟨s₁ + s₂, by omega, out, hInv_out, hproj_out, zf354LogNSteps_bind_eq hsteps₁ hsteps₂⟩

theorem zf354RegHalts_iff_zf354MainHalts : Zf354RegHalts ↔ Zf354MainHalts := by
  rw [zf354RegHalts_iff_zf354LogHalts]
  constructor
  · intro ⟨n, ch, hn, hnone⟩
    have haux : ∀ k (regs : List ℕ) (m : ℕ), RegsInv10 regs →
        zf354MainNSteps m zfMainInit = some (projMainCfg10 regs) →
        zf354LogNSteps k ⟨[], regs⟩ = some ch → Zf354MainHalts := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        intro regs m hInv hm hk
        have hiter := log_one_iter_354 hInv
        rcases hstep : zf354MainStep (projMainCfg10 regs) with _ | c'
        · exact ⟨m, projMainCfg10 regs, hm, hstep⟩
        · rw [hstep] at hiter
          obtain ⟨s, hs, regs', hInv', hproj', hsteps_s⟩ := hiter
          by_cases hks : k < s
          · exfalso
            obtain ⟨d, hd⟩ : ∃ d, s = k + (d + 1) := ⟨s - k - 1, by omega⟩
            rw [hd, zf354LogNSteps_add, hk, Option.bind_some] at hsteps_s
            rw [zf354LogNSteps_of_halt hnone (by omega)] at hsteps_s
            cases hsteps_s
          · have hsplit : k = s + (k - s) := by omega
            rw [hsplit, zf354LogNSteps_add, hsteps_s, Option.bind_some] at hk
            have hm' : zf354MainNSteps (m + 1) zfMainInit = some (projMainCfg10 regs') := by
              rw [hproj']
              exact zf354MainNSteps_bind_eq hm (by simp [zf354MainNSteps, hstep])
            exact ih (k - s) (by omega) regs' (m + 1) hInv' hm' hk
    exact haux n (List.replicate 10 0) 0 ⟨rfl, rfl, rfl⟩ rfl hn
  · intro ⟨n, cf, hn, hnone⟩
    have hreach : ∀ m cm, zf354MainNSteps m zfMainInit = some cm →
        ∃ s regs, RegsInv10 regs ∧ projMainCfg10 regs = cm ∧
          zf354LogNSteps s ⟨[], List.replicate 10 0⟩ = some ⟨[], regs⟩ := by
      intro m; induction m with
      | zero =>
        intro cm h0; injection h0 with h'; subst h'
        exact ⟨0, List.replicate 10 0, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      | succ m ih =>
        intro cm hm
        rw [show m + 1 = m + 1 from rfl, zf354MainNSteps_add] at hm
        rcases hm' : zf354MainNSteps m zfMainInit with _ | c_mid
        · rw [hm'] at hm; cases hm
        · rw [hm', Option.bind_some] at hm
          simp only [zf354MainNSteps] at hm
          rcases hs_mid : zf354MainStep c_mid with _ | c_next
          · rw [hs_mid] at hm; cases hm
          · rw [hs_mid, Option.bind_some] at hm
            injection hm with hcm; subst hcm
            obtain ⟨s₁, regs₁, hInv₁, hproj₁, hsteps₁⟩ := ih c_mid hm'
            have hiter := log_one_iter_354 hInv₁
            rw [hproj₁, hs_mid] at hiter
            obtain ⟨s₂, _, regs₂, hInv₂, hproj₂, hsteps₂⟩ := hiter
            exact ⟨s₁ + s₂, regs₂, hInv₂, hproj₂, zf354LogNSteps_bind_eq hsteps₁ hsteps₂⟩
    obtain ⟨s₁, regs, hInv, hproj, hsteps₁⟩ := hreach n cf hn
    have hiter := log_one_iter_354 hInv
    rw [hproj, hnone] at hiter
    obtain ⟨s₂, ch, hsteps₂, hnone_ch⟩ := hiter
    exact ⟨s₁ + s₂, ch, zf354LogNSteps_bind_eq hsteps₁ hsteps₂, hnone_ch⟩

/-! ### 5.5 Soundness & Completeness of `Zf354MainHalts` for `ZFInconsistent` -/

theorem zf354ClauseDispatch_preserves_provable {topwff wffstack : ℕ}
    (h : StackAllZfProvable topwff wffstack) (ac p1 p2 p3 : ℕ) :
    let res := zf354ClauseDispatch topwff wffstack ac p1 p2 p3
    StackAllZfProvable res.1 res.2 := by
  have hmoot : ZFProvable 0 := ZFProvable.moot
  have hpush0 : StackAllZfProvable 0 (cantorPair topwff wffstack) := h.push hmoot
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  · exact hpush0
  · exact h.push (ZFProvable.rep p1)
  · exact h.push ZFProvable.pow
  · exact h.push (ZFProvable.b2 p1)
  · exact h.push (ZFProvable.b6b p1 p2 p3)
  · exact h.push (ZFProvable.b7 p1 p2)
  · exact h.push (ZFProvable.b4 p1 p2 p3)
  · exact h.push (ZFProvable.b8a p1 p2 p3)
  · exact h.push (ZFProvable.b8b p1 p2 p3)
  · exact h.push (ZFProvable.b8c p1 p2 p3)
  · exact h.push (ZFProvable.b1 p1 p2 p3)
  · exact h.push ZFProvable.ext
  · exact h.push (ZFProvable.b6b p1 p2 p3)
  · exact h.push (ZFProvable.b6c p1 p2)
  · exact h.push ZFProvable.inf
  · exact h.push ZFProvable.uni
  · exact h.push (ZFProvable.b3 p1 p2)
  · exact h.push (ZFProvable.b8b p1 p2 p3)
  · dsimp only [zf354ClauseDispatch]
    split_ifs with h6a
    · exact hpush0
    · rcases not_or.mp h6a with ⟨hne1, hne2⟩
      exact h.push (ZFProvable.b6a p1 p2 p3 hne1 (Ne.symm hne2))
  · dsimp only [zf354ClauseDispatch]
    have hpop1 := hpush0.pop
    have hall : ZFProvable (zfAll p1 (cantorUnpair (cantorPair topwff wffstack)).1) :=
      ZFProvable.gen p1 hpop1.top
    intro n
    cases n with
    | zero => exact hall
    | succ n => exact hpop1 (n + 1)
  · dsimp only [zf354ClauseDispatch]
    have hpop1 := hpush0.pop
    have hφ : ZFProvable (cantorUnpair (cantorPair topwff wffstack)).1 := hpop1.top
    have hpop2 := hpop1.pop
    have hmaj : ZFProvable (cantorUnpair (cantorUnpair (cantorPair topwff wffstack)).2).1 :=
      hpop2.top
    split_ifs with hmp
    · rw [← hmp] at hmaj
      have hp1 : ZFProvable p1 := ZFProvable.mp hφ hmaj
      intro n
      cases n with
      | zero => exact hp1
      | succ n => exact hpop2 (n + 1)
    · intro n
      cases n with
      | zero => exact hmoot
      | succ n => exact hpop2 (n + 1)

theorem zf354MainNext_preserves_provable {c : ZfMainCfg}
    (h : StackAllZfProvable c.topwff c.wffstack) :
    StackAllZfProvable (zf354MainNext c).topwff (zf354MainNext c).wffstack :=
  zf354ClauseDispatch_preserves_provable h _ _ _ _

theorem zf354MainNSteps_preserves_provable {n : ℕ} {c₁ c₂ : ZfMainCfg}
    (h : StackAllZfProvable c₁.topwff c₁.wffstack)
    (hsteps : zf354MainNSteps n c₁ = some c₂) :
    StackAllZfProvable c₂.topwff c₂.wffstack := by
  induction n generalizing c₁ with
  | zero => injection hsteps with h'; subst h'; exact h
  | succ n ih =>
    unfold zf354MainNSteps at hsteps
    rcases hs : zf354MainStep c₁ with _ | c'
    · rw [hs] at hsteps; cases hsteps
    · rw [hs, Option.bind_some] at hsteps
      unfold zf354MainStep at hs
      dsimp only at hs
      split_ifs at hs with h1
      injection hs with hs'; subst hs'
      exact ih (zf354MainNext_preserves_provable h) hsteps

theorem zfInconsistent_of_zf354MainHalts (hHalts : Zf354MainHalts) : ZFInconsistent := by
  obtain ⟨n, c, hn, hnone⟩ := hHalts
  have hprov := zf354MainNSteps_preserves_provable stackAllZfProvable_init hn
  have hnext := zf354MainNext_preserves_provable hprov
  unfold zf354MainStep at hnone
  dsimp only at hnone
  split_ifs at hnone with htop1
  have h1 : ZFProvable (zf354MainNext c).topwff := hnext.top
  rw [htop1] at h1
  exact h1

def execStep354 (s : ProofStep) (p : ℕ × ℕ) : ℕ × ℕ :=
  zf354ClauseDispatch p.1 p.2 s.1 s.2.1 s.2.2.1 s.2.2.2

def execList354 : List ProofStep → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | s :: rest, p => execList354 rest (execStep354 s p)

@[simp]
theorem execList354_append (L₁ L₂ : List ProofStep) (p : ℕ × ℕ) :
    execList354 (L₁ ++ L₂) p = execList354 L₂ (execList354 L₁ p) := by
  induction L₁ generalizing p with
  | nil => rfl
  | cons s rest ih => exact ih (execStep354 s p)

theorem exists_proofList354_of_zfProvable {φ : ℕ} (h : ZFProvable φ) :
    ∃ L : List ProofStep, L ≠ [] ∧
      ∀ top stk : ℕ, execList354 L (top, stk) = (φ, cantorPair top stk) := by
  induction h with
  | moot => exact ⟨[(0, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | @mp φ ψ hφ himp ihφ ihimp =>
    obtain ⟨L_imp, _, himp_eval⟩ := ihimp
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_imp ++ L_φ ++ [(20, ψ, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList354_append, execList354_append, himp_eval, hφ_eval]
    simp [execList354, execStep354, zf354ClauseDispatch]
  | @gen x φ hφ ihφ =>
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_φ ++ [(19, x, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList354_append, hφ_eval]
    simp [execList354, execStep354, zf354ClauseDispatch]
  | b1 φ ψ χ => exact ⟨[(10, φ, ψ, χ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b2 φ => exact ⟨[(3, φ, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b3 φ ψ => exact ⟨[(16, φ, ψ, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b4 x φ ψ => exact ⟨[(6, x, φ, ψ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6a x y z hxz hzy =>
    refine ⟨[(18, x, y, z)], List.cons_ne_nil _ _, fun top stk => ?_⟩
    have hcond : ¬ (x = z ∨ y = z) := not_or.mpr ⟨hxz, Ne.symm hzy⟩
    simp [execList354, execStep354, zf354ClauseDispatch, hcond]
  | b6b x y φ => exact ⟨[(4, x, y, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6c x φ => exact ⟨[(13, x, φ, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b7 x y => exact ⟨[(5, x, y, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8a x y z => exact ⟨[(7, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8b x y z => exact ⟨[(8, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8c x y z => exact ⟨[(9, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | ext => exact ⟨[(11, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | rep φ => exact ⟨[(1, φ, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | pow => exact ⟨[(2, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | uni => exact ⟨[(15, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | inf => exact ⟨[(14, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩

theorem zf354MainNext_packProofStep (s : ProofStep) (rest np top stk : ℕ) :
    zf354MainNext ⟨packProofStep s rest, np, top, stk⟩ =
      ⟨rest, np, (execStep354 s (top, stk)).1, (execStep354 s (top, stk)).2⟩ := by
  unfold zf354MainNext; simp [packProofStep, execStep354]

theorem zf354MainNext_zero_prooflist (P top stk : ℕ) :
    zf354MainNext ⟨0, P, top, stk⟩ = zf354MainNext ⟨P + 1, P + 1, top, stk⟩ := by
  unfold zf354MainNext; simp

theorem zf354MainNext_prooflist_lt {c : ZfMainCfg} (hpos : 0 < c.prooflist) :
    (zf354MainNext c).prooflist < c.prooflist ∧ (zf354MainNext c).nextproof = c.nextproof := by
  unfold zf354MainNext
  have hne : c.prooflist ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have h1 := cantorUnpair_snd_le (c.prooflist - 1)
  have h2 := cantorUnpair_snd_le (cantorUnpair (c.prooflist - 1)).2
  have h3 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2
  have h4 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2).2
  omega

private theorem step354_or_halts {n : ℕ} {c : ZfMainCfg}
    (hn : zf354MainNSteps n zfMainInit = some c) :
    Zf354MainHalts ∨ zf354MainNSteps (n + 1) zfMainInit = some (zf354MainNext c) := by
  by_cases h1 : (zf354MainNext c).topwff = 1
  · left; exact ⟨n, c, hn, by simp [zf354MainStep, h1]⟩
  · right
    have hstep : zf354MainStep c = some (zf354MainNext c) := by simp [zf354MainStep, h1]
    exact zf354MainNSteps_bind_eq hn (by simp [zf354MainNSteps, hstep])

private theorem drain354_prooflist_or_halts (pl : ℕ) :
    ∀ n np top stk,
      zf354MainNSteps n zfMainInit = some ⟨pl, np, top, stk⟩ →
      Zf354MainHalts ∨
        ∃ m top' stk', zf354MainNSteps m zfMainInit = some ⟨0, np, top', stk'⟩ := by
  induction pl using Nat.strong_induction_on with
  | h pl ih =>
    intro n np top stk hn
    rcases pl with _ | pl'
    · exact Or.inr ⟨n, top, stk, hn⟩
    · rcases step354_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · have hlt := zf354MainNext_prooflist_lt (c := ⟨pl' + 1, np, top, stk⟩) (Nat.succ_pos pl')
        rcases hlt with ⟨hpl_lt, hnp_eq⟩
        have hcfg : zf354MainNext ⟨pl' + 1, np, top, stk⟩ =
            ⟨(zf354MainNext ⟨pl' + 1, np, top, stk⟩).prooflist, np,
             (zf354MainNext ⟨pl' + 1, np, top, stk⟩).topwff,
             (zf354MainNext ⟨pl' + 1, np, top, stk⟩).wffstack⟩ := by
          cases h : zf354MainNext ⟨pl' + 1, np, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact ih _ hpl_lt (n + 1) np _ _ hnext

private theorem reaches354_nextproof_or_halts (N : ℕ) :
    Zf354MainHalts ∨
      ∃ n top stk, zf354MainNSteps n zfMainInit = some ⟨0, N, top, stk⟩ := by
  induction N with
  | zero => exact Or.inr ⟨0, 0, 0, rfl⟩
  | succ N ih =>
    rcases ih with hHalt | ⟨n, top, stk, hn⟩
    · exact Or.inl hHalt
    · rcases step354_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · rw [zf354MainNext_zero_prooflist] at hnext
        have hlt := zf354MainNext_prooflist_lt (c := ⟨N + 1, N + 1, top, stk⟩) (Nat.succ_pos N)
        have hcfg : zf354MainNext ⟨N + 1, N + 1, top, stk⟩ =
            ⟨(zf354MainNext ⟨N + 1, N + 1, top, stk⟩).prooflist, N + 1,
             (zf354MainNext ⟨N + 1, N + 1, top, stk⟩).topwff,
             (zf354MainNext ⟨N + 1, N + 1, top, stk⟩).wffstack⟩ := by
          cases h : zf354MainNext ⟨N + 1, N + 1, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact drain354_prooflist_or_halts _ (n + 1) (N + 1) _ _ hnext

private def packProofList : List ProofStep → ℕ
  | [] => 0
  | s :: rest => packProofStep s (packProofList rest)

private theorem exec354_prefix_or_halts (LInit : List ProofStep) (sLast : ProofStep) :
    ∀ n np top stk,
      zf354MainNSteps n zfMainInit =
        some ⟨packProofList (LInit ++ [sLast]), np, top, stk⟩ →
      Zf354MainHalts ∨
        zf354MainNSteps (n + LInit.length) zfMainInit =
          some ⟨packProofStep sLast 0, np,
            (execList354 LInit (top, stk)).1, (execList354 LInit (top, stk)).2⟩ := by
  induction LInit with
  | nil => intro n np top stk hn; exact Or.inr hn
  | cons s rest ih =>
    intro n np top stk hn
    simp only [List.cons_append, packProofList] at hn
    rcases step354_or_halts hn with hHalt | hnext
    · exact Or.inl hHalt
    · rw [zf354MainNext_packProofStep] at hnext
      rcases ih (n + 1) np (execStep354 s (top, stk)).1 (execStep354 s (top, stk)).2 hnext with
        hHalt | hdone
      · exact Or.inl hHalt
      · right
        have hlen : n + (s :: rest).length = n + 1 + rest.length := by simp; omega
        rw [hlen]; exact hdone

theorem zf354MainHalts_of_zfInconsistent (hInc : ZFInconsistent) : Zf354MainHalts := by
  obtain ⟨L, hne, hL⟩ := exists_proofList354_of_zfProvable hInc
  have hsplit : ∃ (LInit : List ProofStep) (sLast : ProofStep), L = LInit ++ [sLast] := by
    refine ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨LInit, sLast, hLeq⟩ := hsplit
  rcases LInit with _ | ⟨s0, rest⟩
  · have hpos : 0 < packProofStep sLast 0 := by unfold packProofStep; omega
    set P := packProofStep sLast 0 - 1
    have hP1 : P + 1 = packProofStep sLast 0 := Nat.sub_add_cancel hpos
    rcases reaches354_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · refine ⟨n, ⟨0, P, top, stk⟩, hn, ?_⟩
      unfold zf354MainStep
      rw [zf354MainNext_zero_prooflist, hP1, zf354MainNext_packProofStep]
      have h1 : (execStep354 sLast (top, stk)).1 = 1 := by
        have := hL top stk; rw [hLeq] at this; simp only [List.nil_append, execList354] at this; exact congrArg Prod.fst this
      simp [h1]
  · have hpos : 0 < packProofList (s0 :: rest ++ [sLast]) := by
      simp only [List.cons_append, packProofList]; unfold packProofStep; omega
    set P := packProofList (s0 :: rest ++ [sLast]) - 1
    have hP1 : P + 1 = packProofList (s0 :: rest ++ [sLast]) := Nat.sub_add_cancel hpos
    rcases reaches354_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · rcases step354_or_halts hn with hHalt | hnext
      · exact hHalt
      · rw [zf354MainNext_zero_prooflist, hP1] at hnext
        simp only [List.cons_append, packProofList] at hnext
        rw [zf354MainNext_packProofStep] at hnext
        rcases exec354_prefix_or_halts rest sLast (n + 1) (P + 1)
            (execStep354 s0 (top, stk)).1 (execStep354 s0 (top, stk)).2 hnext with hHalt | hpre
        · exact hHalt
        · refine ⟨n + 1 + rest.length, _, hpre, ?_⟩
          unfold zf354MainStep
          rw [zf354MainNext_packProofStep]
          have h1 : (execStep354 sLast (execList354 rest (execStep354 s0 (top, stk)))).1 = 1 := by
            have := hL top stk
            rw [hLeq, List.cons_append, execList354, execList354_append] at this
            simp only [execList354] at this
            exact congrArg Prod.fst this
          simp [h1]

theorem zf354MainHalts_iff_zfInconsistent : Zf354MainHalts ↔ ZFInconsistent :=
  ⟨zfInconsistent_of_zf354MainHalts, zf354MainHalts_of_zfInconsistent⟩

theorem zf354RegHalts_iff_zfInconsistent : Zf354RegHalts ↔ ZFInconsistent :=
  zf354RegHalts_iff_zf354MainHalts.trans zf354MainHalts_iff_zfInconsistent

theorem zf354RegHalts_iff_zf393RegHalts : Zf354RegHalts ↔ Zf393RegHalts :=
  zf354RegHalts_iff_zfInconsistent.trans zf393RegHalts_iff_zfInconsistent.symm

theorem zf354_halts_from_root20_iff_zf393RegHalts {pre : List ℕ} [Fact (pre ≠ [])] :
    (eval (step zf354) ⟨353, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf393RegHalts :=
  (zf354_halts_from_root20_iff_zf354RegHalts (pre := pre)).trans zf354RegHalts_iff_zf393RegHalts

end ConjectureMachines.Zf354
