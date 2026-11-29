/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry
public import Cryptids.Semantics.Zf393.Program

/-!
# Intermediate 344-State ZF Machine (`Cryptids.Zf344`)

`zf344` is obtained from Wade's 393-state machine `zf393` by ten register-level algebraic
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

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf344`
started at `main().0` (`State 343`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts (via `ZFInconsistent`).
-/

@[expose] public section

namespace ConjectureMachines.Zf344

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

/-! ## 1. Definition of `zf344` and Single-Step Lemmas -/

def zf344Trans_0 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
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

def zf344Trans_1 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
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

def zf344Trans_2 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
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

def zf344Trans_3 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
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
          if a == 0 then some (0, .right, 57) else some (1, .right, 343)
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

def zf344Trans_4 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 85)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 64)
      else
        if q.val < 67 then
          if a == 0 then some (0, .right, 133) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 68) else some (1, .right, 72)
    else
      if q.val < 70 then
        if q.val < 69 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 69)
        else
          if a == 0 then some (0, .right, 70) else some (1, .right, 71)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 129) else some (1, .right, 36)
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 73)
        else
          if a == 0 then some (0, .right, 111) else some (0, .left, 59)
      else
        if q.val < 75 then
          if a == 0 then some (0, .right, 67) else some (1, .right, 133)
        else
          if a == 0 then some (0, .right, 67) else some (1, .right, 90)
    else
      if q.val < 78 then
        if q.val < 77 then
          if a == 0 then some (0, .right, 77) else some (1, .right, 78)
        else
          if a == 0 then some (0, .right, 39) else some (0, .left, 59)
      else
        if q.val < 79 then
          if a == 0 then some (0, .right, 106) else some (1, .right, 79)
        else
          if a == 0 then some (0, .right, 118) else some (1, .right, 32)

def zf344Trans_5 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 81)
        else
          if a == 0 then some (0, .right, 82) else none
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 83)
        else
          if a == 0 then some (0, .right, 84) else some (0, .left, 59)
    else
      if q.val < 86 then
        if q.val < 85 then
          if a == 0 then some (0, .right, 46) else some (1, .right, 46)
        else
          if a == 0 then some (0, .right, 99) else some (1, .right, 132)
      else
        if q.val < 87 then
          if a == 0 then some (0, .right, 134) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 88)
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          if a == 0 then some (0, .right, 89) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 137)
      else
        if q.val < 91 then
          if a == 0 then some (0, .right, 109) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 92) else some (1, .right, 66)
    else
      if q.val < 94 then
        if q.val < 93 then
          if a == 0 then some (0, .right, 29) else some (1, .right, 93)
        else
          if a == 0 then some (0, .right, 115) else some (0, .left, 59)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 96) else some (1, .right, 97)

def zf344Trans_6 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 94)
        else
          if a == 0 then some (0, .right, 126) else some (0, .left, 62)
      else
        if q.val < 99 then
          if a == 0 then some (0, .right, 39) else some (1, .right, 95)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 95)
    else
      if q.val < 102 then
        if q.val < 101 then
          if a == 0 then some (0, .right, 44) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 48) else some (0, .left, 61)
      else
        if q.val < 103 then
          if a == 0 then some (0, .right, 46) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 63)
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          if a == 0 then some (0, .right, 44) else some (1, .right, 63)
        else
          if a == 0 then some (0, .right, 29) else some (0, .left, 60)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 31) else some (1, .right, 107)
        else
          if a == 0 then some (0, .right, 40) else some (1, .right, 63)
    else
      if q.val < 110 then
        if q.val < 109 then
          if a == 0 then some (0, .right, 33) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 103)
      else
        if q.val < 111 then
          if a == 0 then some (0, .right, 33) else some (1, .right, 104)
        else
          if a == 0 then some (0, .right, 35) else some (0, .left, 60)

def zf344Trans_7 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 103)
        else
          if a == 0 then some (0, .right, 37) else some (1, .right, 103)
      else
        if q.val < 115 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 104)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 60)
    else
      if q.val < 118 then
        if q.val < 117 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 117)
        else
          if a == 0 then some (0, .right, 30) else some (0, .left, 61)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 32) else some (0, .left, 61)
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 121)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 61)
      else
        if q.val < 123 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 123)
        else
          if a == 0 then some (0, .right, 36) else some (0, .left, 61)
    else
      if q.val < 126 then
        if q.val < 125 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 38) else some (0, .left, 61)
      else
        if q.val < 127 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 102)

def zf344Trans_8 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 101)
        else
          if a == 0 then some (0, .right, 43) else some (0, .left, 60)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 40) else some (0, .left, 61)
    else
      if q.val < 134 then
        if q.val < 133 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 101)
        else
          if a == 0 then some (0, .right, 45) else some (0, .left, 60)
      else
        if q.val < 135 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 135)
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 63)
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 102)
      else
        if q.val < 139 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 101)
        else
          if a == 0 then some (0, .right, 105) else some (1, .right, 108)
    else
      if q.val < 142 then
        if q.val < 141 then
          if a == 0 then some (0, .right, 76) else some (1, .right, 139)
        else
          if a == 0 then some (0, .right, 98) else some (1, .right, 130)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 141) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 122)

def zf344Trans_9 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          if a == 0 then some (0, .right, 142) else some (1, .right, 143)
        else
          if a == 0 then some (0, .right, 116) else some (1, .right, 144)
      else
        if q.val < 147 then
          if a == 0 then some (0, .right, 141) else some (1, .right, 124)
        else
          if a == 0 then some (0, .right, 86) else some (1, .right, 128)
    else
      if q.val < 150 then
        if q.val < 149 then
          if a == 0 then some (0, .right, 146) else some (1, .right, 147)
        else
          if a == 0 then some (0, .right, 147) else some (1, .right, 84)
      else
        if q.val < 151 then
          if a == 0 then some (0, .right, 138) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 86) else some (1, .right, 127)
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          if a == 0 then some (0, .right, 150) else some (1, .right, 151)
        else
          if a == 0 then some (0, .right, 152) else some (1, .right, 132)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 99) else some (1, .right, 153)
        else
          if a == 0 then some (0, .right, 147) else some (1, .right, 46)
    else
      if q.val < 158 then
        if q.val < 157 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 154)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 156)
      else
        if q.val < 159 then
          if a == 0 then some (0, .right, 147) else some (1, .right, 157)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 158)

def zf344Trans_10 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          if a == 0 then some (0, .right, 149) else some (1, .right, 159)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 156)
      else
        if q.val < 163 then
          if a == 0 then some (0, .right, 161) else some (1, .right, 156)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 149)
    else
      if q.val < 166 then
        if q.val < 165 then
          if a == 0 then some (0, .right, 163) else some (1, .right, 154)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 164)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 160) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 148) else some (1, .right, 166)
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          if a == 0 then some (0, .right, 162) else some (1, .right, 159)
        else
          if a == 0 then some (0, .right, 167) else some (1, .right, 168)
      else
        if q.val < 171 then
          if a == 0 then some (0, .right, 84) else some (1, .right, 154)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 170)
    else
      if q.val < 174 then
        if q.val < 173 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 172) else some (1, .right, 171)
      else
        if q.val < 175 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 163) else some (1, .right, 170)

def zf344Trans_11 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 169) else some (1, .right, 176)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 147) else some (1, .right, 155)
        else
          if a == 0 then some (0, .right, 147) else some (1, .right, 154)
    else
      if q.val < 182 then
        if q.val < 181 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 179)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 180)
      else
        if q.val < 183 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 181)
        else
          if a == 0 then some (0, .right, 145) else some (1, .right, 182)
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          if a == 0 then some (0, .right, 85) else some (1, .right, 91)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 184)
      else
        if q.val < 187 then
          if a == 0 then some (0, .right, 147) else some (1, .right, 90)
        else
          if a == 0 then some (0, .right, 147) else some (1, .right, 112)
    else
      if q.val < 190 then
        if q.val < 189 then
          if a == 0 then some (0, .right, 187) else some (1, .right, 122)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 188)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 147) else some (1, .right, 113)

def zf344Trans_12 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          if a == 0 then some (0, .right, 191) else some (1, .right, 124)
        else
          if a == 0 then some (0, .right, 190) else some (1, .right, 192)
      else
        if q.val < 195 then
          if a == 0 then some (0, .right, 175) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 192)
    else
      if q.val < 198 then
        if q.val < 197 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 175)
      else
        if q.val < 199 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 193) else some (1, .right, 198)
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          if a == 0 then some (0, .right, 197) else some (1, .right, 199)
        else
          if a == 0 then some (0, .right, 188) else some (1, .right, 200)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 185)
        else
          if a == 0 then some (0, .right, 202) else some (1, .right, 186)
    else
      if q.val < 206 then
        if q.val < 205 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 175) else some (1, .right, 171)
      else
        if q.val < 207 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 205)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 184)

def zf344Trans_13 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 192)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 208)
      else
        if q.val < 211 then
          if a == 0 then some (0, .right, 203) else some (1, .right, 209)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 210)
    else
      if q.val < 214 then
        if q.val < 213 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 212) else some (1, .right, 189)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 213) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 214)
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          if a == 0 then some (0, .right, 175) else some (1, .right, 215)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 216)
      else
        if q.val < 219 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 188)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 84)
    else
      if q.val < 222 then
        if q.val < 221 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 149)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 175)
      else
        if q.val < 223 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 221)
        else
          if a == 0 then some (0, .right, 161) else some (1, .right, 179)

def zf344Trans_14 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          if a == 0 then some (0, .right, 222) else some (1, .right, 223)
        else
          if a == 0 then some (0, .right, 220) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 219) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 202) else some (1, .right, 226)
    else
      if q.val < 230 then
        if q.val < 229 then
          if a == 0 then some (0, .right, 220) else some (1, .right, 162)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 158)
      else
        if q.val < 231 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 206)
        else
          if a == 0 then some (0, .right, 222) else some (1, .right, 230)
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          if a == 0 then some (0, .right, 229) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 232)
      else
        if q.val < 235 then
          if a == 0 then some (0, .right, 233) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 228) else some (1, .right, 234)
    else
      if q.val < 238 then
        if q.val < 237 then
          if a == 0 then some (0, .right, 235) else some (1, .right, 233)
        else
          if a == 0 then some (0, .right, 175) else some (1, .right, 236)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 206) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 198) else some (1, .right, 238)

def zf344Trans_15 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          if a == 0 then some (0, .right, 206) else some (1, .right, 185)
        else
          if a == 0 then some (0, .right, 176) else some (1, .right, 240)
      else
        if q.val < 243 then
          if a == 0 then some (0, .right, 162) else some (1, .right, 241)
        else
          if a == 0 then some (0, .right, 239) else some (1, .right, 242)
    else
      if q.val < 246 then
        if q.val < 245 then
          if a == 0 then some (0, .right, 218) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 243) else some (1, .right, 244)
      else
        if q.val < 247 then
          if a == 0 then some (0, .right, 227) else some (1, .right, 245)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 246)
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 157)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 203)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 157) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 206)
    else
      if q.val < 254 then
        if q.val < 253 then
          if a == 0 then some (0, .right, 250) else some (1, .right, 251)
        else
          if a == 0 then some (0, .right, 185) else some (1, .right, 155)
      else
        if q.val < 255 then
          if a == 0 then some (0, .right, 253) else some (1, .right, 149)
        else
          if a == 0 then some (0, .right, 254) else some (1, .right, 219)

def zf344Trans_16 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 252) else some (1, .right, 256)
      else
        if q.val < 259 then
          if a == 0 then some (0, .right, 157) else some (1, .right, 229)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 258)
    else
      if q.val < 262 then
        if q.val < 261 then
          if a == 0 then some (0, .right, 259) else some (1, .right, 230)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 198) else some (1, .right, 208)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 180)
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          if a == 0 then some (0, .right, 262) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 264)
      else
        if q.val < 267 then
          if a == 0 then some (0, .right, 261) else some (1, .right, 265)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 164)
    else
      if q.val < 270 then
        if q.val < 269 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 267)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 157)
      else
        if q.val < 271 then
          if a == 0 then some (0, .right, 253) else some (1, .right, 269)
        else
          if a == 0 then some (0, .right, 270) else some (1, .right, 147)

def zf344Trans_17 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          if a == 0 then some (0, .right, 268) else some (1, .right, 271)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 162)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 220) else some (1, .right, 157)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 274)
    else
      if q.val < 278 then
        if q.val < 277 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 179)
        else
          if a == 0 then some (0, .right, 276) else some (1, .right, 179)
      else
        if q.val < 279 then
          if a == 0 then some (0, .right, 275) else some (1, .right, 277)
        else
          if a == 0 then some (0, .right, 273) else some (1, .right, 278)
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          if a == 0 then some (0, .right, 269) else some (1, .right, 279)
        else
          if a == 0 then some (0, .right, 280) else some (1, .right, 164)
      else
        if q.val < 283 then
          if a == 0 then some (0, .right, 281) else some (1, .right, 277)
        else
          if a == 0 then some (0, .right, 272) else some (1, .right, 282)
    else
      if q.val < 286 then
        if q.val < 285 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 283)
        else
          if a == 0 then some (0, .right, 250) else some (1, .right, 284)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 285) else some (1, .right, 274)
        else
          if a == 0 then some (0, .right, 176) else some (1, .right, 230)

def zf344Trans_18 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          if a == 0 then some (0, .right, 286) else some (1, .right, 287)
        else
          if a == 0 then some (0, .right, 218) else some (1, .right, 288)
      else
        if q.val < 291 then
          if a == 0 then some (0, .right, 198) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 290) else some (1, .right, 208)
    else
      if q.val < 294 then
        if q.val < 293 then
          if a == 0 then some (0, .right, 289) else some (1, .right, 291)
        else
          if a == 0 then some (0, .right, 266) else some (1, .right, 292)
      else
        if q.val < 295 then
          if a == 0 then some (0, .right, 268) else some (1, .right, 256)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 149)
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          if a == 0 then some (0, .right, 294) else some (1, .right, 295)
        else
          if a == 0 then some (0, .right, 293) else some (1, .right, 296)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 257) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 195) else some (1, .right, 298)
    else
      if q.val < 302 then
        if q.val < 301 then
          if a == 0 then some (0, .right, 247) else some (1, .right, 299)
        else
          if a == 0 then some (0, .right, 265) else some (1, .right, 244)
      else
        if q.val < 303 then
          if a == 0 then some (0, .right, 198) else some (1, .right, 301)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 192)

def zf344Trans_19 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 303) else some (1, .right, 304)
      else
        if q.val < 307 then
          if a == 0 then some (0, .right, 202) else some (1, .right, 305)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 306)
    else
      if q.val < 310 then
        if q.val < 309 then
          if a == 0 then some (0, .right, 302) else some (1, .right, 307)
        else
          if a == 0 then some (0, .right, 308) else some (1, .right, 164)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 258) else some (1, .right, 309)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 192)
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 311) else some (1, .right, 312)
      else
        if q.val < 315 then
          if a == 0 then some (0, .right, 310) else some (1, .right, 313)
        else
          if a == 0 then some (0, .right, 314) else some (1, .right, 174)
    else
      if q.val < 318 then
        if q.val < 317 then
          if a == 0 then some (0, .right, 300) else some (1, .right, 315)
        else
          if a == 0 then some (0, .right, 122) else some (1, .right, 110)
      else
        if q.val < 319 then
          if a == 0 then some (0, .right, 74) else some (1, .right, 317)
        else
          if a == 0 then some (0, .right, 318) else some (1, .right, 120)

def zf344Trans_20 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          if a == 0 then some (0, .right, 114) else some (1, .right, 319)
        else
          if a == 0 then some (0, .right, 316) else some (1, .right, 320)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 218) else some (1, .right, 321)
        else
          if a == 0 then some (0, .right, 217) else some (1, .right, 322)
    else
      if q.val < 326 then
        if q.val < 325 then
          if a == 0 then some (0, .right, 184) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 324) else some (1, .right, 124)
      else
        if q.val < 327 then
          if a == 0 then some (0, .right, 324) else some (1, .right, 122)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 326)
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          if a == 0 then some (0, .right, 325) else some (1, .right, 327)
        else
          if a == 0 then some (0, .right, 74) else some (1, .right, 328)
      else
        if q.val < 331 then
          if a == 0 then some (0, .right, 323) else some (1, .right, 329)
        else
          if a == 0 then some (0, .right, 201) else some (1, .right, 330)
    else
      if q.val < 334 then
        if q.val < 333 then
          if a == 0 then some (0, .right, 194) else some (1, .right, 331)
        else
          if a == 0 then some (0, .right, 332) else some (1, .right, 191)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 333)
        else
          if a == 0 then some (0, .right, 183) else some (1, .right, 334)

def zf344Trans_21 (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 340 then
    if q.val < 338 then
      if q.val < 337 then
        if a == 0 then some (0, .right, 141) else some (1, .right, 335)
      else
        if a == 0 then some (0, .right, 136) else some (1, .right, 75)
    else
      if q.val < 339 then
        if a == 0 then some (0, .right, 212) else some (1, .right, 337)
      else
        if a == 0 then some (0, .right, 115) else some (1, .right, 338)
  else
    if q.val < 342 then
      if q.val < 341 then
        if a == 0 then some (0, .right, 339) else some (1, .right, 184)
      else
        if a == 0 then some (0, .right, 340) else some (1, .right, 80)
    else
      if q.val < 343 then
        if a == 0 then some (0, .right, 336) else some (1, .right, 341)
      else
        if a == 0 then some (0, .right, 140) else some (1, .right, 342)

def zf344Trans (q : Fin 344) (a : Fin 2) : Option (Fin 2 × Dir × Fin 344) :=
  if q.val < 176 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 32 then
          if q.val < 16 then
            zf344Trans_0 q a
          else
            zf344Trans_1 q a
        else
          zf344Trans_2 q a
      else
        if q.val < 80 then
          if q.val < 64 then
            zf344Trans_3 q a
          else
            zf344Trans_4 q a
        else
          zf344Trans_5 q a
    else
      if q.val < 144 then
        if q.val < 128 then
          if q.val < 112 then
            zf344Trans_6 q a
          else
            zf344Trans_7 q a
        else
          zf344Trans_8 q a
      else
        if q.val < 160 then
          zf344Trans_9 q a
        else
          zf344Trans_10 q a
  else
    if q.val < 272 then
      if q.val < 224 then
        if q.val < 208 then
          if q.val < 192 then
            zf344Trans_11 q a
          else
            zf344Trans_12 q a
        else
          zf344Trans_13 q a
      else
        if q.val < 256 then
          if q.val < 240 then
            zf344Trans_14 q a
          else
            zf344Trans_15 q a
        else
          zf344Trans_16 q a
    else
      if q.val < 320 then
        if q.val < 304 then
          if q.val < 288 then
            zf344Trans_17 q a
          else
            zf344Trans_18 q a
        else
          zf344Trans_19 q a
      else
        if q.val < 336 then
          zf344Trans_20 q a
        else
          zf344Trans_21 q a

def zf344 : Machine 344 2 := ⟨zf344Trans⟩

theorem step_mkL_left344 {q q' : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf344 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf344, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right344 {q q' : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf344 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf344, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right344 {q q' : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf344 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf344, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left344 {q q' : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf344 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf344, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none344 {q : Fin 344} {a : Fin 2}
    (h : zf344Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf344 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf344, h, Tape.mk']

theorem nSteps_mkL_left_scan344 {q : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left344 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan344 {q : Fin 344} {a b : Fin 2}
    (h : zf344Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right344 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]


/-! ## 2. Canonical Root Configuration & 9-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg344 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 344 2 :=
  ⟨343, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf344ScanState : ℕ → Fin 344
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

/-- Boolean check that scanning `rev` from `zf344ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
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

theorem zf344Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf344 rev.length ⟨zf344ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf344ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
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
        have htr0 : zf344Trans (zf344ScanState z) 0 = some (0, .left, zf344ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf344 ⟨zf344ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf344ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left344 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf344Trans (zf344ScanState z) 1 = some (1, .left, zf344ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf344 ⟨zf344ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf344ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left344 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf344Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf344 (2 * (8 - z) + 1) ⟨zf344ScanState z, Tape.mkL default R⟩ =
      some ⟨57, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right344 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf344Trans (zf344ScanState z) 0 = some (0, .left, zf344ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf344 ⟨zf344ScanState z, Tape.mkL default R⟩ =
        some ⟨zf344ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left344 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf344 ⟨57, Tape.mk' default (R.cons 0)⟩ =
        some ⟨57, Tape.mk' default R⟩ := by
      rw [step_mk'_right344 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_344 (R : ListBlank (Fin 2)) :
    step zf344 ⟨57, Tape.mk' default (R.cons 1)⟩ =
      some ⟨343, Tape.mk' LB01 R⟩ :=
  step_mk'_right344 (by rfl) default R

theorem scan_reaches_main0_344 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf344 s ⟨zf344ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨343, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf344Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf344Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_344 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState344 : ℕ → Fin 344
  | 0 => 58
  | _ => 59

def continueState344 : ℕ → Fin 344
  | 0 => 60
  | 1 => 61
  | _ => 62

def isLeafState344 (q : Fin 344) : Bool :=
  29 ≤ q.val && q.val ≤ 48

def isLeafInc344 (q : Fin 344) : Bool :=
  q.val % 2 == 0

def leafReg344 (q : Fin 344) : Fin 10 :=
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

inductive WalkRes344 where
  | halt (q : Fin 344) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 344) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 344) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape344 (q : Fin 344) (walked : List (Fin 2)) : List (Fin 2) → WalkRes344
  | [] => .outOfFuel
  | b :: rem =>
    match zf344Trans q b with
    | none => .halt q walked (b :: rem)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rem else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState344 q' then .regLeaf q' (walked ++ [w]) rem
        else walkTape344 q' (walked ++ [w]) rem
      else .outOfFuel

/-! ## 3. Ported Generic-Prefix Register-Machine Gadgets (`break`, `continue`, `sel`, `inc`, `decnz`) -/

def zf344SelRight (pre : List ℕ) (m : ℕ) (regs : List ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (encodeRegs (pre ++ regs.take (10 - m)))
    ((regsTape (regs.drop (10 - m))).cons 0)

theorem zf344SelRight_zero (pre : List ℕ) (regs : List ℕ) (h : regs.length = 10) :
    zf344SelRight pre 0 regs = ListBlank.append (encodeRegs pre) (regsTape regs) := by
  unfold zf344SelRight
  rw [Nat.sub_zero, List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
    regsTape_nil, default_cons_zero, encodeRegs_append, ListBlank.append_assoc]
  rfl

section GenericPrefix344

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]
theorem continueState_step0 (k : Fin 2) :
    zf344Trans (continueState344 (k.val + 1)) 0 = some (0, .left, continueState344 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 2) :
    zf344Trans (continueState344 (k.val + 1)) 1 = some (0, .left, continueState344 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk2 : k ≤ 2) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf344 s ⟨continueState344 k, Tape.mkL (ListBlank.append rev L) R⟩ =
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
        have hstep : step zf344
            ⟨continueState344 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState344 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left344 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk2 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf344
            ⟨continueState344 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState344 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left344 htr1 _ _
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
      nSteps zf344 s ⟨continueState344 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg344 pre slot ip' regs) := by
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
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_344 0 (by decide) raw.reverse hok_raw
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s ⟨breakState344 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨60, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf344 ⟨58, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨60, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left344 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'0 : k' = 0 := by omega
        have htr0 : zf344Trans (breakState344 (k' + 1)) 0 = some (0, .left, breakState344 k') := by
          subst hk'0; rfl
        have hstep : step zf344
            ⟨breakState344 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState344 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left344 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf344Trans (breakState344 k) 1 = some (0, .left, breakState344 k) := by
        match k with | 0 | 1 => rfl | _ + 2 => omega
      have hstep : step zf344 ⟨breakState344 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState344 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left344 htr1 _ _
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
      nSteps zf344 s ⟨breakState344 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg344 pre (breakSlot k slot P) ip' regs) := by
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
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_344 0 (by decide) ip'.reverse.tail.reverse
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
    have hbounce := zf344Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_344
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
## 4. Moving `00` Selector (`zf344SelRight`, `1.sel`), `1.inc`, `1.decnz`, & Leaf Gadgets
-/

/-- Selector tape suffix with `m` registers (`0 ≤ m ≤ 11`) shifted to the right of `00`:
`encodeRegs (pre ++ regs.take (10 - m))` followed by `(regsTape (regs.drop (10 - m))).cons 0`.
When `m = 0` (`regs.length = 10`), this equals
`ListBlank.append (encodeRegs pre) (regsTape regs)`. -/
theorem ret1_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf344
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have h2 : step zf344
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan344 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf344
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hz2 : step zf344
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan344 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf344
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨58, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf344
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have h2 : step zf344
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan344 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨59, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf344
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hz2 : step zf344
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan344 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf344
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨59, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf344
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan344 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf344
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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

/-- One pass of `1.sel` (`State 17`) on `zf344SelRight pre m regs` (`m < 10`) shifts one register
across `00` (`m ↦ m + 1`) and returns to `6.break.0` (`State 58`). -/
theorem sel_pass_to_61 (m : ℕ) (hm : m < 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨17, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf344SelRight pre m regs))⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (zf344SelRight pre (m + 1) regs))⟩ := by
  have htake : regs.take (10 - m) = regs.take (9 - m) ++ [regs[9 - m]] := by
    have h11 : 10 - m = (9 - m) + 1 := by omega
    rw [h11, List.take_add_one, getElem?_pos regs (9 - m) (by omega), Option.toList_some]
  set v := regs[9 - m]
  set rs_pre := pre ++ regs.take (9 - m)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  have hrs_split : pre ++ regs.take (10 - m) = rs_pre ++ [v] := by
    rw [htake, List.append_assoc]
  unfold zf344SelRight
  rw [hrs_split, encodeRegs_append, encodeRegs_cons, encodeRegs_nil, List.append_nil,
    ListBlank.append_assoc]
  set R_tail := regsTape (regs.drop (10 - m))
  have hs1 : step zf344
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan344 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf344 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf344 (u₀ + 2)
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
      have ha1 := step_mk'_right344 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan344 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right344 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf344 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left344 (by rfl) _ _
  have he0 : step zf344 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left344 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan344 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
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
  have hf0 : step zf344 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right344 (by rfl) _ _
  have he1 : step zf344 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left344 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf344SelRight pre m regs))⟩ =
      some ⟨343, Tape.mk' LB01
        (ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++
          List.replicate (slot - (walked.length + m + 1)) 0)
          (zf344SelRight pre (m + 1) regs))⟩ := by
  set P := walked ++ List.replicate m 1 ++ [0]
  set z := slot - (walked.length + m + 1) - 3
  have hz_eq : slot - (walked.length + m + 1) = z + 3 := by omega
  rw [hz_eq]
  obtain ⟨s₁, _, hs₁⟩ := @sel_pass_to_61 pre hpre m hm z regs hregs
    (ListBlank.append P.reverse LB01)
  set R_sel := ListBlank.append (List.replicate (z + 3) 0) (zf344SelRight pre (m + 1) regs)
  have hP_rev : ListBlank.append P.reverse LB01 =
      (ListBlank.append (walked ++ List.replicate m 1).reverse LB01).cons 0 := by
    simp [P, List.reverse_append]
  have hb0 : step zf344 ⟨58, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨60, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left344 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_344 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf344SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf344
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan344 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf344
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf344 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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

/-- `1.inc` (`State 13`) on `zf344SelRight pre (10 - r.val) regs` increments `regs[r.val]`
and returns to `6.break.0` (`State 58`). -/
theorem inc_pass_to_61 (r : Fin 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨13, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf344SelRight pre (10 - r.val) regs))⟩ =
      some ⟨58, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0)
          (ListBlank.append (encodeRegs pre) (regsTape (regs.set r.val (regs[r.val] + 1)))))⟩ := by
  have hsub : 10 - (10 - r.val) = r.val := by omega
  unfold zf344SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf344
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan344 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf344 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf344 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right344 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan344 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right344 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf344
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left344 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
          (zf344SelRight pre (10 - r.val) regs))⟩ =
      some (@rootCfg344 pre (breakSlot 0 slot walked) (retStack walked)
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right344 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf344 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right344 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan344 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right344 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf344 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right344 (by rfl) L default
    have h2 : step zf344 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left344 (by rfl), default_cons_zero]
    have h3 : step zf344 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left344 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf344
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right344 (by rfl) _ _
    have h2 : step zf344
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right344 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan344 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf344 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left344 (by rfl) _ _
    have h4 : step zf344 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left344 (by rfl) _ _
    have h5 : step zf344
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right344 (by rfl) _ _
    have h6 : step zf344
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right344 (by rfl) _ _
    rw [hL_u_eq] at hscan h3
    obtain ⟨s_rest, _, hrest⟩ := ih (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0)
    have henc_u : (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) =
        ListBlank.append (encodeReg u).reverse L := by
      rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
    rw [henc_u] at h6
    rw [henc_u, ← ListBlank.append_assoc, ← List.reverse_append, ← encodeRegs_cons] at hrest
    exact ⟨_, by omega, step_nSteps h1 (step_nSteps h2 (nSteps_bind_eq hscan
      (step_nSteps h3 (step_nSteps h4 (step_nSteps h5 (step_nSteps h6 hrest))))))⟩

/-- `1.decnz` (`State 5`) on `zf344SelRight pre (10 - r.val) regs` shifts `slot` right by `+ 1`,
returning to `59` (`6.break.1`) with `regs` when `regs[r.val] = 0`, or to `58` (`6.break.0`)
with `regs.set r.val (regs[r.val] - 1)` when `0 < regs[r.val]`. -/
theorem decnz_pass_to_break (r : Fin 10) (z : ℕ) (regs : List ℕ) (hregs : regs.length = 10)
    (L : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨5, Tape.mk' L
        (ListBlank.append (List.replicate (z + 3) 0) (zf344SelRight pre (10 - r.val) regs))⟩ =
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
  unfold zf344SelRight
  rw [hsub]
  set rs_pre := pre ++ regs.take r.val
  set R_after := regsTape (regs.drop r.val)
  have hs1 : step zf344
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right344 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan344 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf344
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf344
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right344 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right344 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf344 s_sh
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
  have hscan_v := nSteps_mk'_right_scan344 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf344
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left344 (by rfl) _ _
  have hd1 : step zf344
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left344 (by rfl) _ _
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
    have hg0 : step zf344 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left344 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan344 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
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
    have hg1 : step zf344
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right344 (by rfl) _ _
    have hh1 : step zf344
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right344 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf344 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
          (zf344SelRight pre (10 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg344 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg344 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
def regIncStage3_344 : Fin 10 → Fin 344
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
def regDecnzStage3_344 : Fin 10 → Fin 344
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

theorem isLeafState_iff (q : Fin 344) :
    (29 ≤ q.val ∧ q.val ≤ 48) ↔
      (∃ r : Fin 10, q = regIncStage3_344 r) ∨ (∃ r : Fin 10, q = regDecnzStage3_344 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 9) :
    zf344Trans (regIncStage3_344 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_344 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 9) :
    zf344Trans (regDecnzStage3_344 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_344 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 10) :
    zf344Trans (regIncStage3_344 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 10) :
    zf344Trans (regDecnzStage3_344 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 10) (j : ℕ) (hj : r.val + j ≤ 9)
    (L R : ListBlank (Fin 2)) :
    nSteps zf344 j ⟨regIncStage3_344 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_344 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf344Trans (regIncStage3_344 r) 1 =
        some (1, .right, regIncStage3_344 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right344 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 10).val + j ≤ 9 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 10).val + j, by omega⟩ : Fin 10) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 10) (j : ℕ) (hj : r.val + j ≤ 9)
    (L R : ListBlank (Fin 2)) :
    nSteps zf344 j ⟨regDecnzStage3_344 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_344 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf344Trans (regDecnzStage3_344 r) 1 =
        some (1, .right, regDecnzStage3_344 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right344 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 10).val + j ≤ 9 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 10).val + j, by omega⟩ : Fin 10) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf344 ↔ Zf393RegHalts`
-/

theorem leafReg344_inc_spec (q : Fin 344) (hl : isLeafState344 q = true) (hi : isLeafInc344 q = true) :
    q = regIncStage3_344 (leafReg344 q) := by
  revert q hl hi; decide

theorem leafReg344_decnz_spec (q : Fin 344) (hl : isLeafState344 q = true) (hi : isLeafInc344 q = false) :
    q = regDecnzStage3_344 (leafReg344 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 344) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 344 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape344_sound (q : Fin 344) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape344 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf344 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf344 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf344 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf344 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape344]
    rcases htr : zf344Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none344 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left344 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf344 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right344 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState344 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape344 q' (walked ++ [w]) rem' with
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

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 343`):
runs all `(10 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 10 - r.val`) followed by
`1.inc`, landing at `@rootCfg344 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape344 343 [] walked = .regLeaf (regIncStage3_344 r) walked [])
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧
      nSteps zf344 s
        ⟨343, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg344 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf344 sw
        ⟨343, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_344 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape344_sound 343 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 10 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf344 s
        ⟨343, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf344SelRight pre m regs))))⟩ =
        some (@rootCfg344 pre (breakSlot 0 slot walked) (retStack walked)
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
              (zf344SelRight pre (10 - r.val) regs))))
      have hones := stage3_walk_ones_inc r (9 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf344SelRight pre (10 - r.val) regs)))
      have hr10 : (⟨r.val + (9 - r.val), by omega⟩ : Fin 10) = 9 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf344
          ⟨regIncStage3_344 9, Tape.mk'
            (ListBlank.append (List.replicate (9 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
                (zf344SelRight pre (10 - r.val) regs)))⟩ =
          some ⟨13, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf344SelRight pre (10 - r.val) regs))⟩ := by
        have h := step_mk'_right344 (q := regIncStage3_344 9) (q' := 13) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf344SelRight pre (10 - r.val) regs))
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
            (zf344SelRight pre m regs)))
      have hones := stage3_walk_ones_inc r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf344SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf344Trans (regIncStage3_344 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf344
          ⟨regIncStage3_344 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf344SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf344SelRight pre m regs))⟩ := by
        have h := step_mk'_right344 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf344SelRight pre m regs))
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
  simp only [List.replicate_zero, Nat.add_zero, zf344SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 343`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 10) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape344 343 [] walked = .regLeaf (regDecnzStage3_344 r) walked [])
    (hsl : walked.length + (10 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 10) :
    ∃ s, 1 ≤ s ∧
      nSteps zf344 s
        ⟨343, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg344 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg344 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf344 sw
        ⟨343, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_344 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape344_sound 343 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 10 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf344 s
        ⟨343, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf344SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg344 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg344 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
              (zf344SelRight pre (10 - r.val) regs))))
      have hones := stage3_walk_ones_decnz r (9 - r.val) (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append [1]
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf344SelRight pre (10 - r.val) regs)))
      have hr10 : (⟨r.val + (9 - r.val), by omega⟩ : Fin 10) = 9 := by ext; dsimp; omega
      rw [hr10] at hones
      have hs10 : step zf344
          ⟨regDecnzStage3_344 9, Tape.mk'
            (ListBlank.append (List.replicate (9 - r.val) 1)
              (ListBlank.append walked.reverse LB01))
            (ListBlank.append [1]
              (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
                (zf344SelRight pre (10 - r.val) regs)))⟩ =
          some ⟨5, Tape.mk'
            (ListBlank.append (walked ++ List.replicate (10 - r.val) 1).reverse
              LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
              (zf344SelRight pre (10 - r.val) regs))⟩ := by
        have h := step_mk'_right344 (q := regDecnzStage3_344 9) (q' := 5) (a := 1) (b := 1) (by rfl)
          (ListBlank.append (List.replicate (9 - r.val) 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + (10 - r.val))) 0)
            (zf344SelRight pre (10 - r.val) regs))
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
            (zf344SelRight pre m regs)))
      have hones := stage3_walk_ones_decnz r m (by omega)
        (ListBlank.append walked.reverse LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
          (zf344SelRight pre m regs))
      have hsub_z : slot - (walked.length + m) =
          (slot - (walked.length + m + 1)) + 1 := by omega
      rw [hsub_z, List.replicate_succ, ListBlank.append] at hsw hones ⊢
      have htr0 : zf344Trans (regDecnzStage3_344 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf344
          ⟨regDecnzStage3_344 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf344SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf344SelRight pre m regs))⟩ := by
        have h := step_mk'_right344 htr0
          (ListBlank.append (List.replicate m 1)
            (ListBlank.append walked.reverse LB01))
          (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
            (zf344SelRight pre m regs))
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
  simp only [List.replicate_zero, Nat.add_zero, zf344SelRight_zero pre regs hregs,
    ListBlank.append, List.append_assoc, ListBlank.append_assoc] at hs ⊢
  exact ⟨s, hs1, hs⟩



/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 54`), `zf344RegStep`, and `slot 20 -> 54` -/

def staysInDag344 : Fin 344 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf344Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState344 q') && staysInDag344 q' xs
    | _ => false

theorem staysInDag344_prefix (q : Fin 344) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag344 q w = true) :
    staysInDag344 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag344] at hw ⊢
      rcases htr : zf344Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape344_staysInDag (q : Fin 344) (walked p rest : List (Fin 2))
    (hp : staysInDag344 q p = true) :
    ∃ q', walkTape344 q walked (p ++ rest) = walkTape344 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag344] at hp
    rcases htr : zf344Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape344, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape344_zeros_tail (q : Fin 344) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape344 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape344]
    rcases zf344Trans q 0 with _ | ⟨w, d, q'⟩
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
          by_cases hleaf : isLeafState344 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape344_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag344 343 ip.dropLast = true) :
    match walkTape344 343 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape344_zeros_tail 343 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape344 343 [] (ip ++ List.replicate n 0) =
        walkTape344 343 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape344_staysInDag 343 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape344]
    rcases zf344Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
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
          by_cases hleaf : isLeafState344 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape344_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed344 : WalkRes344 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (10 - (leafReg344 q).val) + 3
  | .outOfFuel => 1000

def trailZeros344 : List (Fin 2) → ℕ
  | [] => 0
  | b :: xs => if b == 0 then trailZeros344 xs + 1 else 0

theorem scanZerosOk8_cons_rev (z : ℕ) (xs : List (Fin 2))
    (hok : scanZerosOk8 0 (xs ++ [1]) = true)
    (hz : ∀ k, k ≤ trailZeros344 xs → k + z ≤ 8) :
    scanZerosOk8 z (xs ++ [1]) = true := by
  induction xs generalizing z with
  | nil => simp [scanZerosOk8]
  | cons a rest ih =>
    rcases fin2_cases a with rfl | rfl
    · have htz : trailZeros344 (0 :: rest) = trailZeros344 rest + 1 := rfl
      have hz8 : ¬ (8 ≤ z) := by have := hz 1 (by rw [htz]; omega); omega
      simp only [List.cons_append, scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte, hz8]
      exact ih (z + 1) (scanZerosOk8_tail hok) (fun k hk => by
        have := hz (k + 1) (by rw [htz]; omega); omega)
    · exact hok

theorem scanZerosOk8_snoc_bit (walked : List (Fin 2)) (w : Fin 2)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (htz : (if w = 0 then trailZeros344 walked.reverse + 1 else 0) ≤ 8) :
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

def dagSafe344 : ℕ → Fin 344 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf344Trans q b with
      | none => depth + 1 ≤ 54
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 54 &&
        ((58 ≤ q'.val && q'.val ≤ 59) || (60 ≤ q'.val && q'.val ≤ 62 && q'.val - 60 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState344 q' then
          depth + 1 + (10 - (leafReg344 q').val) + 3 ≤ 54
        else
          dagSafe344 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

set_option maxHeartbeats 0 in
-- Exhaustive static DAG safety check across all paths from main().0.
theorem dagSafe344_root : dagSafe344 66 343 0 0 0 = true := by
  decide

theorem dagSafe344_sound (fuel : ℕ) (q : Fin 344) (walked rest : List (Fin 2))
    (hsafe : dagSafe344 fuel q walked.length (trailZeros344 walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape344 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 54 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape344 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape344 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 54 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag344 q suf = true) ∧
      ((58 ≤ q'.val ∧ q'.val ≤ 59) ∨ (60 ≤ q'.val ∧ q'.val ≤ 62 ∧ q'.val - 60 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape344 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape344 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState344 q' = true ∧
      w_l.length + (10 - (leafReg344 q').val) + 3 ≤ 54 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag344 q suf.dropLast = true ∧
        walkTape344 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape344 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape344 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe344] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe344, Bool.and_eq_true] at hsafe
      have hb : (match zf344Trans q b with
        | none => walked.length + 1 ≤ 54
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 54 &&
          ((58 ≤ q'.val && q'.val ≤ 59) || (60 ≤ q'.val && q'.val ≤ 62 && q'.val - 60 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros344 walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState344 q' then
            walked.length + 1 + (10 - (leafReg344 q').val) + 3 ≤ 54
          else
            dagSafe344 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape344]
      rcases htr : zf344Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape344, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape344, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape344, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape344, htr]⟩
        | right =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨hwb, hnz, hrest⟩ := hb
          subst hwb
          simp only [BEq.rfl, ↓reduceIte]
          have hok' : scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true :=
            scanZerosOk8_snoc_bit walked w hok hnz
          have hlen' : (walked ++ [w]).length = walked.length + 1 := by simp
          have htz' : trailZeros344 (walked ++ [w]).reverse =
              if w = 0 then trailZeros344 walked.reverse + 1 else 0 := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            rcases fin2_cases w with rfl | rfl <;> rfl
          have hcnt' : (walked ++ [w]).count 1 =
              if w = 1 then walked.count 1 + 1 else walked.count 1 := by
            rw [List.count_append]
            rcases fin2_cases w with rfl | rfl
            · exact Nat.add_zero _
            · rfl
          by_cases hleaf : isLeafState344 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape344, htr, hleaf]⟩,
              fun ext => by simp [walkTape344, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape344, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape344 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape344, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape344_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape344, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag344, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape344, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape344, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape344] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag344, htr, hleaf, hsuf_st], by
                  simp [walkTape344, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape344, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape344, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf344RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape344 343 [] (c.ip ++ List.replicate 66 0) with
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
    let r := (leafReg344 q').val
    let v := c.regs.getD r 0
    if isLeafInc344 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf344RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf344RegStep c).bind (zf344RegNSteps n)

def Zf344RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf344RegNSteps n c₀ = some c ∧ zf344RegStep c = none

def zf344RegInit : Zf393RegCfg := ⟨[], List.replicate 10 0⟩

def Zf344RegHalts : Prop :=
  Zf344RegHaltsFrom zf344RegInit

theorem zf344RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf344RegNSteps n c₀ = some c) (h2 : zf344RegStep c = some c') :
    zf344RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf344RegNSteps, h2]
  | succ m ih =>
    simp only [zf344RegNSteps] at h1 ⊢
    rcases hst : zf344RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf344RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf344RegNSteps (m + n) c₀ = (zf344RegNSteps m c₀).bind (zf344RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf344RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf344RegNSteps]
    rcases zf344RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot344 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape344 343 [] (c.ip ++ List.replicate 66 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 58 => breakSlot 0 slot w
    | 59 => breakSlot 1 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg344 q').val
    let v := c.regs.getD r 0
    if isLeafInc344 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk344 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed344 (walkTape344 343 [] (ip ++ List.replicate 66 0)) ≤ slot

theorem stepSlotOk344_of_ge_54 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 54) (hsl : 54 ≤ slot) :
    stepSlotOk344 ip slot = true := by
  have hs := dagSafe344_sound 66 343 [] (ip ++ List.replicate 66 0) dagSafe344_root rfl (by simp)
  unfold stepSlotOk344
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape344 343 [] (ip ++ List.replicate 66 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed344]; omega
  · rw [hwalk] at hs; simp only [walkNeed344]; omega
  · rw [hwalk] at hs; simp only [walkNeed344]; omega
  · rw [hwalk] at hs; exact False.elim hs

theorem tm_simulates_zf344RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 10) (hdag_in : staysInDag344 343 c.ip.dropLast = true)
    (hok_sl : stepSlotOk344 c.ip slot = true) :
    match zf344RegStep c with
    | none =>
      ∃ s ch, nSteps zf344 s (@rootCfg344 pre slot c.ip c.regs) = some ch ∧ step zf344 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 10 ∧ c'.ip.length ≤ 54 ∧
        staysInDag344 343 c'.ip.dropLast = true ∧ slot ≤ nextSlot344 c slot ∧
        nSteps zf344 s (@rootCfg344 pre slot c.ip c.regs) =
          some (@rootCfg344 pre (nextSlot344 c slot) c'.ip c'.regs) := by
  have hs := dagSafe344_sound 66 343 [] (c.ip ++ List.replicate 66 0) dagSafe344_root rfl (by simp)
  unfold stepSlotOk344 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf344RegStep nextSlot344
  rcases hwalk : walkTape344 343 [] (c.ip ++ List.replicate 66 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed344] at hneed_sl
    have hmatch : ∃ r_s, walkTape344 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .halt q_h w_h r_s := by
      by_cases hpad : slot - c.ip.length ≤ 66
      · have hsplit : c.ip ++ List.replicate 66 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (66 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 66 0) ++ List.replicate (slot - c.ip.length - 66) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hws := walkTape344_sound 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg344 pre slot c.ip c.regs =
        treeWalkCfg 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg344, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_lepad, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed344] at hneed_sl
    have hmatch : ∃ r_s, walkTape344 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .jumpLeft q' w_j r_s := by
      by_cases hpad : slot - c.ip.length ≤ 66
      · have hsplit : c.ip ++ List.replicate 66 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (66 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 66 0) ++ List.replicate (slot - c.ip.length - 66) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape344_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape344_sound 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg344 pre slot c.ip c.regs =
        treeWalkCfg 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg344, treeWalkCfg, ListBlank.append_assoc]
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
        have hq_eq : q' = breakState344 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag344_prefix 343 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag344_prefix 343 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState344 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag344_prefix 343 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag344_prefix 343 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · have hmatch_q : q'.val = 60 ∨ q'.val = 61 ∨ q'.val = 62 :=
        if h0 : q'.val = 60 then Or.inl h0
        else if h1 : q'.val = 61 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 62 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState344 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag344_prefix 343 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState344 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag344_prefix 343 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState344 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag344_prefix 343 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, hw_need, hw_lepad, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed344] at hneed_sl
    have hmatch : ∃ r_s, walkTape344 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .regLeaf q' w_l r_s := by
      by_cases hpad : slot - c.ip.length ≤ 66
      · have hsplit : c.ip ++ List.replicate 66 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (66 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 66 0) ++ List.replicate (slot - c.ip.length - 66) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape344_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape344_sound 343 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg344 pre slot c.ip c.regs =
        ⟨343, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg344; rw [hcat]
    have hlt_r : (leafReg344 q').val < c.regs.length := hregs.symm ▸ (leafReg344 q').isLt
    have hgetD : c.regs.getD (leafReg344 q').val 0 = c.regs[(leafReg344 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg344 q').val hlt_r]
    have hw_l_le : w_l.length ≤ 54 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hw_need)
    have hip0_len : (retStack w_l).length ≤ 54 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
    have hdag0 : staysInDag344 343 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag344_prefix 343 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc344 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg344_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg344 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg344_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg344 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg344 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 54 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
        have hdag1 : staysInDag344 343 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag344_prefix 343 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

def simStepWithSlot344 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk344 st.1.ip st.2 then
    match zf344RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot344 st.1 st.2)
  else none

def simNWithSlot344 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot344 st).bind (simNWithSlot344 n)

def ip52 : List (Fin 2) := [1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1]
def regs52 : List ℕ := [0, 5, 0, 0, 0, 0, 0, 0, 1, 0]
def cfg52 : Zf393RegCfg := ⟨ip52, regs52⟩

set_option maxHeartbeats 0 in
-- Concrete 52-step register simulation verifying slot growth from 20 to 54.
theorem sim52_reaches_54 :
    simNWithSlot344 52 (zf344RegInit, 20) = some (cfg52, 54) := by
  decide

theorem simNWithSlot344_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 10) (hip0 : c₀.ip.length ≤ 54)
    (hdag : staysInDag344 343 c₀.ip.dropLast = true)
    (hsim : simNWithSlot344 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf344RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 10 ∧ c₁.ip.length ≤ 54 ∧
    staysInDag344 343 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf344 s (@rootCfg344 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg344 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot344, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot344, simStepWithSlot344] at hsim
    by_cases hok : stepSlotOk344 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf344RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf344RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot344 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf344RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot54_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 10) (hip0 : c₀.ip.length ≤ 54)
    (hdag0 : staysInDag344 343 c₀.ip.dropLast = true) (hsl0 : 54 ≤ sl₀) :
    (eval (step zf344) (@rootCfg344 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf344RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf344RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 54 ≤ sl ∧
        c.regs.length = 10 ∧ c.ip.length ≤ 54 ∧ staysInDag344 343 c.ip.dropLast = true ∧
        zf344RegNSteps n c₀ = some c ∧
        nSteps zf344 s (@rootCfg344 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg344 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ m ih =>
        rcases ih with h | ⟨sl, s, c, hms, hsl, hregs, hip, hdag, hnm, htm⟩
        · exact Or.inl h
        · have hok := stepSlotOk344_of_ge_54 c.ip sl hip hsl
          have hstep := tm_simulates_zf344RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf344RegStep c with _ | c'
          · exact Or.inl ⟨m, c, hnm, hst⟩
          · rw [hst] at hstep
            obtain ⟨ds, hds, hregs', hip', hdag', hsl', hds_tm⟩ := hstep
            exact Or.inr ⟨nextSlot344 c sl, s + ds, c', by omega, le_trans hsl hsl',
              hregs', hip', hdag', zf344RegNSteps_snoc m c₀ c c' hnm hst,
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
    have hreach : ∀ k : ℕ, ∀ ck, zf344RegNSteps k c₀ = some ck →
        ∃ sl s, 54 ≤ sl ∧ ck.regs.length = 10 ∧ ck.ip.length ≤ 54 ∧
          staysInDag344 343 ck.ip.dropLast = true ∧
          nSteps zf344 s (@rootCfg344 pre sl₀ c₀.ip c₀.regs) =
            some (@rootCfg344 pre sl ck.ip ck.regs) := by
      intro k
      induction k with
      | zero =>
        intro ck h0; obtain rfl := Option.some.inj h0
        exact ⟨sl₀, 0, hsl0, hregs0, hip0, hdag0, rfl⟩
      | succ m ih =>
        intro ck hmk
        have hstep_dec : ∃ cm, zf344RegNSteps m c₀ = some cm ∧ zf344RegStep cm = some ck := by
          rw [show m + 1 = m + 1 from rfl, zf344RegNSteps_add] at hmk
          rcases hm : zf344RegNSteps m c₀ with _ | cm
          · rw [hm] at hmk; cases hmk
          · rw [hm, Option.bind_some] at hmk
            simp only [zf344RegNSteps] at hmk
            rcases hst : zf344RegStep cm with _ | c'
            · rw [hst] at hmk; cases hmk
            · rw [hst, Option.bind_some] at hmk
              exact ⟨cm, rfl, by rw [hst, Option.some.inj hmk]⟩
        obtain ⟨cm, hm, hst⟩ := hstep_dec
        obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := ih cm hm
        have hok := stepSlotOk344_of_ge_54 cm.ip sl hip hsl
        have hsim := tm_simulates_zf344RegStep_of_slot (pre := pre) hregs hdag hok
        rw [hst] at hsim
        obtain ⟨ds, _, hregs', hip', hdag', hsl', hds_tm⟩ := hsim
        exact ⟨nextSlot344 cm sl, s + ds, le_trans hsl hsl', hregs', hip', hdag',
          nSteps_bind_eq htm hds_tm⟩
    obtain ⟨sl, s₁, hsl, hregs, hip, hdag, htm₁⟩ := hreach n cf hnf
    have hok := stepSlotOk344_of_ge_54 cf.ip sl hip hsl
    have hsim := tm_simulates_zf344RegStep_of_slot (pre := pre) hregs hdag hok
    rw [hnone] at hsim
    obtain ⟨s₂, ch, hs₂, hhalt⟩ := hsim
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq htm₁ hs₂, hhalt⟩

theorem zf344RegHaltsFrom_shift {n : ℕ} {c₀ c₁ : Zf393RegCfg}
    (hn : zf344RegNSteps n c₀ = some c₁) :
    Zf344RegHaltsFrom c₀ ↔ Zf344RegHaltsFrom c₁ := by
  constructor
  · rintro ⟨m, cf, hm, hnone⟩
    by_cases hle : n ≤ m
    · have hsplit : m = n + (m - n) := by omega
      rw [hsplit, zf344RegNSteps_add, hn, Option.bind_some] at hm
      exact ⟨m - n, cf, hm, hnone⟩
    · exfalso
      have hsplit : n = m + (n - m) := by omega
      rw [hsplit, zf344RegNSteps_add, hm, Option.bind_some] at hn
      obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
      rw [hk, zf344RegNSteps, hnone, Option.bind_none] at hn
      cases hn
  · rintro ⟨m, cf, hm, hnone⟩
    exact ⟨n + m, cf, by rw [zf344RegNSteps_add, hn, Option.bind_some, hm], hnone⟩

theorem zf344_halts_from_root20_iff_zf344RegHalts :
    (eval (step zf344) ⟨343, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf344RegHalts := by
  let _ := ‹Fact (pre ≠ [])›
  have hpre0 : Fact (pre ++ [0] ≠ []) := ⟨by simp⟩
  have hroot0 : ⟨343, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩ =
      @rootCfg344 (pre ++ [0]) 20 zf344RegInit.ip zf344RegInit.regs := by
    have hrep11 : List.replicate 11 (0 : ℕ) = [0] ++ List.replicate 10 0 := rfl
    simp only [ConjectureMachines.ZfRootEntry.rootTape, Zf393.Layer1.rootCfg, rootCfg344,
      zf344RegInit, regsTape, hrep11, encodeRegs_append, List.append_assoc, ListBlank.append_assoc]
  rw [hroot0]
  obtain ⟨hreg42, hregs52, hip52, hdag61, s42, htm61⟩ :=
    @simNWithSlot344_sound (pre ++ [0]) hpre0 52 zf344RegInit cfg52 20 54
      rfl (by decide) rfl sim52_reaches_54
  rw [nSteps_eval_dom htm61,
    @halts_from_slot54_iff (pre ++ [0]) hpre0 _ _ hregs52 hip52 hdag61 (le_refl 54),
    ← zf344RegHaltsFrom_shift hreg42]
  rfl

end GenericPrefix344

/-! ## 5. Logical 10-Register Machine & Equivalence with `Zf393MainHalts` (`Zf393RegHalts`) -/

def logLeafReg344 (q : Fin 344) : ℕ :=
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

theorem nine_sub_leafReg344_eq_logLeafReg344 (q : Fin 344) :
    9 - (leafReg344 q).val = logLeafReg344 q := by
  revert q; decide

def evalStack344 (ip : List (Fin 2)) : StackInstr :=
  match walkTape344 343 [] (ip ++ List.replicate 66 0) with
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
    if isLeafInc344 q' then
      .inc (logLeafReg344 q') (retStack walked)
    else
      .decnz (logLeafReg344 q') (retStack walked) (popBreakRev 1 walked.reverse).reverse

def zf344LogStep (c : ZfLogCfg) : Option ZfLogCfg :=
  match evalStack344 c.stack with
  | .halt => none
  | .jump s' => some ⟨s', c.regs⟩
  | .inc r s_succ => some ⟨s_succ, c.regs.set r (c.regs.getD r 0 + 1)⟩
  | .decnz r s_succ s_fail =>
    let v := c.regs.getD r 0
    if v == 0 then some ⟨s_fail, c.regs⟩
    else some ⟨s_succ, c.regs.set r (v - 1)⟩

def zf344LogNSteps : ℕ → ZfLogCfg → Option ZfLogCfg
  | 0, c => some c
  | n + 1, c => (zf344LogStep c).bind (zf344LogNSteps n)

def zf344LogInit : ZfLogCfg := ⟨[], List.replicate 10 0⟩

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

def Zf344LogHalts : Prop :=
  ∃ n c, zf344LogNSteps n zf344LogInit = some c ∧ zf344LogStep c = none

theorem zf344LogNSteps_zero (c : ZfLogCfg) : zf344LogNSteps 0 c = some c := rfl
theorem zf344LogNSteps_succ (n : ℕ) (c : ZfLogCfg) :
    zf344LogNSteps (n + 1) c = (zf344LogStep c).bind (zf344LogNSteps n) := rfl
theorem zf344LogStep_one {c c' : ZfLogCfg} (h : zf344LogStep c = some c') :
    zf344LogNSteps 1 c = some c' := by simp [zf344LogNSteps, h]
theorem step_zf344LogNSteps {n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf344LogStep c₁ = some c₂) (h2 : zf344LogNSteps n c₂ = some c₃) :
    zf344LogNSteps (n + 1) c₁ = some c₃ := by simp [zf344LogNSteps, h1, h2]
theorem zf344LogNSteps_add (m n : ℕ) (c : ZfLogCfg) :
    zf344LogNSteps (m + n) c = (zf344LogNSteps m c).bind (zf344LogNSteps n) := by
  induction m generalizing c with
  | zero => simp [zf344LogNSteps]
  | succ m ih =>
    rw [Nat.succ_add, zf344LogNSteps_succ, zf344LogNSteps_succ]
    cases zf344LogStep c with
    | none => rfl
    | some c' => exact ih c'
theorem zf344LogNSteps_bind_eq {m n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf344LogNSteps m c₁ = some c₂) (h2 : zf344LogNSteps n c₂ = some c₃) :
    zf344LogNSteps (m + n) c₁ = some c₃ := by rw [zf344LogNSteps_add, h1, Option.bind_some, h2]
theorem zf344LogNSteps_of_halt {c : ZfLogCfg} (h : zf344LogStep c = none) {k : ℕ} (hk : 1 ≤ k) :
    zf344LogNSteps k c = none := by
  cases k with
  | zero => omega
  | succ k => simp [zf344LogNSteps_succ, h]

theorem zf344RegStep_eq_zf344LogStep (ip : List (Fin 2)) {regs : List ℕ}
    (hlen : regs.length = 10) :
    zf344RegStep ⟨ip, regs.reverse⟩ =
      (zf344LogStep ⟨ip, regs⟩).map (fun c' => ⟨c'.stack, c'.regs.reverse⟩) := by
  unfold zf344RegStep zf344LogStep evalStack344
  generalize walkTape344 343 [] (ip ++ List.replicate 66 0) = out
  cases out with
  | halt _ _ _ => rfl
  | outOfFuel => rfl
  | jumpLeft q' walked _ =>
    dsimp only
    split <;> simp [Option.map]
  | regLeaf q' walked _ =>
    dsimp only
    obtain ⟨hget, hset⟩ := rev10_getD_set hlen (leafReg344 q')
    rw [nine_sub_leafReg344_eq_logLeafReg344 q'] at hget hset
    rcases isLeafInc344 q' with _ | _
    · rw [hget]
      by_cases hz : regs.getD (logLeafReg344 q') 0 = 0
      · simp only [Bool.false_eq_true, ↓reduceIte, hz, BEq.rfl, Option.map]
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, Option.map, hset]
    · simp only [↓reduceIte, Option.map, hget, hset]

theorem zf344LogStep_length {c c' : ZfLogCfg} (hlen : c.regs.length = 10)
    (hs : zf344LogStep c = some c') : c'.regs.length = 10 := by
  unfold zf344LogStep at hs
  rcases h : evalStack344 c.stack with _ | s' | ⟨r, s_succ⟩ | ⟨r, s_succ, s_fail⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; injection hs with h'; rw [← h']; exact hlen
  · rw [h] at hs; injection hs with h'; rw [← h']; simp [hlen]
  · rw [h] at hs
    dsimp only at hs
    rcases hz : (c.regs.getD r 0 == 0) with _ | _
    · rw [hz] at hs; injection hs with h'; rw [← h']; simp [hlen]
    · rw [hz] at hs; injection hs with h'; rw [← h']; exact hlen

theorem zf344RegHalts_iff_zf344LogHalts :
    Zf344RegHalts ↔ Zf344LogHalts := by
  have hinit : zf344RegInit = ⟨zf344LogInit.stack, zf344LogInit.regs.reverse⟩ := rfl
  constructor
  · rintro ⟨n, ch, hn, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 10 →
        zf344RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ch →
        ∃ chL, zf344LogNSteps m cL = some chL ∧ chL.regs.length = 10 ∧
          ch = ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; exact ⟨cL, rfl, hlen, hm'.symm⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf344RegNSteps, zf344RegStep_eq_zf344LogStep cL.stack hlen] at hm
        rcases hs : zf344LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs] at hm
          rw [zf344LogNSteps_succ, hs, Option.bind_some]
          exact ih cL' (zf344LogStep_length hlen hs) hm
    obtain ⟨chL, hnL, hlenL, rfl⟩ := aux n zf344LogInit rfl (by rwa [← hinit])
    rw [zf344RegStep_eq_zf344LogStep chL.stack hlenL] at hnone
    rcases hs : zf344LogStep chL with _ | _
    · exact ⟨n, chL, hnL, hs⟩
    · rw [hs] at hnone; cases hnone
  · rintro ⟨n, chL, hnL, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 10 →
        zf344LogNSteps m cL = some chL →
        chL.regs.length = 10 ∧
          zf344RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; subst hm'; exact ⟨hlen, rfl⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf344LogNSteps] at hm
        rcases hs : zf344LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs, Option.bind_some] at hm
          simp only [zf344RegNSteps, zf344RegStep_eq_zf344LogStep cL.stack hlen, hs]
          exact ih cL' (zf344LogStep_length hlen hs) hm
    obtain ⟨hlenL, hn⟩ := aux n zf344LogInit rfl hnL
    refine ⟨n, ⟨chL.stack, chL.regs.reverse⟩, by rwa [hinit], ?_⟩
    rw [zf344RegStep_eq_zf344LogStep chL.stack hlenL, hnone]
    rfl

/-! ### 5.1 Call-Tree Walking (`walkReach344`) & `SubEval344` Combinators -/

def walkReach344 (q : Fin 344) : List (Fin 2) → Option (Fin 344)
  | [] => some q
  | b :: bs =>
    if 63 ≤ q.val then
      match zf344Trans q b with
      | some (w, .right, q') =>
        if w == b then walkReach344 q' bs else none
      | _ => none
    else none

theorem walkReach344_append (q : Fin 344) (P Q : List (Fin 2)) :
    walkReach344 q (P ++ Q) = (walkReach344 q P).bind (fun q' => walkReach344 q' Q) := by
  induction P generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, walkReach344]
    split
    · rcases htr : zf344Trans q b with _ | ⟨w, d, q1⟩
      · rfl
      · cases d with
        | left => rfl
        | right =>
          dsimp only
          split
          · exact ih q1
          · rfl
    · rfl

theorem walkReach344_snoc {q q_mid q_end : Fin 344} {P : List (Fin 2)} {b : Fin 2}
    (hP : walkReach344 q P = some q_mid) (hmid : 63 ≤ q_mid.val)
    (htr : zf344Trans q_mid b = some (b, .right, q_end)) :
    walkReach344 q (P ++ [b]) = some q_end := by
  rw [walkReach344_append, hP, Option.bind_some]
  simp [walkReach344, hmid, htr]

theorem walkTape344_of_walkReach344 {q q' : Fin 344} {P : List (Fin 2)}
    (h : walkReach344 q P = some q') (hq : 63 ≤ q.val) (walked rest : List (Fin 2)) :
    if isLeafState344 q' then
      walkTape344 q walked (P ++ rest) = .regLeaf q' (walked ++ P) rest
    else
      walkTape344 q walked (P ++ rest) = walkTape344 q' (walked ++ P) rest := by
  induction P generalizing q walked with
  | nil =>
    simp only [walkReach344, Option.some.injEq] at h; subst h
    have hnot : isLeafState344 q = false := by
      unfold isLeafState344; simp; omega
    simp [hnot]
  | cons b bs ih =>
    simp only [walkReach344, hq, ↓reduceIte] at h
    rcases htr : zf344Trans q b with _ | ⟨w, d, q1⟩
    · rw [htr] at h; cases h
    · rw [htr] at h
      cases d with
      | left => cases h
      | right =>
        dsimp only at h
        split at h
        · rename_i hwb
          have hwb' : w = b := beq_iff_eq.mp hwb; subst hwb'
          by_cases hleaf1 : isLeafState344 q1 = true
          · have hlt63 : ¬ (63 ≤ q1.val) := by
              unfold isLeafState344 at hleaf1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf1; omega
            cases bs with
            | nil =>
              simp only [walkReach344, Option.some.injEq] at h; subst h
              simp [walkTape344, htr, hleaf1]
            | cons _ _ => simp [walkReach344, hlt63] at h
          · simp only [Bool.not_eq_true] at hleaf1
            by_cases h63_1 : 63 ≤ q1.val
            · have hih := ih h h63_1 (walked ++ [w])
              have hstep : walkTape344 q walked (w :: bs ++ rest) =
                  walkTape344 q1 (walked ++ [w]) (bs ++ rest) := by
                simp [walkTape344, htr, hleaf1]
              rw [hstep]
              simpa [List.append_assoc] using hih
            · cases bs with
              | nil =>
                simp only [walkReach344, Option.some.injEq] at h; subst h
                simp [walkTape344, htr, hleaf1]
              | cons _ _ => simp [walkReach344, h63_1] at h
        · cases h

theorem evalStack344_trimZeros (P : List (Fin 2)) :
    evalStack344 (trimZeros P) = evalStack344 P := by
  have hk := eq_trimZeros_append_replicate P
  set k := P.length - (trimZeros P).length
  have hs := dagSafe344_sound 66 343 [] (trimZeros P ++ List.replicate 66 0)
    dagSafe344_root rfl (by simp)
  have hcat : P ++ List.replicate 66 0 =
      (trimZeros P ++ List.replicate 66 0) ++ List.replicate k 0 := by
    conv_lhs => rw [hk]
    rw [List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.replicate_add,
      Nat.add_comm]
  unfold evalStack344
  rw [hcat]
  rcases hout : walkTape344 343 [] (trimZeros P ++ List.replicate 66 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hout] at hs; rw [hs.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; exact False.elim hs

theorem evalStack344_leaf_inc {P : List (Fin 2)} {q : Fin 344}
    (hP : walkReach344 343 P = some q)
    (hleaf : isLeafState344 q = true) (hinc : isLeafInc344 q = true) :
    evalStack344 P = .inc (logLeafReg344 q) (retStack P) := by
  have hw := walkTape344_of_walkReach344 hP (by decide) [] (List.replicate 66 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  unfold evalStack344
  rw [hw]
  simp [hinc]

theorem evalStack344_leaf0 {P : List (Fin 2)} {q q' : Fin 344}
    (hP : walkReach344 343 P = some q) (hq : 63 ≤ q.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q'))
    (hleaf : isLeafState344 q' = true) :
    evalStack344 P =
      if isLeafInc344 q' then .inc (logLeafReg344 q') (P ++ [1])
      else .decnz (logLeafReg344 q') (P ++ [1]) (retStack P) := by
  have hP0 : walkReach344 343 (P ++ [0]) = some q' := walkReach344_snoc hP hq htr0
  have hw := walkTape344_of_walkReach344 hP0 (by decide) [] (List.replicate (66 - 1) 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  have hcat : P ++ List.replicate 66 0 = (P ++ [0]) ++ List.replicate (66 - 1) 0 := by
    rw [List.append_assoc]; rfl
  unfold evalStack344
  rw [hcat, hw]
  dsimp only
  rw [retStack_append_zero]
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [hbrk]

theorem evalStack344_leaf1_inc {P : List (Fin 2)} {q q' : Fin 344}
    (hP : walkReach344 343 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf344Trans q 1 = some (1, .right, q'))
    (hleaf : isLeafState344 q' = true) (hinc : isLeafInc344 q' = true) :
    evalStack344 (P ++ [1]) = .inc (logLeafReg344 q') (retStack P) := by
  have hP1 : walkReach344 343 (P ++ [1]) = some q' := walkReach344_snoc hP hq htr1
  rw [evalStack344_leaf_inc hP1 hleaf hinc, retStack_append_one]

theorem evalStack344_break1 {P : List (Fin 2)} {q : Fin 344} {k : ℕ} (hk : k ≤ 1)
    (hP : walkReach344 343 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf344Trans q 1 = some (0, .left, breakState344 k)) :
    evalStack344 (P ++ [1]) = .jump (popBreakRev k P.reverse).reverse := by
  have hnot : isLeafState344 q = false := by unfold isLeafState344; simp; omega
  have hw := walkTape344_of_walkReach344 hP (by decide) [] (1 :: List.replicate 66 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack344
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape344, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem evalStack344_continue1 {P : List (Fin 2)} {q : Fin 344} {k : ℕ} (hk : k ≤ 2)
    (hP : walkReach344 343 P = some q) (hq : 63 ≤ q.val)
    (htr1 : zf344Trans q 1 = some (0, .left, continueState344 k)) :
    evalStack344 (P ++ [1]) = .jump (popContinueRev k P.reverse).reverse := by
  have hnot : isLeafState344 q = false := by unfold isLeafState344; simp; omega
  have hw := walkTape344_of_walkReach344 hP (by decide) [] (1 :: List.replicate 66 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack344
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape344, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem zf344LogStep_of_jump {s s' : List (Fin 2)} {regs : List ℕ}
    (h : evalStack344 s = .jump s') : zf344LogStep ⟨s, regs⟩ = some ⟨s', regs⟩ := by
  unfold zf344LogStep; dsimp only; rw [h]

theorem zf344LogStep_of_inc {s s' : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack344 s = .inc r s') :
    zf344LogStep ⟨s, regs⟩ = some ⟨s', regs.set r (regs.getD r 0 + 1)⟩ := by
  unfold zf344LogStep; dsimp only; rw [h]

theorem zf344LogStep_of_decnz_zero {s s_succ s_fail : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack344 s = .decnz r s_succ s_fail) (hz : regs.getD r 0 = 0) :
    zf344LogStep ⟨s, regs⟩ = some ⟨s_fail, regs⟩ := by
  unfold zf344LogStep; dsimp only; rw [h]; dsimp only; rw [hz]; rfl

theorem zf344LogStep_of_decnz_succ {s s_succ s_fail : List (Fin 2)} {r v : ℕ} {regs : List ℕ}
    (h : evalStack344 s = .decnz r s_succ s_fail) (hv : regs.getD r 0 = v + 1) :
    zf344LogStep ⟨s, regs⟩ = some ⟨s_succ, regs.set r v⟩ := by
  unfold zf344LogStep; dsimp only; rw [h]; dsimp only; rw [hv]; rfl

def SubEval344 (q : Fin 344) (f : List ℕ → List ℕ) : Prop :=
  ∀ (P : List (Fin 2)),
    walkReach344 343 P = some q →
    ∀ (regs : List ℕ), regs.length = 10 →
      ∃ steps ≥ 1, zf344LogNSteps steps ⟨trimZeros P, regs⟩ = some ⟨retStack P, f regs⟩ ∧
        (f regs).length = 10

theorem SubEval344.congr {q : Fin 344} {f g : List ℕ → List ℕ}
    (hf : SubEval344 q f) (heq : ∀ regs, regs.length = 10 → f regs = g regs) :
    SubEval344 q g := by
  intro P hP regs hlen
  obtain ⟨steps, hsteps, heval, hlen'⟩ := hf P hP regs hlen
  rw [heq regs hlen] at heval hlen'
  exact ⟨steps, hsteps, heval, hlen'⟩

theorem subEval344_leaf_inc {q : Fin 344}
    (hleaf : isLeafState344 q = true) (hinc : isLeafInc344 q = true) :
    SubEval344 q (fun regs => regs.set (logLeafReg344 q) (regs.getD (logLeafReg344 q) 0 + 1)) := by
  intro P hP regs hlen
  have hev : evalStack344 (trimZeros P) = .inc (logLeafReg344 q) (retStack P) := by
    rw [evalStack344_trimZeros, evalStack344_leaf_inc hP hleaf hinc]
  exact ⟨1, le_refl 1, zf344LogStep_one (zf344LogStep_of_inc hev), by simp [hlen]⟩

theorem subEval344_seq {q q₀ q₁ : Fin 344} {f₀ f₁ : List ℕ → List ℕ}
    (hq : 63 ≤ q.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q₀))
    (htr1 : zf344Trans q 1 = some (1, .right, q₁))
    (h₀ : SubEval344 q₀ f₀) (h₁ : SubEval344 q₁ f₁) :
    SubEval344 q (fun regs => f₁ (f₀ regs)) := by
  intro P hP regs hlen
  have hP0 := walkReach344_snoc hP hq htr0
  have hP1 := walkReach344_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h₀ (P ++ [0]) hP0 regs hlen
  rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
  obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h₁ (P ++ [1]) hP1 (f₀ regs) hlen₀
  rw [trimZeros_append_one, retStack_append_one] at hsteps₁
  exact ⟨s₀ + s₁, by omega, zf344LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩

theorem subEval344_cond {q q₀ q₁ : Fin 344} {cond : List ℕ → Prop} [DecidablePred cond]
    {f₀ f₁ : List ℕ → List ℕ}
    (hq : 63 ≤ q.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q₀))
    (htr1 : zf344Trans q 1 = some (1, .right, q₁))
    (h0 : ∀ (Q : List (Fin 2)), walkReach344 343 Q = some q₀ →
      ∀ (regs : List ℕ), regs.length = 10 →
        ∃ s ≥ 1,
          zf344LogNSteps s ⟨trimZeros Q, regs⟩ =
            some ⟨if cond regs then retStack Q else (popBreakRev 1 Q.reverse).reverse, f₀ regs⟩ ∧
          (f₀ regs).length = 10)
    (h1 : SubEval344 q₁ f₁) :
    SubEval344 q (fun regs => if cond regs then f₁ (f₀ regs) else f₀ regs) := by
  intro P hP regs hlen
  have hP0 := walkReach344_snoc hP hq htr0
  have hP1 := walkReach344_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h0 (P ++ [0]) hP0 regs hlen
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [trimZeros_append_zero, retStack_append_zero, hbrk] at hsteps₀
  by_cases hc : cond regs
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h1 (P ++ [1]) hP1 (f₀ regs) hlen₀
    rw [trimZeros_append_one, retStack_append_one] at hsteps₁
    exact ⟨s₀ + s₁, by omega, zf344LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    exact ⟨s₀, hs₀, hsteps₀, hlen₀⟩

theorem subEval344_while_clear {q q_dec : Fin 344} (r : ℕ) (hr : r < 10) (hq : 63 ≤ q.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState344 q_dec = true) (hdec : isLeafInc344 q_dec = false)
    (hlr : logLeafReg344 q_dec = r)
    (htr1 : zf344Trans q 1 = some (0, .left, 60)) :
    SubEval344 q (fun regs => regs.set r 0) := by
  intro P hP
  have hev0 : evalStack344 (trimZeros P) = .decnz r (P ++ [1]) (retStack P) := by
    rw [evalStack344_trimZeros, evalStack344_leaf0 hP hq htr0 hleaf]
    simp [hdec, hlr]
  have hev1 : evalStack344 (P ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P) (k := 0) (by decide) hP hq htr1
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r 0 = v →
      ∃ s ≥ 1, zf344LogNSteps s ⟨trimZeros P, regs⟩ = some ⟨retStack P, regs.set r 0⟩ ∧
        (regs.set r 0).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      rw [set_eq_self_of_getD_eq hv]
      exact ⟨1, le_refl 1, zf344LogStep_one (zf344LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf344LogStep_of_decnz_succ hev0 hv
      have h2 := zf344LogStep_of_jump (regs := regs.set r v) hev1
      obtain ⟨s, hs, hrest, _⟩ := ih (regs.set r v) (by simp [hlen]) (getD_set_self regs r v (by omega))
      rw [List.set_set] at hrest
      exact ⟨s + 2, by omega, step_zf344LogNSteps h1 (step_zf344LogNSteps h2 hrest), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r 0) regs hlen rfl

theorem subEval344_while_move1 {q q_dec q₁ q_inc : Fin 344} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 10) (hr₂ : r₂ < 10) (hne : r₁ ≠ r₂)
    (hq : 63 ≤ q.val) (hq₁ : 63 ≤ q₁.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState344 q_dec = true) (hdec : isLeafInc344 q_dec = false)
    (hlr1 : logLeafReg344 q_dec = r₁)
    (htr1 : zf344Trans q 1 = some (1, .right, q₁))
    (htr10 : zf344Trans q₁ 0 = some (0, .right, q_inc))
    (hleaf_i : isLeafState344 q_inc = true) (hinc : isLeafInc344 q_inc = true)
    (hlr2 : logLeafReg344 q_inc = r₂)
    (htr11 : zf344Trans q₁ 1 = some (0, .left, 61)) :
    SubEval344 q (fun regs => (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach344_snoc hP hq htr1
  have hev0 : evalStack344 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack344_trimZeros, evalStack344_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack344 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack344_leaf0 hP1 hq₁ htr10 hleaf_i]; simp [hinc, hlr2]
  have hev11 : evalStack344 (P ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P ++ [1]) (k := 1) (by decide) hP1 hq₁ htr11
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf344LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)⟩ ∧
        ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0) = regs := by
        rw [Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf344LogStep_one (zf344LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf344LogStep_of_decnz_succ hev0 hv
      have h2 := zf344LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne] at h2
      let regs₁ := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)
      have h3 := zf344LogStep_of_jump (regs := regs₁) hev11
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
        step_zf344LogNSteps h1 (step_zf344LogNSteps h2 (step_zf344LogNSteps h3 hrest)),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

theorem subEval344_while_move2_right {q q_dec q₁ q_inc1 : Fin 344} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 10) (hr₂ : r₂ < 10)
    (hne12 : r₁ ≠ r₂) (hne18 : r₁ ≠ 8) (hne28 : r₂ ≠ 8)
    (hq : 63 ≤ q.val) (hq₁ : 63 ≤ q₁.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState344 q_dec = true) (hdec : isLeafInc344 q_dec = false)
    (hlr1 : logLeafReg344 q_dec = r₁)
    (htr1 : zf344Trans q 1 = some (1, .right, q₁))
    (htr10 : zf344Trans q₁ 0 = some (0, .right, q_inc1))
    (hleaf_i1 : isLeafState344 q_inc1 = true) (hinc1 : isLeafInc344 q_inc1 = true)
    (hlr2 : logLeafReg344 q_inc1 = r₂)
    (htr11 : zf344Trans q₁ 1 = some (1, .right, 63)) :
    SubEval344 q (fun regs =>
      ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)).set
        8 (regs.getD 8 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach344_snoc hP hq htr1
  have hP11 := walkReach344_snoc hP1 hq₁ htr11
  have hev0 : evalStack344 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack344_trimZeros, evalStack344_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack344 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack344_leaf0 hP1 hq₁ htr10 hleaf_i1]; simp [hinc1, hlr2]
  have hev65_0 : evalStack344 (P ++ [1] ++ [1]) = .inc 8 (P ++ [1] ++ [1] ++ [1]) := by
    rw [evalStack344_leaf0 hP11 (by decide) rfl (by decide)]; rfl
  have hev65_1 : evalStack344 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf344LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)⟩ ∧
        (((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0)).set 8 (regs.getD 8 0 + 0) = regs := by
        rw [Nat.add_zero, Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf344LogStep_one (zf344LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf344LogStep_of_decnz_succ hev0 hv
      have h2 := zf344LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne12] at h2
      have h3 := zf344LogStep_of_inc (regs := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)) hev65_0
      rw [getD_set_ne _ _ hne28, getD_set_ne _ _ hne18] at h3
      let regs₁ := ((regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)).set 8 (regs.getD 8 0 + 1)
      have h4 := zf344LogStep_of_jump (regs := regs₁) hev65_1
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
        step_zf344LogNSteps h1 (step_zf344LogNSteps h2 (step_zf344LogNSteps h3 (step_zf344LogNSteps h4 hrest))),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

/-! ### 5.2 Concrete `SubEval344` Instantiations for All Non-Halt Leaves -/

theorem subEval344_46 : SubEval344 46 (fun regs => regs.set 2 (regs.getD 2 0 + 1)) :=
  subEval344_leaf_inc (q := 46) (by decide) (by decide)

theorem subEval344_84 : SubEval344 84 (fun regs => regs.set 2 (regs.getD 2 0 + 2)) := by
  have h := subEval344_seq (q := 84) (by decide) rfl rfl subEval344_46 subEval344_46
  exact h.congr (fun regs hlen => by
    rw [getD_set_self regs 2 _ (by omega), List.set_set, Nat.add_assoc])

theorem subEval344_105 : SubEval344 105 (fun regs => regs.set 4 0) :=
  subEval344_while_clear 4 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval344_108 : SubEval344 108 (fun regs => regs.set 5 0) :=
  subEval344_while_clear 5 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval344_111 : SubEval344 111 (fun regs => regs.set 6 0) :=
  subEval344_while_clear 6 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval344_115 : SubEval344 115 (fun regs => regs.set 8 0) :=
  subEval344_while_clear 8 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval344_129 : SubEval344 129 (fun regs => regs.set 9 0) :=
  subEval344_while_clear 9 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval344_133 : SubEval344 133 (fun regs => regs.set 2 0) :=
  subEval344_while_clear 2 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval344_116 : SubEval344 116 (fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 4 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_118 : SubEval344 118 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 1 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_120 : SubEval344 120 (fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 5 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_122 : SubEval344 122 (fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 6 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_124 : SubEval344 124 (fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 7 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_126 : SubEval344 126 (fun regs => (regs.set 8 0).set 9 (regs.getD 9 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_127 : SubEval344 127 (fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_128 : SubEval344 128 (fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)) :=
  subEval344_while_move1 8 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_130 : SubEval344 130 (fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)) :=
  subEval344_while_move1 9 0 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_132 : SubEval344 132 (fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)) :=
  subEval344_while_move1 9 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_136 : SubEval344 136 (fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)) :=
  subEval344_while_move1 2 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_137 : SubEval344 137 (fun regs => (regs.set 3 0).set 2 (regs.getD 2 0 + regs.getD 3 0)) :=
  subEval344_while_move1 3 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_138 : SubEval344 138 (fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)) :=
  subEval344_while_move1 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval344_106 : SubEval344 106 (fun regs => ((regs.set 1 0).set 0 (regs.getD 0 0 + regs.getD 1 0)).set 8 (regs.getD 8 0 + regs.getD 1 0)) :=
  subEval344_while_move2_right 1 0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_109 : SubEval344 109 (fun regs => ((regs.set 5 0).set 2 (regs.getD 2 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval344_while_move2_right 5 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_110 : SubEval344 110 (fun regs => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval344_while_move2_right 5 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_112 : SubEval344 112 (fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval344_while_move2_right 6 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_113 : SubEval344 113 (fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval344_while_move2_right 7 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_114 : SubEval344 114 (fun regs => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval344_while_move2_right 7 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval344_134 : SubEval344 134 (fun regs => ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)) :=
  subEval344_while_move2_right 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval344_90 : SubEval344 90 reg299Op := by
  unfold reg299Op
  exact subEval344_seq (by decide) rfl rfl subEval344_109 subEval344_120

theorem subEval344_66 : SubEval344 66 (fun regs => (regs.set 8 0).set 2 (regs.getD 8 0)) := by
  have h := subEval344_seq (q := 66) (by decide) rfl rfl subEval344_133 subEval344_127
  exact h.congr (fun regs hlen => by
    rw [getD_set_self regs 2 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
      set_comm_of_ne regs 0 0 (by decide), List.set_set])

theorem subEval344_89 :
    SubEval344 89 (fun regs =>
      let r₀ := regs.set 8 (regs.getD 8 0 + 1)
      (r₀.set 3 0).set 2 (r₀.getD 2 0 + r₀.getD 3 0)) :=
  subEval344_seq (by decide) rfl rfl (subEval344_leaf_inc (q := 42) (by decide) (by decide)) subEval344_137

theorem subEval344_86 : SubEval344 86 (regPairOp 8 2 3) := by
  intro P hP
  have hP0 := walkReach344_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach344_snoc hP (by decide) (b := 1) rfl
  have hP11 := walkReach344_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach344_snoc hP11 (by decide) (b := 0) rfl
  have hev10 : evalStack344 (P ++ [1]) = .decnz 3 (P ++ [1] ++ [1]) (retStack P) := by
    rw [evalStack344_leaf0 hP1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev21 : evalStack344 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (n : ℕ) (regs : List ℕ), regs.length = 10 →
      regs.getD 2 0 + regs.getD 3 0 = n →
      ∃ s ≥ 1, zf344LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))⟩ ∧
        (((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))).length = 10 := by
    intro n; induction n with
    | zero =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval344_134 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf344LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_zero : regs₁.getD 3 0 = 0 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf344LogStep_of_decnz_zero (regs := regs₁) hev10 hr3_zero
      have hregs_eq : regs₁ = ((regs.set 2 0).set 3 0).set 8 (triLoop 0 (regs.getD 8 0 + regs.getD 2 0)) := by
        dsimp [regs₁, triLoop]
        have hsum : regs.getD 3 0 + regs.getD 2 0 = 0 := by omega
        rw [hsum]
      rw [hregs_eq] at hsteps₀ hstep1
      exact ⟨s₀ + 1, by omega, zf344LogNSteps_bind_eq hsteps₀ (zf344LogStep_one hstep1), by simp [hlen]⟩
    | succ m ih =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval344_134 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf344LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_succ : regs₁.getD 3 0 = m + 1 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf344LogStep_of_decnz_succ (regs := regs₁) hev10 hr3_succ
      obtain ⟨s₃, hs₃, hsteps₃, _⟩ := subEval344_89 (P ++ [1] ++ [1] ++ [0]) hP110 (regs₁.set 3 m) (by simp [regs₁, hlen])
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
      have hstep_jmp := zf344LogStep_of_jump (regs := regs₂) hev21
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
      have hc1 := zf344LogNSteps_bind_eq hsteps₀ (step_zf344LogNSteps hstep1 hsteps₃)
      exact ⟨(s₀ + (s₃ + 1)) + (s_ih + 1), by omega,
        zf344LogNSteps_bind_eq hc1 (step_zf344LogNSteps hstep_jmp hsteps_ih), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 2 0 + regs.getD 3 0) regs hlen rfl

/-- Left-associated `unpair(scratch1, scratch2, rin)` (`105` for `rin = 0`, `106` for `rin = 3`),
eliminating `6.continue.3`. -/
theorem subEval344_unpair_left {q q_dec : Fin 344} (rin : ℕ)
    (hrin : rin < 10) (hne8 : rin ≠ 8) (hne9 : rin ≠ 9) (hq : 63 ≤ q.val)
    (htr0 : zf344Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState344 q_dec = true) (hdec : isLeafInc344 q_dec = false)
    (hlr : logLeafReg344 q_dec = rin)
    (htr1 : zf344Trans q 1 = some (1, .right, 95)) :
    SubEval344 q (regUnpairGen 8 9 rin) := by
  intro P hP
  have hP1 := walkReach344_snoc hP hq htr1
  have hP10 := walkReach344_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach344_snoc hP10 (by decide) (b := 1) rfl
  have hP11 := walkReach344_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach344_snoc hP11 (by decide) (b := 0) rfl
  have hev0 : evalStack344 (trimZeros P) = .decnz rin (P ++ [1]) (retStack P) := by
    rw [evalStack344_trimZeros, evalStack344_leaf0 hP hq htr0 hleaf]; simp [hdec, hlr]
  have hev100 : evalStack344 (P ++ [1]) = .inc 8 (P ++ [1] ++ [0] ++ [1]) := by
    have h1 := evalStack344_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack344_trimZeros (P ++ [1] ++ [0]), trimZeros_append_zero, trimZeros_append_one] at h1
    exact h1
  have hev101 : evalStack344 (P ++ [1] ++ [0] ++ [1]) =
      .decnz 9 (P ++ [1] ++ [0] ++ [1] ++ [1]) (P ++ [1] ++ [1]) := by
    have h1 := evalStack344_leaf0 hP101 (by decide) rfl (by decide)
    rw [retStack_append_one, retStack_append_zero] at h1
    exact h1
  have hev1011 : evalStack344 (P ++ [1] ++ [0] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P ++ [1] ++ [0] ++ [1]) (k := 2) (by decide) hP101 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev111 : evalStack344 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack344_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (z : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD rin 0 = z →
      ∃ s ≥ 1, zf344LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, regUnpairGen 8 9 rin regs⟩ ∧
        (regUnpairGen 8 9 rin regs).length = 10 := by
    intro z; induction z with
    | zero =>
      intro regs hlen hz
      have hstep := zf344LogStep_of_decnz_zero hev0 hz
      have hset : regUnpairGen 8 9 rin regs = regs := by
        unfold regUnpairGen; rw [hz]; dsimp [unpairLoop]
        rw [set_eq_self_of_getD_eq hz, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf344LogStep_one hstep, hlen⟩
    | succ z ih =>
      intro regs hlen hz
      have hstep1 := zf344LogStep_of_decnz_succ hev0 hz
      let regs₁ := (regs.set rin z).set 8 (regs.getD 8 0 + 1)
      have hstep2 : zf344LogStep ⟨P ++ [1], regs.set rin z⟩ =
          some ⟨P ++ [1] ++ [0] ++ [1], regs₁⟩ := by
        rw [zf344LogStep_of_inc hev100, getD_set_ne _ _ hne8]
      have hr9_1 : regs₁.getD 9 0 = regs.getD 9 0 := by
        dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ hne9]
      rcases hy : regs.getD 9 0 with _ | y
      · have hstep3 := zf344LogStep_of_decnz_zero (regs := regs₁) hev101 (by rw [hr9_1, hy])
        obtain ⟨sm, hsm, hsteps_m, _⟩ := subEval344_126 (P ++ [1] ++ [1] ++ [0]) hP110 regs₁ (by simp [regs₁, hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_m
        dsimp only at hsteps_m
        let regs₂ := ((regs.set rin z).set 8 0).set 9 (regs.getD 8 0 + 1)
        have hm_eq : (regs₁.set 8 0).set 9 (regs₁.getD 9 0 + regs₁.getD 8 0) = regs₂ := by
          rw [hr9_1, hy, Nat.zero_add]; dsimp [regs₁, regs₂]
          rw [getD_set_self _ 8 _ (by simp; omega), List.set_set]
        rw [hm_eq] at hsteps_m
        have hstep_jmp := zf344LogStep_of_jump (regs := regs₂) hev111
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
        have hc1 := step_zf344LogNSteps hstep1 (step_zf344LogNSteps hstep2 (step_zf344LogNSteps hstep3 hsteps_m))
        exact ⟨(sm + 3) + (s_ih + 1), by omega,
          zf344LogNSteps_bind_eq hc1 (step_zf344LogNSteps hstep_jmp hsteps_ih), by simp [regUnpairGen, hlen]⟩
      · have hstep3 := zf344LogStep_of_decnz_succ (regs := regs₁) hev101 (by rw [hr9_1, hy])
        let regs₂ := regs₁.set 9 y
        have hstep_jmp := zf344LogStep_of_jump (regs := regs₂) hev1011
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
          step_zf344LogNSteps hstep1 (step_zf344LogNSteps hstep2
            (step_zf344LogNSteps hstep3 (step_zf344LogNSteps hstep_jmp hsteps_ih))),
          by simp [regUnpairGen, hlen]⟩
  intro regs hlen; exact hloop (regs.getD rin 0) regs hlen rfl

theorem subEval344_98 : SubEval344 98 (regUnpairGen 8 9 0) :=
  subEval344_unpair_left 0 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval344_99 : SubEval344 99 (regUnpairGen 8 9 3) :=
  subEval344_unpair_left 3 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval344_85 : SubEval344 85 reg289Op := by
  unfold reg289Op
  exact subEval344_seq (by decide) rfl rfl subEval344_99 subEval344_132


def regCparamPopOp (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 = 0 then regs else reg289Op regs

theorem subEval344_64 : SubEval344 64 (fun regs => reg289Op (regs.set 4 (regs.getD 4 0 + 1))) :=
  subEval344_seq (q := 64) (by decide) rfl rfl (subEval344_leaf_inc (q := 30) (by decide) (by decide)) subEval344_85

theorem subEval344_65 : SubEval344 65 regCparamPopOp := by
  intro Q hQ regs hlen
  have hQ1 := walkReach344_snoc hQ (by decide) (b := 1) rfl
  have hev0 : evalStack344 (trimZeros Q) = .decnz 4 (Q ++ [1]) (retStack Q) := by
    rw [evalStack344_trimZeros]
    exact evalStack344_leaf0 hQ (by decide) rfl (by decide)
  rcases ha : regs.getD 4 0 with _ | a
  · have h1 := zf344LogStep_of_decnz_zero hev0 ha
    refine ⟨1, le_refl 1, ?_, by simp only [regCparamPopOp, ha, ↓reduceIte]; exact hlen⟩
    simp only [regCparamPopOp, ha, ↓reduceIte]
    exact zf344LogStep_one h1
  · have h1 := zf344LogStep_of_decnz_succ hev0 ha
    obtain ⟨s2, hs2, hsteps2, hlen2⟩ := subEval344_64 (Q ++ [1]) hQ1 (regs.set 4 a) (by simp [hlen])
    dsimp only at hsteps2 hlen2
    rw [trimZeros_append_one, retStack_append_one] at hsteps2
    have hrest : (regs.set 4 a).set 4 ((regs.set 4 a).getD 4 0 + 1) = regs := by
      rw [getD_set_self regs 4 a (by omega), List.set_set]
      exact set_eq_self_of_getD_eq ha
    rw [hrest] at hsteps2 hlen2
    refine ⟨s2 + 1, by omega, ?_, ?_⟩
    · simp only [regCparamPopOp, ha, Nat.succ_ne_zero, ↓reduceIte]
      exact step_zf344LogNSteps h1 hsteps2
    · simp only [regCparamPopOp, ha, Nat.succ_ne_zero, ↓reduceIte]
      exact hlen2

def regSelect1Op344 (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 = 0 then
    (regs.set 8 0).set 2 (regs.getD 8 0)
  else
    (regs.set 4 (regs.getD 4 0 - 1)).set 8 0

theorem subEval344_91 : SubEval344 91 regSelect1Op344 := by
  intro P hP regs hlen
  unfold regSelect1Op344
  have hP0 := walkReach344_snoc hP (by decide) (b := 0) rfl
  have hP01 := walkReach344_snoc hP0 (by decide) (b := 1) rfl
  have hP010 := walkReach344_snoc hP01 (by decide) (b := 0) rfl
  have hP1 := walkReach344_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack344 (trimZeros P) = .decnz 4 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack344_trimZeros, evalStack344_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf344LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps_78, hlen_78⟩ := subEval344_66 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps_78
    exact ⟨s + 1, by omega, step_zf344LogNSteps h1 hsteps_78, hlen_78⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf344LogStep_of_decnz_succ hev0 hv
    obtain ⟨s, hs, hsteps_131, _⟩ := subEval344_115 (P ++ [0] ++ [1] ++ [0]) hP010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_131
    have hev_brk : evalStack344 (P ++ [0] ++ [1] ++ [1]) = .jump (retStack P) := by
      have h := evalStack344_break1 (P := P ++ [0] ++ [1]) (k := 1) (by decide) hP01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf344LogStep_of_jump (regs := (regs.set 4 v).set 8 0) hev_brk
    exact ⟨s + 2, by omega, step_zf344LogNSteps h1 (zf344LogNSteps_bind_eq hsteps_131 (zf344LogStep_one h3)), by simp [hlen]⟩

/-- `if_eq().n_097.0` (State `67`) without `6.break.2`: zeroes `scratch2` (`9`) and `scratch3` (`10`),
returning normally to `retStack Q` iff equal, else breaking 1 level via `78 -> 79 -> 80 -> 61`. -/

def regIfEq62Op (regs : List ℕ) : List ℕ :=
  let regs₁ := (regs.set 9 0).set 6 0
  if regs.getD 9 0 = regs.getD 6 0 then regs₁.set 2 0 else regs₁

def regIfEq88Op (regs : List ℕ) : List ℕ :=
  let regs₁ := (regs.set 9 0).set 6 0
  if regs.getD 9 0 = regs.getD 6 0 then reg299Op regs₁ else regs₁

theorem subEval344_67 (Q : List (Fin 2)) (hQ : walkReach344 343 Q = some 67)
    (regs : List ℕ) (hlen : regs.length = 10) :
    ∃ s ≥ 1,
      zf344LogNSteps s ⟨trimZeros Q, regs⟩ =
        some ⟨if regs.getD 9 0 = regs.getD 6 0 then retStack Q
              else (popBreakRev 1 Q.reverse).reverse,
              (regs.set 9 0).set 6 0⟩ ∧
      ((regs.set 9 0).set 6 0).length = 10 := by
  have hQ0 := walkReach344_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach344_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach344_snoc hQ01 (by decide) (b := 0) rfl
  have hQ011 := walkReach344_snoc hQ01 (by decide) (b := 1) rfl
  have hQ0110 := walkReach344_snoc hQ011 (by decide) (b := 0) rfl
  have hQ1 := walkReach344_snoc hQ (by decide) (b := 1) rfl
  have hQ11 := walkReach344_snoc hQ1 (by decide) (b := 1) rfl
  have hQ110 := walkReach344_snoc hQ11 (by decide) (b := 0) rfl
  have hev74 : evalStack344 (trimZeros Q) = .decnz 9 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack344_trimZeros, evalStack344_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev76 : evalStack344 (Q ++ [0] ++ [1]) = .decnz 6 (Q ++ [0] ++ [1] ++ [0] ++ [1]) (Q ++ [0] ++ [1] ++ [1]) := by
    have h := evalStack344_leaf0 hQ010 (by decide) rfl (by decide)
    rw [← evalStack344_trimZeros (Q ++ [0] ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev76_cont : evalStack344 (Q ++ [0] ++ [1] ++ [0] ++ [1]) = .jump (trimZeros Q) := by
    have h := evalStack344_continue1 (P := Q ++ [0] ++ [1] ++ [0]) (k := 1) (by decide) hQ010 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev77_inc : evalStack344 (Q ++ [0] ++ [1] ++ [1] ++ [1]) = .inc 6 (Q ++ [1]) := by
    have h := evalStack344_leaf1_inc hQ011 (by decide) rfl (by decide) (by decide)
    rw [retStack_append_one, retStack_append_one, retStack_append_zero] at h
    exact h
  have hev78 : evalStack344 (Q ++ [1]) = .decnz 6 (Q ++ [1] ++ [1]) (retStack Q) := by
    rw [evalStack344_leaf0 hQ1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev78b_brk : evalStack344 (Q ++ [1] ++ [1] ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse := by
    have h := evalStack344_break1 (P := Q ++ [1] ++ [1]) (k := 1) (by decide) hQ11 (by decide) rfl
    simpa using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 10 → regs.getD 9 0 = v →
      ∃ s ≥ 1,
        zf344LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if v = regs.getD 6 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 6 0⟩ ∧
        ((regs.set 9 0).set 6 0).length = 10 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have h1 := zf344LogStep_of_decnz_zero hev74 hv
      rcases hw : regs.getD 6 0 with _ | w
      · simp only [↓reduceIte]
        have h2 := zf344LogStep_of_decnz_zero hev78 hw
        rw [set_eq_self_of_getD_eq hv, set_eq_self_of_getD_eq hw]
        exact ⟨2, by omega, step_zf344LogNSteps h1 (zf344LogStep_one h2), hlen⟩
      · have hne : 0 ≠ w + 1 := by omega
        simp only [hne, ↓reduceIte]
        have h2 := zf344LogStep_of_decnz_succ hev78 hw
        obtain ⟨sc, hsc, hsteps_clr, _⟩ := subEval344_111 (Q ++ [1] ++ [1] ++ [0]) hQ110 (regs.set 6 w) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_clr
        dsimp only at hsteps_clr; rw [List.set_set] at hsteps_clr
        have h3 := zf344LogStep_of_jump (regs := regs.set 6 0) hev78b_brk
        rw [set_eq_self_of_getD_eq hv]
        exact ⟨sc + 3, by omega,
          step_zf344LogNSteps h1 (step_zf344LogNSteps h2 (zf344LogNSteps_bind_eq hsteps_clr (zf344LogStep_one h3))),
          by simp [hlen]⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf344LogStep_of_decnz_succ hev74 hv
      rcases hw : regs.getD 6 0 with _ | w
      · have hne : v + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hw' : (regs.set 9 v).getD 6 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf344LogStep_of_decnz_zero hev76 hw'
        obtain ⟨s1, hs1, hsteps_s2, _⟩ := subEval344_129 (Q ++ [0] ++ [1] ++ [1] ++ [0]) hQ0110 (regs.set 9 v) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_s2
        dsimp only at hsteps_s2; rw [List.set_set] at hsteps_s2
        have h3 := zf344LogStep_of_inc (regs := regs.set 9 0) hev77_inc
        have hw0 : (regs.set 9 0).getD 6 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        rw [hw0, Nat.zero_add] at h3
        have hw1 : ((regs.set 9 0).set 6 1).getD 6 0 = 1 := getD_set_self _ 6 1 (by simp [hlen])
        have h4 := zf344LogStep_of_decnz_succ (regs := (regs.set 9 0).set 6 1) hev78 hw1
        rw [List.set_set] at h4
        obtain ⟨sc, hsc, hsteps_clr, _⟩ := subEval344_111 (Q ++ [1] ++ [1] ++ [0]) hQ110 ((regs.set 9 0).set 6 0) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_clr
        dsimp only at hsteps_clr; rw [List.set_set] at hsteps_clr
        have h5 := zf344LogStep_of_jump (regs := (regs.set 9 0).set 6 0) hev78b_brk
        have hc := step_zf344LogNSteps h1 (step_zf344LogNSteps h2
          (zf344LogNSteps_bind_eq hsteps_s2 (step_zf344LogNSteps h3
            (step_zf344LogNSteps h4 (zf344LogNSteps_bind_eq hsteps_clr (zf344LogStep_one h5))))))
        exact ⟨_, by omega, hc, by simp [hlen]⟩
      · have hw' : (regs.set 9 v).getD 6 0 = w + 1 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf344LogStep_of_decnz_succ hev76 hw'
        let regs₁ := (regs.set 9 v).set 6 w
        have h3 := zf344LogStep_of_jump (regs := regs₁) hev76_cont
        have hv₁ : regs₁.getD 9 0 = v := by
          dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_self regs 9 v (by omega)]
        have hw₁ : regs₁.getD 6 0 = w := getD_set_self (regs.set 9 v) 6 w (by simp [hlen])
        obtain ⟨s, hs, hsteps_ih, _⟩ := ih regs₁ (by simp [regs₁, hlen]) hv₁
        have hset_eq : (regs₁.set 9 0).set 6 0 = (regs.set 9 0).set 6 0 := by
          dsimp only [regs₁]
          rw [set_comm_of_ne (regs.set 9 v) w 0 (by decide), List.set_set, List.set_set]
        have heq_iff : (v = w) ↔ (v + 1 = w + 1) := ⟨congrArg (· + 1), Nat.succ.inj⟩
        rw [hw₁, hset_eq] at hsteps_ih
        have hcond : (if v = w then retStack Q else (popBreakRev 1 Q.reverse).reverse) =
            (if v + 1 = w + 1 then retStack Q else (popBreakRev 1 Q.reverse).reverse) := by simp only [heq_iff]
        rw [hcond] at hsteps_ih
        exact ⟨s + 3, by omega,
          step_zf344LogNSteps h1 (step_zf344LogNSteps h2 (step_zf344LogNSteps h3 hsteps_ih)), by simp [hlen]⟩
  exact hloop (regs.getD 9 0) regs hlen rfl

theorem subEval344_74 : SubEval344 74 regIfEq62Op :=
  subEval344_cond (cond := fun regs => regs.getD 9 0 = regs.getD 6 0) (by decide) rfl rfl subEval344_67 subEval344_133

theorem subEval344_75 : SubEval344 75 regIfEq88Op :=
  subEval344_cond (cond := fun regs => regs.getD 9 0 = regs.getD 6 0) (by decide) rfl rfl subEval344_67 subEval344_90

theorem subEval344_79 : SubEval344 79 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)) := by
  refine (subEval344_seq (by decide) rfl rfl subEval344_118 (subEval344_leaf_inc (q := 32) (by decide) (by decide))).congr ?_
  intro regs hlen
  change ((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).set 1
    (((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).getD 1 0 + 1) =
    (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)
  rw [getD_set_self _ 1 _ (by simp [hlen]), List.set_set]

theorem subEval344_78 : SubEval344 78 reg97Op := by
  refine (subEval344_seq (by decide) rfl rfl subEval344_106 subEval344_79).congr ?_
  intro regs _hlen
  unfold reg97Op
  simp only [set_comm_of_ne _ _ _ (by decide : (0 : ℕ) ≠ 8)]

theorem subEval344_76 : SubEval344 76 reg95Op := by
  intro P hP regs hlen
  unfold reg95Op
  have hP0 := walkReach344_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach344_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack344 (trimZeros P) = .decnz 0 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack344_trimZeros, evalStack344_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 0 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf344LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps, hlen'⟩ := subEval344_78 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps
    exact ⟨s + 1, by omega, step_zf344LogNSteps h1 hsteps, hlen'⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf344LogStep_of_decnz_succ hev0 hv
    have hev_brk : evalStack344 (P ++ [0] ++ [1]) = .jump (retStack P) := by
      have h := evalStack344_break1 (P := P ++ [0]) (k := 1) (by decide) hP0 (by decide) rfl
      simpa [retStack] using h
    exact ⟨2, by omega, step_zf344LogNSteps h1 (zf344LogStep_one (zf344LogStep_of_jump hev_brk)), by simp [hlen]⟩


/-! ### 5.3 Binary Call-Tree Flattening (`BTree344`) & Clause Dispatch (`zf344ClauseDispatch`) -/

def evalOp344 (q : Fin 344) : List ℕ → List ℕ :=
  match q.val with
  | 46 => fun regs => regs.set 2 (regs.getD 2 0 + 1)
  | 65 => regCparamPopOp
  | 74 => regIfEq62Op
  | 75 => regIfEq88Op
  | 76 => reg95Op
  | 84 => fun regs => regs.set 2 (regs.getD 2 0 + 2)
  | 85 => reg289Op
  | 86 => regPairOp 8 2 3
  | 90 => reg299Op
  | 91 => regSelect1Op344
  | 98 => regUnpairGen 8 9 0
  | 99 => regUnpairGen 8 9 3
  | 105 => fun regs => regs.set 4 0
  | 108 => fun regs => regs.set 5 0
  | 110 => fun regs => ((regs.set 5 0).set 9 (regs.getD 9 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)
  | 112 => fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 113 => fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 114 => fun regs => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 115 => fun regs => regs.set 8 0
  | 116 => fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)
  | 120 => fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)
  | 122 => fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)
  | 124 => fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)
  | 127 => fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)
  | 128 => fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)
  | 130 => fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)
  | 132 => fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)
  | 136 => fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)
  | 138 => fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)
  | _ => id

def evalList344 (L : List (Fin 344)) (regs : List ℕ) : List ℕ :=
  L.foldl (fun r q => evalOp344 q r) regs

theorem evalList344_append (L₁ L₂ : List (Fin 344)) (regs : List ℕ) :
    evalList344 (L₁ ++ L₂) regs = evalList344 L₂ (evalList344 L₁ regs) := by
  simp [evalList344, List.foldl_append]

def isEvalLeaf344 (q : Fin 344) : Bool :=
  q.val == 46 || q.val == 65 || q.val == 74 || q.val == 75 || q.val == 76 || q.val == 84 || q.val == 85 || q.val == 86 || q.val == 90 || q.val == 91 || q.val == 98 || q.val == 99 || q.val == 105 || q.val == 108 || q.val == 110 || q.val == 112 || q.val == 113 || q.val == 114 || q.val == 115 || q.val == 116 || q.val == 120 || q.val == 122 || q.val == 124 || q.val == 127 || q.val == 128 || q.val == 130 || q.val == 132 || q.val == 136 || q.val == 138

theorem subEval344_evalOp344 {q : Fin 344} (hok : isEvalLeaf344 q = true) :
    SubEval344 q (evalOp344 q) := by
  have hmem : q.val ∈ ([46, 65, 74, 75, 76, 84, 85, 86, 90, 91, 98, 99, 105, 108, 110, 112, 113, 114, 115, 116, 120, 122, 124, 127, 128, 130, 132, 136, 138] : List ℕ) := by revert hok; revert q; decide
  rcases q with ⟨qv, hqv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact subEval344_46
  · exact subEval344_65
  · exact subEval344_74
  · exact subEval344_75
  · exact subEval344_76
  · exact subEval344_84
  · exact subEval344_85
  · exact subEval344_86
  · exact subEval344_90
  · exact subEval344_91
  · exact subEval344_98
  · exact subEval344_99
  · exact subEval344_105
  · exact subEval344_108
  · exact subEval344_110
  · exact subEval344_112
  · exact subEval344_113
  · exact subEval344_114
  · exact subEval344_115
  · exact subEval344_116
  · exact subEval344_120
  · exact subEval344_122
  · exact subEval344_124
  · exact subEval344_127
  · exact subEval344_128
  · exact subEval344_130
  · exact subEval344_132
  · exact subEval344_136
  · exact subEval344_138

inductive BTree344 where
  | leaf (q : Fin 344) : BTree344
  | node (q : Fin 344) (l r : BTree344) : BTree344

def BTree344.root : BTree344 → Fin 344
  | .leaf q => q
  | .node q _ _ => q

def BTree344.flat : BTree344 → List (Fin 344)
  | .leaf q => [q]
  | .node _ l r => l.flat ++ r.flat

def BTree344.rightDepth : BTree344 → ℕ
  | .leaf _ => 0
  | .node _ _ r => r.rightDepth + 1

def BTree344.fullOk : BTree344 → Bool
  | .leaf q => isEvalLeaf344 q
  | .node q l r =>
    decide (63 ≤ q.val) &&
    (match zf344Trans q 0 with | some (0, .right, q0) => q0 == l.root | _ => false) &&
    (match zf344Trans q 1 with | some (1, .right, q1) => q1 == r.root | _ => false) &&
    l.fullOk && r.fullOk

def BTree344.rightmostOk : BTree344 → Bool
  | .leaf q => q.val == 80
  | .node q l r =>
    decide (63 ≤ q.val) &&
    (match zf344Trans q 0 with | some (0, .right, q0) => q0 == l.root | _ => false) &&
    (match zf344Trans q 1 with | some (1, .right, q1) => q1 == r.root | _ => false) &&
    l.fullOk && r.rightmostOk

theorem BTree344.eval_full (t : BTree344) (hok : t.fullOk = true) :
    SubEval344 t.root (evalList344 t.flat) := by
  induction t with
  | leaf q =>
    exact (subEval344_evalOp344 hok).congr (fun _ _ => rfl)
  | node q l r ihl ihr =>
    simp only [BTree344.fullOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    have ht0 : zf344Trans q 0 = some (0, .right, l.root) := by
      cases ht : zf344Trans q 0 with
      | none => simp [ht] at h0
      | some x =>
        rcases x with ⟨w, d, q0⟩
        rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases w with rfl | rfl
        · cases d with
          | left => simp [ht] at h0
          | right => rw [ht] at h0; simp only [beq_iff_eq] at h0; subst h0; rfl
        · simp [ht] at h0
    have ht1 : zf344Trans q 1 = some (1, .right, r.root) := by
      cases ht : zf344Trans q 1 with
      | none => simp [ht] at h1
      | some x =>
        rcases x with ⟨w, d, q1⟩
        rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases w with rfl | rfl
        · simp [ht] at h1
        · cases d with
          | left => simp [ht] at h1
          | right => rw [ht] at h1; simp only [beq_iff_eq] at h1; subst h1; rfl
    exact (subEval344_seq hq ht0 ht1 (ihl hl) (ihr hr)).congr (fun regs _ => by
      simp [BTree344.flat, evalList344_append])

theorem BTree344.eval_rightmost (t : BTree344) (hok : t.rightmostOk = true) :
    ∀ (Q : List (Fin 2)), walkReach344 343 Q = some t.root →
    ∀ (regs : List ℕ), regs.length = 10 →
      ∃ s, zf344LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨trimZeros (Q ++ List.replicate t.rightDepth 1), evalList344 t.flat.dropLast regs⟩ ∧
        (evalList344 t.flat.dropLast regs).length = 10 := by
  induction t with
  | leaf q =>
    intro Q _ regs hlen
    exact ⟨0, by simp [zf344LogNSteps, BTree344.rightDepth, BTree344.flat, evalList344], hlen⟩
  | node q l r _ ihr =>
    intro Q hQ regs hlen
    simp only [BTree344.rightmostOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    have ht0 : zf344Trans q 0 = some (0, .right, l.root) := by
      cases ht : zf344Trans q 0 with
      | none => simp [ht] at h0
      | some x =>
        rcases x with ⟨w, d, q0⟩
        rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases w with rfl | rfl
        · cases d with
          | left => simp [ht] at h0
          | right => rw [ht] at h0; simp only [beq_iff_eq] at h0; subst h0; rfl
        · simp [ht] at h0
    have ht1 : zf344Trans q 1 = some (1, .right, r.root) := by
      cases ht : zf344Trans q 1 with
      | none => simp [ht] at h1
      | some x =>
        rcases x with ⟨w, d, q1⟩
        rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases w with rfl | rfl
        · simp [ht] at h1
        · cases d with
          | left => simp [ht] at h1
          | right => rw [ht] at h1; simp only [beq_iff_eq] at h1; subst h1; rfl
    have hQ0 := walkReach344_snoc hQ hq (b := 0) ht0
    have hQ1 := walkReach344_snoc hQ hq (b := 1) ht1
    obtain ⟨s₁, _, hsteps₁, hlen₁⟩ := l.eval_full hl (Q ++ [0]) hQ0 regs hlen
    rw [trimZeros_append_zero, retStack_append_zero] at hsteps₁
    obtain ⟨s₂, hsteps₂, hlen₂⟩ := ihr hr (Q ++ [1]) hQ1 (evalList344 l.flat regs) hlen₁
    have hne : r.flat ≠ [] := by
      clear * -; induction r with | leaf _ => simp [BTree344.flat] | node _ _ _ _ ih => simp [BTree344.flat, ih]
    have hdl : (l.flat ++ r.flat).dropLast = l.flat ++ r.flat.dropLast := by
      rw [List.dropLast_append_of_ne_nil hne]
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · rw [BTree344.flat, hdl, evalList344_append, BTree344.rightDepth, List.replicate_succ,
        ← List.singleton_append, ← List.append_assoc]
      rw [trimZeros_append_one] at hsteps₂
      exact zf344LogNSteps_bind_eq hsteps₁ hsteps₂
    · rw [BTree344.flat, hdl, evalList344_append]; exact hlen₂

def buildTree344 : ℕ → Fin 344 → BTree344
  | 0, q => .leaf q
  | fuel + 1, q =>
    if q.val < 139 then .leaf q
    else
      match zf344Trans q 0, zf344Trans q 1 with
      | some (_, _, q0), some (_, _, q1) =>
        .node q (buildTree344 fuel q0) (buildTree344 fuel q1)
      | _, _ => .leaf q

def tree344 : BTree344 := buildTree344 50 343

theorem tree344_root : tree344.root = 343 := by decide
theorem tree344_rightmostOk : tree344.rightmostOk = true := by decide
theorem tree344_rightDepth : tree344.rightDepth = 3 := by decide

/-- 10-register layout (`[pl, np, top, stk, ac, p1, p2, p3, 0, 0]`). -/
def wffStateToRegs10 (pl np : ℕ) (s : WffState) : List ℕ :=
  [pl, np, s.topwff, s.wffstack, s.axiomcode, s.param1, s.param2, s.param3, 0, 0]

def WffList344 (L : List (Fin 344)) (f : WffState → WffState) : Prop :=
  ∀ pl np s, evalList344 L (wffStateToRegs10 pl np s) = wffStateToRegs10 pl np (f s)

theorem wffList344_append {L₁ L₂ : List (Fin 344)} {f₁ f₂ f : WffState → WffState}
    (h₁ : WffList344 L₁ f₁) (h₂ : WffList344 L₂ f₂)
    (heq : (fun s => f₂ (f₁ s)) = f := by rfl) :
    WffList344 (L₁ ++ L₂) f := by
  subst heq; intro pl np s
  rw [evalList344_append, h₁, h₂]

def L344_cons : List (Fin 344) := [99, 138, 127, 86, 127, 132]
theorem wffList344_cons : WffList344 L344_cons rpnCons := by
  intro pl np s
  simp [L344_cons, evalList344, evalOp344, regUnpairGen, regPairOp, wffStateToRegs10, rpnCons,
    unpairLoop_zero_zero, pairLoop_eq_cantorPair]

def L344_v0 : List (Fin 344) := [86, 128]
theorem wffList344_v0 : WffList344 L344_v0 (rpnVk 0) := by
  intro pl np s
  simp [L344_v0, evalList344, evalOp344, regPairOp, wffStateToRegs10, rpnVk, pairLoop_eq_cantorPair]

def L344_v1 : List (Fin 344) := L344_v0 ++ [46]
theorem wffList344_v1 : WffList344 L344_v1 (rpnVk 1) := by
  intro pl np s; rw [L344_v1, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnVk]

def L344_v2 : List (Fin 344) := L344_v0 ++ [84]
theorem wffList344_v2 : WffList344 L344_v2 (rpnVk 2) := by
  intro pl np s; rw [L344_v2, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnVk]

def L344_v3 : List (Fin 344) := L344_v1 ++ [84]
theorem wffList344_v3 : WffList344 L344_v3 (rpnVk 3) := by
  intro pl np s; rw [L344_v3, evalList344_append, wffList344_v1]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnVk]

def L344_v4 : List (Fin 344) := L344_v2 ++ [84]
theorem wffList344_v4 : WffList344 L344_v4 (rpnVk 4) := by
  intro pl np s; rw [L344_v4, evalList344_append, wffList344_v2]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnVk]

def L344_wn : List (Fin 344) := L344_v3 ++ L344_cons
theorem wffList344_wn : WffList344 L344_wn rpnWn :=
  wffList344_append wffList344_v3 wffList344_cons

def L344_weq : List (Fin 344) := L344_cons ++ L344_v0 ++ L344_cons
theorem wffList344_weq : WffList344 L344_weq rpnWeq :=
  wffList344_append (wffList344_append wffList344_cons wffList344_v0) wffList344_cons

def L344_wel : List (Fin 344) := L344_cons ++ L344_v1 ++ L344_cons
theorem wffList344_wel : WffList344 L344_wel rpnWel :=
  wffList344_append (wffList344_append wffList344_cons wffList344_v1) wffList344_cons

def L344_wim : List (Fin 344) := L344_cons ++ L344_v2 ++ L344_cons
theorem wffList344_wim : WffList344 L344_wim rpnWim :=
  wffList344_append (wffList344_append wffList344_cons wffList344_v2) wffList344_cons

def L344_wal : List (Fin 344) := L344_cons ++ L344_v4 ++ L344_cons
theorem wffList344_wal : WffList344 L344_wal rpnWal :=
  wffList344_append (wffList344_append wffList344_cons wffList344_v4) wffList344_cons

def L344_p1 : List (Fin 344) := L344_v0 ++ [90]
theorem wffList344_p1 : WffList344 L344_p1 rpnPar1 := by
  intro pl np s; rw [L344_p1, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, reg299Op, wffStateToRegs10, rpnPar1, rpnVk]

def L344_p2 : List (Fin 344) := L344_v0 ++ [112, 122]
theorem wffList344_p2 : WffList344 L344_p2 rpnPar2 := by
  intro pl np s; rw [L344_p2, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnPar2, rpnVk]

def L344_p3 : List (Fin 344) := L344_v0 ++ [113, 124]
theorem wffList344_p3 : WffList344 L344_p3 rpnPar3 := by
  intro pl np s; rw [L344_p3, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnPar3, rpnVk]

def rpnPar3Clr (s : WffState) : WffState :=
  ⟨s.param3, cantorPair s.topwff s.wffstack, s.axiomcode, s.param1, s.param2, 0⟩

def L344_p3_clr : List (Fin 344) := L344_v0 ++ [113, 115]
theorem wffList344_p3_clr : WffList344 L344_p3_clr rpnPar3Clr := by
  intro pl np s; rw [L344_p3_clr, evalList344_append, wffList344_v0]
  simp [evalList344, evalOp344, wffStateToRegs10, rpnPar3Clr, rpnVk]

def L344_sel : List (Fin 344) := [85, 91]
theorem wffList344_sel : WffList344 L344_sel rpnSelect := by
  intro pl np s
  simp only [L344_sel, evalList344, List.foldl]
  change regSelect1Op344 (reg289Op (wffStateToRegs10 pl np s)) = wffStateToRegs10 pl np (rpnSelect s)
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac <;>
    simp [reg289Op, regSelect1Op344, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnSelect]

def rpnCparam2Add (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    ⟨s.topwff, u.2, s.axiomcode, s.param1, s.param2 + u.1, s.param3⟩
  else s

def rpnCparam3Add (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    ⟨s.topwff, u.2, s.axiomcode, s.param1, s.param2, s.param3 + u.1⟩
  else s

def L344_cp2 : List (Fin 344) := [65, 122]
theorem wffList344_cp2 : WffList344 L344_cp2 rpnCparam2Add := by
  intro pl np s
  simp only [L344_cp2, evalList344, List.foldl]
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac with
  | zero => simp [evalOp344, regCparamPopOp, wffStateToRegs10, rpnCparam2Add]
  | succ ac' =>
    simp [evalOp344, regCparamPopOp, reg289Op, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnCparam2Add]

def L344_cp3 : List (Fin 344) := [65, 124]
theorem wffList344_cp3 : WffList344 L344_cp3 rpnCparam3Add := by
  intro pl np s
  simp only [L344_cp3, evalList344, List.foldl]
  rcases s with ⟨top, stk, ac, p1, p2, p3⟩
  cases ac with
  | zero => simp [evalOp344, regCparamPopOp, wffStateToRegs10, rpnCparam3Add]
  | succ ac' =>
    simp [evalOp344, regCparamPopOp, reg289Op, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10, rpnCparam3Add]

def rpnB6aChk12 (s : WffState) : WffState :=
  let top1 := if s.param3 = s.param2 then 0 else s.topwff
  let top2 := if s.param1 = s.param3 then 0 else top1
  ⟨top2, s.wffstack, s.axiomcode, s.param1, 0, 0⟩

def L344_b6a_chk : List (Fin 344) := [114, 74, 122, 110, 120, 74]
theorem wffList344_b6a_chk : WffList344 L344_b6a_chk rpnB6aChk12 := by
  intro pl np s
  simp only [L344_b6a_chk, evalList344, List.foldl]
  change regIfEq62Op (evalOp344 120 (evalOp344 110 (evalOp344 122
    (regIfEq62Op (evalOp344 114 (wffStateToRegs10 pl np s)))))) =
    wffStateToRegs10 pl np (rpnB6aChk12 s)
  by_cases h1 : s.param3 = s.param2 <;> by_cases h2 : s.param1 = s.param3
  · simp [evalOp344, regIfEq62Op, wffStateToRegs10, rpnB6aChk12, h1, h2]
  · simp [evalOp344, regIfEq62Op, wffStateToRegs10, rpnB6aChk12, h1]
  · simp [evalOp344, regIfEq62Op, wffStateToRegs10, rpnB6aChk12, h1, h2]
  · simp [evalOp344, regIfEq62Op, wffStateToRegs10, rpnB6aChk12, h1, h2]

def rpnDetChk12 (s : WffState) : WffState :=
  ⟨if s.topwff = s.param2 then s.param1 else 0, s.wffstack, s.axiomcode, s.param1, 0, s.param3⟩

def L344_det_chk : List (Fin 344) := [136, 75]
theorem wffList344_det_chk : WffList344 L344_det_chk rpnDetChk12 := by
  intro pl np s
  simp only [L344_det_chk, evalList344, List.foldl]
  change regIfEq88Op (evalOp344 136 (wffStateToRegs10 pl np s)) =
    wffStateToRegs10 pl np (rpnDetChk12 s)
  by_cases h : s.topwff = s.param2
  · simp [evalOp344, regIfEq88Op, reg299Op, wffStateToRegs10, rpnDetChk12, h]
  · simp [evalOp344, regIfEq88Op, wffStateToRegs10, rpnDetChk12, h]

/-! #### 18 Exact `ZFProvable` Clauses & Algebraic Dispatch (`ac = 0..18`) -/

def L344_cl_EXT : List (Fin 344) := L344_v2 ++ L344_v2 ++ L344_v0 ++ L344_wel ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_wim ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_v2 ++ L344_v0 ++ L344_wel ++ L344_wim ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wal ++ L344_v0 ++ L344_v1 ++ L344_weq ++ L344_wim ++ L344_sel
abbrev rpnClause_EXT_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWeq ((rpnVk 1) ((rpnVk 0) (rpnWal (rpnWn (rpnWim (rpnWn (rpnWim (rpnWel ((rpnVk 0) ((rpnVk 2) (rpnWel ((rpnVk 1) ((rpnVk 2) (rpnWim (rpnWel ((rpnVk 1) ((rpnVk 2) (rpnWel ((rpnVk 0) ((rpnVk 2) ((rpnVk 2) (s))))))))))))))))))))))))
theorem wffList344_cl_EXT : WffList344 L344_cl_EXT rpnClause_EXT_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v2) wffList344_v2) wffList344_v0) wffList344_wel) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_wim) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_v2) wffList344_v0) wffList344_wel) wffList344_wim) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wal) wffList344_v0) wffList344_v1) wffList344_weq) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_EXT_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_EXT_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then axExt else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_EXT_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axExt, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B6b : List (Fin 344) := L344_p1 ++ L344_p2 ++ L344_p3 ++ L344_wal ++ L344_wal ++ L344_p2 ++ L344_p1 ++ L344_p3 ++ L344_wal ++ L344_wal ++ L344_wim ++ L344_sel
abbrev rpnClause_B6b_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWal (rpnWal (rpnPar3 (rpnPar1 (rpnPar2 (rpnWal (rpnWal (rpnPar3 (rpnPar2 (rpnPar1 (s))))))))))))
theorem wffList344_cl_B6b : WffList344 L344_cl_B6b rpnClause_B6b_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p2) wffList344_p3) wffList344_wal) wffList344_wal) wffList344_p2) wffList344_p1) wffList344_p3) wffList344_wal) wffList344_wal) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B6b_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B6b_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB6b p1 p2 p3) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B6b_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB6b, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B4 : List (Fin 344) := L344_p1 ++ L344_p2 ++ L344_p3 ++ L344_wim ++ L344_wal ++ L344_p1 ++ L344_p2 ++ L344_wal ++ L344_p1 ++ L344_p3 ++ L344_wal ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B4_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnWal (rpnPar3 (rpnPar1 (rpnWal (rpnPar2 (rpnPar1 (rpnWal (rpnWim (rpnPar3 (rpnPar2 (rpnPar1 (s))))))))))))))
theorem wffList344_cl_B4 : WffList344 L344_cl_B4 rpnClause_B4_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p2) wffList344_p3) wffList344_wim) wffList344_wal) wffList344_p1) wffList344_p2) wffList344_wal) wffList344_p1) wffList344_p3) wffList344_wal) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B4_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B4_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB4 p1 p2 p3) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B4_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB4, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B7 : List (Fin 344) := L344_p1 ++ L344_p1 ++ L344_p2 ++ L344_weq ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_sel
abbrev rpnClause_B7_344 (s : WffState) : WffState := rpnSelect (rpnWn (rpnWal (rpnWn (rpnWeq (rpnPar2 (rpnPar1 (rpnPar1 (s))))))))
theorem wffList344_cl_B7 : WffList344 L344_cl_B7 rpnClause_B7_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p1) wffList344_p2) wffList344_weq) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B7_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B7_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB7 p1 p2) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B7_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB7, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B1 : List (Fin 344) := L344_p3 ++ L344_p1 ++ L344_wim ++ L344_p1 ++ L344_p2 ++ L344_wim ++ L344_p3 ++ L344_p2 ++ L344_wim ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B1_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnWim (rpnPar2 (rpnPar3 (rpnWim (rpnPar2 (rpnPar1 (rpnWim (rpnPar1 (rpnPar3 (s))))))))))))
theorem wffList344_cl_B1 : WffList344 L344_cl_B1 rpnClause_B1_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p3) wffList344_p1) wffList344_wim) wffList344_p1) wffList344_p2) wffList344_wim) wffList344_p3) wffList344_p2) wffList344_wim) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B1_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B1_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB1 p3 p1 p2) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B1_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB1, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_REP : List (Fin 344) := L344_v3 ++ L344_v1 ++ L344_v2 ++ L344_v1 ++ L344_p1 ++ L344_wal ++ L344_v2 ++ L344_v1 ++ L344_weq ++ L344_wim ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_v1 ++ L344_v2 ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_v3 ++ L344_v3 ++ L344_v0 ++ L344_wel ++ L344_v1 ++ L344_p1 ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_v3 ++ L344_v3 ++ L344_v0 ++ L344_wel ++ L344_v1 ++ L344_p1 ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_wim ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_sel
abbrev rpnClause_REP_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWn (rpnWal (rpnWn (rpnWal (rpnWn (rpnWim (rpnWn (rpnWim (rpnWel ((rpnVk 1) ((rpnVk 2) (rpnWn (rpnWal (rpnWn (rpnWn (rpnWim (rpnWn (rpnWal (rpnPar1 ((rpnVk 1) (rpnWel ((rpnVk 0) ((rpnVk 3) ((rpnVk 3) (rpnWim (rpnWn (rpnWal (rpnWn (rpnWn (rpnWim (rpnWn (rpnWal (rpnPar1 ((rpnVk 1) (rpnWel ((rpnVk 0) ((rpnVk 3) ((rpnVk 3) (rpnWel ((rpnVk 1) ((rpnVk 2) ((rpnVk 2) ((rpnVk 1) (rpnWal (rpnWn (rpnWal (rpnWn (rpnWal (rpnWim (rpnWeq ((rpnVk 1) ((rpnVk 2) (rpnWal (rpnPar1 ((rpnVk 1) ((rpnVk 2) ((rpnVk 1) ((rpnVk 3) (s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem wffList344_cl_REP : WffList344 L344_cl_REP rpnClause_REP_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v3) wffList344_v1) wffList344_v2) wffList344_v1) wffList344_p1) wffList344_wal) wffList344_v2) wffList344_v1) wffList344_weq) wffList344_wim) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_v1) wffList344_v2) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_v3) wffList344_v3) wffList344_v0) wffList344_wel) wffList344_v1) wffList344_p1) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_v3) wffList344_v3) wffList344_v0) wffList344_wel) wffList344_v1) wffList344_p1) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_wim) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_REP_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_REP_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axRep p1) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_REP_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axRep, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B8c : List (Fin 344) := L344_p3 ++ L344_p2 ++ L344_weq ++ L344_p1 ++ L344_p3 ++ L344_wel ++ L344_p1 ++ L344_p2 ++ L344_wel ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B8c_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnWel (rpnPar2 (rpnPar1 (rpnWel (rpnPar3 (rpnPar1 (rpnWeq (rpnPar2 (rpnPar3 (s))))))))))))
theorem wffList344_cl_B8c : WffList344 L344_cl_B8c rpnClause_B8c_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p3) wffList344_p2) wffList344_weq) wffList344_p1) wffList344_p3) wffList344_wel) wffList344_p1) wffList344_p2) wffList344_wel) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B8c_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B8c_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB8c p3 p2 p1) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B8c_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB8c, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B6c : List (Fin 344) := L344_p1 ++ L344_p1 ++ L344_p3 ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_p3 ++ L344_wim ++ L344_sel
abbrev rpnClause_B6c_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnPar3 (rpnWn (rpnWal (rpnWn (rpnWal (rpnPar3 (rpnPar1 (rpnPar1 (s))))))))))
theorem wffList344_cl_B6c : WffList344 L344_cl_B6c rpnClause_B6c_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p1) wffList344_p3) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_p3) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B6c_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B6c_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB6c p1 p3) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B6c_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB6c, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_UNI : List (Fin 344) := L344_v1 ++ L344_v2 ++ L344_v3 ++ L344_v2 ++ L344_v3 ++ L344_wel ++ L344_v3 ++ L344_v0 ++ L344_wel ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_wim ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_sel
abbrev rpnClause_UNI_344 (s : WffState) : WffState := rpnSelect (rpnWn (rpnWal (rpnWn (rpnWal (rpnWim (rpnWel ((rpnVk 1) ((rpnVk 2) (rpnWn (rpnWal (rpnWn (rpnWn (rpnWim (rpnWn (rpnWel ((rpnVk 0) ((rpnVk 3) (rpnWel ((rpnVk 3) ((rpnVk 2) ((rpnVk 3) ((rpnVk 2) ((rpnVk 1) (s))))))))))))))))))))))))
theorem wffList344_cl_UNI : WffList344 L344_cl_UNI rpnClause_UNI_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v1) wffList344_v2) wffList344_v3) wffList344_v2) wffList344_v3) wffList344_wel) wffList344_v3) wffList344_v0) wffList344_wel) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_wim) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_UNI_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_UNI_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then axUni else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_UNI_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axUni, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B8b : List (Fin 344) := L344_p3 ++ L344_p1 ++ L344_weq ++ L344_p3 ++ L344_p2 ++ L344_wel ++ L344_p1 ++ L344_p2 ++ L344_wel ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B8b_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnWel (rpnPar2 (rpnPar1 (rpnWel (rpnPar2 (rpnPar3 (rpnWeq (rpnPar1 (rpnPar3 (s))))))))))))
theorem wffList344_cl_B8b : WffList344 L344_cl_B8b rpnClause_B8b_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p3) wffList344_p1) wffList344_weq) wffList344_p3) wffList344_p2) wffList344_wel) wffList344_p1) wffList344_p2) wffList344_wel) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B8b_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B8b_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB8b p3 p1 p2) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B8b_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB8b, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B3 : List (Fin 344) := L344_p1 ++ L344_p1 ++ L344_wn ++ L344_p3 ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B3_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnPar3 (rpnWn (rpnPar1 (rpnPar1 (s)))))))
theorem wffList344_cl_B3 : WffList344 L344_cl_B3 rpnClause_B3_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p1) wffList344_wn) wffList344_p3) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B3_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B3_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB3 p1 p3) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B3_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB3, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_INF : List (Fin 344) := L344_v1 ++ L344_v0 ++ L344_v1 ++ L344_wel ++ L344_v0 ++ L344_v0 ++ L344_v1 ++ L344_wel ++ L344_v2 ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_v1 ++ L344_v1 ++ L344_v2 ++ L344_wel ++ L344_v1 ++ L344_v0 ++ L344_weq ++ L344_wim ++ L344_v1 ++ L344_v0 ++ L344_weq ++ L344_v1 ++ L344_v2 ++ L344_wel ++ L344_wim ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_wal ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_sel
abbrev rpnClause_INF_344 (s : WffState) : WffState := rpnSelect (rpnWn (rpnWal (rpnWn (rpnWn (rpnWim (rpnWn (rpnWal (rpnWim (rpnWn (rpnWal (rpnWn (rpnWn (rpnWim (rpnWn (rpnWal (rpnWn (rpnWim (rpnWn (rpnWim (rpnWel ((rpnVk 2) ((rpnVk 1) (rpnWeq ((rpnVk 0) ((rpnVk 1) (rpnWim (rpnWeq ((rpnVk 0) ((rpnVk 1) (rpnWel ((rpnVk 2) ((rpnVk 1) ((rpnVk 1) (rpnWel ((rpnVk 1) ((rpnVk 2) ((rpnVk 2) (rpnWel ((rpnVk 1) ((rpnVk 0) ((rpnVk 0) (rpnWel ((rpnVk 1) ((rpnVk 0) ((rpnVk 1) (s))))))))))))))))))))))))))))))))))))))))))))))
theorem wffList344_cl_INF : WffList344 L344_cl_INF rpnClause_INF_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v1) wffList344_v0) wffList344_v1) wffList344_wel) wffList344_v0) wffList344_v0) wffList344_v1) wffList344_wel) wffList344_v2) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_v1) wffList344_v1) wffList344_v2) wffList344_wel) wffList344_v1) wffList344_v0) wffList344_weq) wffList344_wim) wffList344_v1) wffList344_v0) wffList344_weq) wffList344_v1) wffList344_v2) wffList344_wel) wffList344_wim) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_wal) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_INF_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_INF_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then axInf else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_INF_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axInf, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B2 : List (Fin 344) := L344_p3 ++ L344_wn ++ L344_p3 ++ L344_wim ++ L344_p3 ++ L344_wim ++ L344_sel
abbrev rpnClause_B2_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnPar3 (rpnWim (rpnPar3 (rpnWn (rpnPar3 (s)))))))
theorem wffList344_cl_B2 : WffList344 L344_cl_B2 rpnClause_B2_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p3) wffList344_wn) wffList344_p3) wffList344_wim) wffList344_p3) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B2_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B2_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB2 p3) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B2_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB2, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_POW : List (Fin 344) := L344_v1 ++ L344_v2 ++ L344_v3 ++ L344_v3 ++ L344_v2 ++ L344_wel ++ L344_v3 ++ L344_v0 ++ L344_wel ++ L344_wim ++ L344_wal ++ L344_v2 ++ L344_v1 ++ L344_wel ++ L344_wim ++ L344_wal ++ L344_wn ++ L344_wal ++ L344_wn ++ L344_sel
abbrev rpnClause_POW_344 (s : WffState) : WffState := rpnSelect (rpnWn (rpnWal (rpnWn (rpnWal (rpnWim (rpnWel ((rpnVk 1) ((rpnVk 2) (rpnWal (rpnWim (rpnWel ((rpnVk 0) ((rpnVk 3) (rpnWel ((rpnVk 2) ((rpnVk 3) ((rpnVk 3) ((rpnVk 2) ((rpnVk 1) (s))))))))))))))))))))
theorem wffList344_cl_POW : WffList344 L344_cl_POW rpnClause_POW_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v1) wffList344_v2) wffList344_v3) wffList344_v3) wffList344_v2) wffList344_wel) wffList344_v3) wffList344_v0) wffList344_wel) wffList344_wim) wffList344_wal) wffList344_v2) wffList344_v1) wffList344_wel) wffList344_wim) wffList344_wal) wffList344_wn) wffList344_wal) wffList344_wn) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_POW_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_POW_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then axPow else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_POW_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axPow, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B8a : List (Fin 344) := L344_p3 ++ L344_p1 ++ L344_weq ++ L344_p3 ++ L344_p2 ++ L344_weq ++ L344_p1 ++ L344_p2 ++ L344_weq ++ L344_wim ++ L344_wim ++ L344_sel
abbrev rpnClause_B8a_344 (s : WffState) : WffState := rpnSelect (rpnWim (rpnWim (rpnWeq (rpnPar2 (rpnPar1 (rpnWeq (rpnPar2 (rpnPar3 (rpnWeq (rpnPar1 (rpnPar3 (s))))))))))))
theorem wffList344_cl_B8a : WffList344 L344_cl_B8a rpnClause_B8a_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p3) wffList344_p1) wffList344_weq) wffList344_p3) wffList344_p2) wffList344_weq) wffList344_p1) wffList344_p2) wffList344_weq) wffList344_wim) wffList344_wim) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B8a_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B8a_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (axB8a p3 p1 p2) else top, stk, ac - 1, p1, p2, p3⟩ := by
  cases ac <;>
    simp [rpnClause_B8a_344, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB8a, axRepRhs, axInfSingleton,
      zfEx, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll]

def L344_cl_B6a : List (Fin 344) := L344_p1 ++ L344_p2 ++ L344_weq ++ L344_p3 ++ L344_p1 ++ L344_p2 ++ L344_weq ++ L344_wal ++ L344_wim ++ L344_p1 ++ L344_p2 ++ L344_wel ++ L344_p3 ++ L344_p1 ++ L344_p2 ++ L344_wel ++ L344_wal ++ L344_wim ++ L344_wn ++ L344_wim ++ L344_wn ++ L344_b6a_chk ++ L344_sel
abbrev rpnClause_B6a_344 (s : WffState) : WffState := rpnSelect (rpnB6aChk12 (rpnWn (rpnWim (rpnWn (rpnWim (rpnWal (rpnWel (rpnPar2 (rpnPar1 (rpnPar3 (rpnWel (rpnPar2 (rpnPar1 (rpnWim (rpnWal (rpnWeq (rpnPar2 (rpnPar1 (rpnPar3 (rpnWeq (rpnPar2 (rpnPar1 (s)))))))))))))))))))))))
theorem wffList344_cl_B6a : WffList344 L344_cl_B6a rpnClause_B6a_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_p1) wffList344_p2) wffList344_weq) wffList344_p3) wffList344_p1) wffList344_p2) wffList344_weq) wffList344_wal) wffList344_wim) wffList344_p1) wffList344_p2) wffList344_wel) wffList344_p3) wffList344_p1) wffList344_p2) wffList344_wel) wffList344_wal) wffList344_wim) wffList344_wn) wffList344_wim) wffList344_wn) wffList344_b6a_chk) wffList344_sel
set_option linter.unusedSimpArgs false in
@[simp] theorem rpnClause_B6a_344_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClause_B6a_344 ⟨top, stk, ac, p1, p2, p3⟩ =
      ⟨if ac > 0 then (if p1 = p3 ∨ p2 = p3 then 0 else (axB6a p1 p2 p3)) else top,
       stk, ac - 1, p1, 0, 0⟩ := by
  cases ac <;> by_cases hp1 : p1 = p3 <;> by_cases hp2 : p2 = p3 <;>
    simp [rpnClause_B6a_344, rpnB6aChk12, rpnPar1, rpnPar2, rpnPar3, rpnWeq, rpnWel, rpnWim, rpnWn, rpnWal,
      rpnCons, rpnVk, rpnSelect, axB6a, zfAnd, zfEq, zfMem, zfImp, zfNot, zfAll, hp1, hp2, Ne.symm]

def L344_cl_GEN : List (Fin 344) := L344_cp3 ++ L344_p1 ++ L344_p3 ++ L344_wal ++ L344_sel
abbrev rpnClause_GEN_344 (s : WffState) : WffState := rpnSelect (rpnWal (rpnPar3 (rpnPar1 (rpnCparam3Add (s)))))
theorem wffList344_cl_GEN : WffList344 L344_cl_GEN rpnClause_GEN_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_cp3) wffList344_p1) wffList344_p3) wffList344_wal) wffList344_sel
@[simp] theorem rpnClause_GEN_344_eval (top stk ac p1 p2 : ℕ) :
    rpnClause_GEN_344 ⟨top, stk, ac, p1, p2, 0⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨zfAll p1 u.1, u.2, ac - 1, p1, p2, u.1⟩
      else ⟨top, stk, 0, p1, p2, 0⟩ := by
  cases ac with
  | zero =>
    simp [rpnClause_GEN_344, rpnCparam3Add, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk]
  | succ ac' =>
    simp [rpnClause_GEN_344, rpnCparam3Add, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk, zfAll]

def L344_cl_DET : List (Fin 344) := L344_cp2 ++ L344_p3_clr ++ L344_p1 ++ L344_wim ++ L344_det_chk ++ L344_sel
abbrev rpnClause_DET_344 (s : WffState) : WffState := rpnSelect (rpnDetChk12 (rpnWim (rpnPar1 (rpnPar3Clr (rpnCparam2Add (s))))))
theorem wffList344_cl_DET : WffList344 L344_cl_DET rpnClause_DET_344 :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_cp2) wffList344_p3_clr) wffList344_p1) wffList344_wim) wffList344_det_chk) wffList344_sel
@[simp] theorem rpnClause_DET_344_eval (top stk ac p1 p3 : ℕ) :
    rpnClause_DET_344 ⟨top, stk, ac, p1, 0, p3⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨if zfImp p3 p1 = u.1 then p1 else 0, u.2, ac - 1, p1, 0, 0⟩
      else ⟨top, stk, 0, p1, 0, 0⟩ := by
  cases ac with
  | zero =>
    simp [rpnClause_DET_344, rpnCparam2Add, rpnDetChk12, rpnPar3Clr, rpnPar1, rpnWim,
      rpnSelect, rpnCons, rpnVk]
  | succ ac' =>
    simp only [rpnClause_DET_344, rpnCparam2Add, rpnDetChk12, rpnPar3Clr, rpnPar1, rpnWim,
      rpnSelect, rpnCons, rpnVk, zfImp, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel, Nat.zero_add, cantorUnpair_cantorPair]
    by_cases h : cantorPair (cantorPair p3 p1) 2 = (cantorUnpair stk).1 <;> simp [h]

def header344 : List (Fin 344) := [76, 105, 108, 98, 130, 116, 98, 130, 120, 98, 130, 122, 98, 130, 124]

def L344_all : List (Fin 344) :=
  L344_v0 ++ L344_cl_EXT ++ L344_cl_B6b ++ L344_cl_B4 ++ L344_cl_B7 ++ L344_cl_B1 ++ L344_cl_REP ++ L344_cl_B8c ++ L344_cl_B6c ++ L344_cl_UNI ++ L344_cl_B8b ++ L344_cl_B3 ++ L344_cl_INF ++ L344_cl_B2 ++ L344_cl_POW ++ L344_cl_B8a ++ L344_cl_B6a ++ L344_cl_GEN ++ L344_cl_DET

def rpnZf344AllClausesOp (s : WffState) : WffState :=
  rpnClause_DET_344 (rpnClause_GEN_344 (rpnClause_B6a_344 (rpnClause_B8a_344 (rpnClause_POW_344 (rpnClause_B2_344 (rpnClause_INF_344 (rpnClause_B3_344 (rpnClause_B8b_344 (rpnClause_UNI_344 (rpnClause_B6c_344 (rpnClause_B8c_344 (rpnClause_REP_344 (rpnClause_B1_344 (rpnClause_B7_344 (rpnClause_B4_344 (rpnClause_B6b_344 (rpnClause_EXT_344 ((rpnVk 0) (s)))))))))))))))))))

theorem wffList344_all : WffList344 L344_all rpnZf344AllClausesOp :=
  wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_append (wffList344_v0) wffList344_cl_EXT) wffList344_cl_B6b) wffList344_cl_B4) wffList344_cl_B7) wffList344_cl_B1) wffList344_cl_REP) wffList344_cl_B8c) wffList344_cl_B6c) wffList344_cl_UNI) wffList344_cl_B8b) wffList344_cl_B3) wffList344_cl_INF) wffList344_cl_B2) wffList344_cl_POW) wffList344_cl_B8a) wffList344_cl_B6a) wffList344_cl_GEN) wffList344_cl_DET

set_option maxHeartbeats 0 in
-- Exhaustive decidable comparison of the 2,687-leaf flattened A_set DAG against the RPN program.
theorem tree344_flat_eq :
    tree344.flat.dropLast = header344 ++ L344_all := by
  decide

def zf344ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) : ℕ × ℕ :=
  let stk0 := cantorPair topwff wffstack
  match ac with
  | 0 => (0, stk0)
  | 1 => (axExt, stk0)
  | 2 => ((axB6b p1 p2 p3), stk0)
  | 3 => ((axB4 p1 p2 p3), stk0)
  | 4 => ((axB7 p1 p2), stk0)
  | 5 => ((axB1 p3 p1 p2), stk0)
  | 6 => ((axRep p1), stk0)
  | 7 => ((axB8c p3 p2 p1), stk0)
  | 8 => ((axB6c p1 p3), stk0)
  | 9 => (axUni, stk0)
  | 10 => ((axB8b p3 p1 p2), stk0)
  | 11 => ((axB3 p1 p3), stk0)
  | 12 => (axInf, stk0)
  | 13 => ((axB2 p3), stk0)
  | 14 => (axPow, stk0)
  | 15 => ((axB8a p3 p1 p2), stk0)
  | 16 => if p1 = p3 ∨ p2 = p3 then (0, stk0) else ((axB6a p1 p2 p3), stk0)
  | 17 =>
    let pop1 := cantorUnpair stk0
    (zfAll p1 pop1.1, pop1.2)
  | _ + 18 =>
    let pop1 := cantorUnpair stk0
    let φ := pop1.1
    let pop2 := cantorUnpair pop1.2
    let maj := pop2.1
    let stk2 := pop2.2
    if zfImp φ p1 = maj then (p1, stk2) else (0, stk2)

set_option linter.flexible false in
theorem rpnZf344AllClauses_eq_zf344ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) :
    let out := rpnZf344AllClausesOp ⟨topwff, wffstack, ac, p1, p2, p3⟩
    (out.topwff, out.wffstack) = zf344ClauseDispatch topwff wffstack ac p1 p2 p3 ∧
    out.param2 = 0 ∧ out.param3 = 0 := by
  dsimp only
  unfold rpnZf344AllClausesOp zf344ClauseDispatch
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  all_goals (simp [rpnVk]; try (split_ifs <;> rfl))

def zf344MainNext (c : ZfMainCfg) : ZfMainCfg :=
  let pl1 := if c.prooflist = 0 then c.nextproof else c.prooflist - 1
  let np' := if c.prooflist = 0 then c.nextproof + 1 else c.nextproof
  let u1 := cantorUnpair pl1
  let u2 := cantorUnpair u1.2
  let u3 := cantorUnpair u2.2
  let u4 := cantorUnpair u3.2
  let res := zf344ClauseDispatch c.topwff c.wffstack u1.1 u2.1 u3.1 u4.1
  ⟨u4.2, np', res.1, res.2⟩

def zf344MainStep (c : ZfMainCfg) : Option ZfMainCfg :=
  let c' := zf344MainNext c
  if c'.topwff = 1 then none else some c'

def zf344MainNSteps : ℕ → ZfMainCfg → Option ZfMainCfg
  | 0, c => some c
  | n + 1, c => (zf344MainStep c).bind (zf344MainNSteps n)

theorem zf344MainNSteps_add (a b : ℕ) (c : ZfMainCfg) :
    zf344MainNSteps (a + b) c = (zf344MainNSteps a c).bind (zf344MainNSteps b) := by
  induction a generalizing c with
  | zero => simp [zf344MainNSteps]
  | succ a ih =>
    rw [Nat.succ_add, zf344MainNSteps, zf344MainNSteps]
    cases h : zf344MainStep c with
    | none => rfl
    | some c1 => exact ih c1

theorem zf344MainNSteps_bind_eq {a b : ℕ} {c c₁ c₂ : ZfMainCfg}
    (h1 : zf344MainNSteps a c = some c₁) (h2 : zf344MainNSteps b c₁ = some c₂) :
    zf344MainNSteps (a + b) c = some c₂ := by
  rw [zf344MainNSteps_add, h1, Option.bind_some, h2]

def Zf344MainHalts : Prop :=
  ∃ n c, zf344MainNSteps n zfMainInit = some c ∧ zf344MainStep c = none

def RegsInv10 (regs : List ℕ) : Prop :=
  regs.length = 10 ∧ regs.getD 6 0 = 0 ∧ regs.getD 7 0 = 0 ∧ regs.getD 8 0 = 0 ∧ regs.getD 9 0 = 0

theorem regs_eq_of_regsInv10 {regs : List ℕ} (h : RegsInv10 regs) :
    regs = [regs.getD 0 0, regs.getD 1 0, regs.getD 2 0, regs.getD 3 0, regs.getD 4 0,
            regs.getD 5 0, 0, 0, 0, 0] := by
  obtain ⟨hlen, h6, h7, h8, h9⟩ := h
  rcases regs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all [List.getD]

theorem header344_eval_aux (pl np top stk ac0 p1_0 : ℕ) :
    let prooflist₁ := if pl = 0 then np else pl - 1
    let nextproof' := if pl = 0 then np + 1 else np
    let u1 := cantorUnpair prooflist₁
    let u2 := cantorUnpair u1.2
    let u3 := cantorUnpair u2.2
    let u4 := cantorUnpair u3.2
    evalList344 header344 [pl, np, top, stk, ac0, p1_0, 0, 0, 0, 0] =
      wffStateToRegs10 u4.2 nextproof' ⟨top, stk, u1.1, u2.1, u3.1, u4.1⟩ := by
  intro prooflist₁ nextproof' u1 u2 u3 u4
  have hhead : evalList344 [76, 105, 108] [pl, np, top, stk, ac0, p1_0, 0, 0, 0, 0] =
      [prooflist₁, nextproof', top, stk, 0, 0, 0, 0, 0, 0] := by
    by_cases hpl : pl = 0 <;>
      simp [evalList344, evalOp344, reg95Op, reg97Op, prooflist₁, nextproof', hpl]
  have hsplit : header344 = [76, 105, 108] ++
      [98, 130, 116, 98, 130, 120,
       98, 130, 122, 98, 130, 124] := rfl
  rw [hsplit, evalList344_append, hhead]
  simp [evalList344, evalOp344, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs10,
    u1, u2, u3, u4]

theorem header344_eval {regs : List ℕ} (hInv : RegsInv10 regs) :
    let prooflist₁ := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
    let nextproof' := if regs.getD 0 0 = 0 then regs.getD 1 0 + 1 else regs.getD 1 0
    let u1 := cantorUnpair prooflist₁
    let u2 := cantorUnpair u1.2
    let u3 := cantorUnpair u2.2
    let u4 := cantorUnpair u3.2
    evalList344 header344 regs =
      wffStateToRegs10 u4.2 nextproof' ⟨regs.getD 2 0, regs.getD 3 0, u1.1, u2.1, u3.1, u4.1⟩ := by
  intro prooflist₁ nextproof' u1 u2 u3 u4
  conv_lhs => rw [regs_eq_of_regsInv10 hInv]
  exact header344_eval_aux _ _ _ _ _ _

def projMainCfg10 (regs : List ℕ) : ZfMainCfg :=
  ⟨regs.getD 0 0, regs.getD 1 0, regs.getD 2 0, regs.getD 3 0⟩

theorem tree344_main_eval {regs : List ℕ} (hInv : RegsInv10 regs) :
    let out := evalList344 (header344 ++ L344_all) regs
    RegsInv10 out ∧ projMainCfg10 out = zf344MainNext (projMainCfg10 regs) := by
  dsimp only
  rw [evalList344_append, header344_eval hInv, wffList344_all]
  let pl1 := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
  let np' := if regs.getD 0 0 = 0 then regs.getD 1 0 + 1 else regs.getD 1 0
  let u1 := cantorUnpair pl1
  let u2 := cantorUnpair u1.2
  let u3 := cantorUnpair u2.2
  let u4 := cantorUnpair u3.2
  have h := rpnZf344AllClauses_eq_zf344ClauseDispatch (regs.getD 2 0) (regs.getD 3 0) u1.1 u2.1 u3.1 u4.1
  dsimp only at h
  obtain ⟨hdisp, hp2, hp3⟩ := h
  rw [Prod.mk.injEq] at hdisp
  refine ⟨⟨rfl, ?_, ?_, rfl, rfl⟩, ?_⟩
  · exact hp2
  · exact hp3
  · have hcfg : ∀ pl np st,
        projMainCfg10 (wffStateToRegs10 pl np st) = ⟨pl, np, st.topwff, st.wffstack⟩ :=
      fun _ _ _ => rfl
    rw [hcfg, hdisp.1, hdisp.2]
    rfl

/-! ### 5.4 Halt Check (`main().123` at `List.replicate 3 1`) & Constructive `ZFInconsistent` Equivalence -/

theorem main123_eval_344 (regs : List ℕ) (hlen : regs.length = 10) :
    match regs.getD 2 0 with
    | 1 => ∃ s, zf344LogNSteps s ⟨List.replicate 3 1, regs⟩ =
              some ⟨List.replicate 3 1 ++ [1] ++ [1], regs.set 2 0⟩ ∧
           zf344LogStep ⟨List.replicate 3 1 ++ [1] ++ [1], regs.set 2 0⟩ = none
    | _ => ∃ s ≥ 1, zf344LogNSteps s ⟨List.replicate 3 1, regs⟩ = some ⟨[], regs⟩ := by
  have hP : walkReach344 343 (List.replicate 3 1) = some 80 := by decide
  have hP1 := walkReach344_snoc hP (by decide) (b := 1) rfl
  have hP10 := walkReach344_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach344_snoc hP10 (by decide) (b := 1) rfl
  have hP1010 := walkReach344_snoc hP101 (by decide) (b := 0) rfl
  have hev0 : evalStack344 (List.replicate 3 1) = .decnz 2 (List.replicate 3 1 ++ [1]) [] := by
    have h := evalStack344_leaf0 hP (by decide) rfl (by decide)
    have hret : retStack (List.replicate 3 1) = [] := by decide
    rw [hret] at h; exact h
  have hev10 : evalStack344 (List.replicate 3 1 ++ [1]) =
      .decnz 2 (List.replicate 3 1 ++ [1] ++ [0] ++ [1]) (List.replicate 3 1 ++ [1] ++ [1]) := by
    have h := evalStack344_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack344_trimZeros (List.replicate 3 1 ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev_halt : evalStack344 (List.replicate 3 1 ++ [1] ++ [1]) = .halt := by
    have hw := walkTape344_of_walkReach344 hP1 (by decide) [] ((1 : Fin 2) :: List.replicate 66 0)
    simp only [isLeafState344, List.nil_append] at hw
    have hstep : walkTape344 81 (List.replicate 3 (1 : Fin 2) ++ [1]) ((1 : Fin 2) :: List.replicate 66 0) =
        .halt 81 (List.replicate 3 1 ++ [1]) ((1 : Fin 2) :: List.replicate 66 0) := rfl
    rw [hstep] at hw
    unfold evalStack344
    have hcat : List.replicate 3 (1 : Fin 2) ++ [1] ++ [1] ++ List.replicate 66 0 =
        (List.replicate 3 1 ++ [1]) ++ ((1 : Fin 2) :: List.replicate 66 0) := by simp
    rw [hcat, hw]
  have hev_brk : evalStack344 (List.replicate 3 1 ++ [1] ++ [0] ++ [1] ++ [1]) = .jump [] := by
    have h := evalStack344_break1 (P := List.replicate 3 1 ++ [1] ++ [0] ++ [1]) (k := 1) (by decide) hP101 (by decide) rfl
    have hpop : (popBreakRev 1 (List.replicate 3 (1 : Fin 2) ++ [1] ++ [0] ++ [1]).reverse).reverse = [] := by decide
    rw [hpop] at h; exact h
  rcases hv : regs.getD 2 0 with _ | v
  · exact ⟨1, le_refl 1, zf344LogStep_one (zf344LogStep_of_decnz_zero hev0 hv)⟩
  · rcases v with _ | v'
    · have h1 := zf344LogStep_of_decnz_succ hev0 hv
      have hv0 : (regs.set 2 0).getD 2 0 = 0 := getD_set_self regs 2 0 (by omega)
      have h2 := zf344LogStep_of_decnz_zero hev10 hv0
      refine ⟨2, step_zf344LogNSteps h1 (zf344LogStep_one h2), ?_⟩
      simp only [zf344LogStep, hev_halt]
    · have h1 := zf344LogStep_of_decnz_succ hev0 hv
      have hv1 : (regs.set 2 (v' + 1)).getD 2 0 = v' + 1 := getD_set_self regs 2 (v' + 1) (by omega)
      have h2 := zf344LogStep_of_decnz_succ hev10 hv1
      rw [List.set_set] at h2
      obtain ⟨s, hs, hsteps_n034, _⟩ := subEval344_84 (List.replicate 3 1 ++ [1] ++ [0] ++ [1] ++ [0]) hP1010 (regs.set 2 v') (by simp [hlen])
      dsimp only at hsteps_n034
      rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_n034
      have hrest : (regs.set 2 v').set 2 ((regs.set 2 v').getD 2 0 + 2) = regs := by
        rw [getD_set_self regs 2 v' (by omega), List.set_set]
        exact set_eq_self_of_getD_eq hv
      rw [hrest] at hsteps_n034
      have h4 := zf344LogStep_of_jump (regs := regs) hev_brk
      exact ⟨s + 3, by omega, step_zf344LogNSteps h1 (step_zf344LogNSteps h2
        (zf344LogNSteps_bind_eq hsteps_n034 (zf344LogStep_one h4)))⟩

theorem log_one_iter_344 {regs : List ℕ} (hInv : RegsInv10 regs) :
    match zf344MainStep (projMainCfg10 regs) with
    | none => ∃ s ch, zf344LogNSteps s ⟨[], regs⟩ = some ch ∧ zf344LogStep ch = none
    | some c' => ∃ s ≥ 1, ∃ regs', RegsInv10 regs' ∧ projMainCfg10 regs' = c' ∧
        zf344LogNSteps s ⟨[], regs⟩ = some ⟨[], regs'⟩ := by
  have hroot_reach : walkReach344 343 [] = some tree344.root := by rw [tree344_root]; rfl
  obtain ⟨s₁, hsteps₁, hlen₁⟩ := tree344.eval_rightmost tree344_rightmostOk [] hroot_reach regs hInv.1
  rw [tree344_rightDepth, tree344_flat_eq, List.nil_append] at hsteps₁
  rw [tree344_flat_eq] at hlen₁
  have htrim : trimZeros (List.replicate 3 (1 : Fin 2)) = List.replicate 3 1 := by decide
  rw [htrim] at hsteps₁
  have ⟨hInv_out, hproj_out⟩ := tree344_main_eval hInv
  generalize evalList344 (header344 ++ L344_all) regs = out at hsteps₁ hlen₁ hInv_out hproj_out
  have hmain := main123_eval_344 out hlen₁
  have htop_eq : out.getD 2 0 = (zf344MainNext (projMainCfg10 regs)).topwff := by
    rw [← hproj_out]; rfl
  unfold zf344MainStep
  dsimp only
  rcases ht : out.getD 2 0 with _ | v
  · rw [ht] at hmain htop_eq
    have hne : (zf344MainNext (projMainCfg10 regs)).topwff ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    obtain ⟨s₂, hs₂, hsteps₂⟩ := hmain
    exact ⟨s₁ + s₂, by omega, out, hInv_out, hproj_out, zf344LogNSteps_bind_eq hsteps₁ hsteps₂⟩
  · rcases v with _ | v'
    · rw [ht] at hmain htop_eq
      simp only [← htop_eq, ↓reduceIte]
      obtain ⟨s₂, hsteps₂, hnone⟩ := hmain
      exact ⟨s₁ + s₂, _, zf344LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩
    · rw [ht] at hmain htop_eq
      have hne : (zf344MainNext (projMainCfg10 regs)).topwff ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      obtain ⟨s₂, hs₂, hsteps₂⟩ := hmain
      exact ⟨s₁ + s₂, by omega, out, hInv_out, hproj_out, zf344LogNSteps_bind_eq hsteps₁ hsteps₂⟩

theorem zf344RegHalts_iff_zf344MainHalts : Zf344RegHalts ↔ Zf344MainHalts := by
  rw [zf344RegHalts_iff_zf344LogHalts]
  constructor
  · intro ⟨n, ch, hn, hnone⟩
    have haux : ∀ k (regs : List ℕ) (m : ℕ), RegsInv10 regs →
        zf344MainNSteps m zfMainInit = some (projMainCfg10 regs) →
        zf344LogNSteps k ⟨[], regs⟩ = some ch → Zf344MainHalts := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        intro regs m hInv hm hk
        have hiter := log_one_iter_344 hInv
        rcases hstep : zf344MainStep (projMainCfg10 regs) with _ | c'
        · exact ⟨m, projMainCfg10 regs, hm, hstep⟩
        · rw [hstep] at hiter
          obtain ⟨s, hs, regs', hInv', hproj', hsteps_s⟩ := hiter
          by_cases hks : k < s
          · exfalso
            obtain ⟨d, hd⟩ : ∃ d, s = k + (d + 1) := ⟨s - k - 1, by omega⟩
            rw [hd, zf344LogNSteps_add, hk, Option.bind_some] at hsteps_s
            rw [zf344LogNSteps_of_halt hnone (by omega)] at hsteps_s
            cases hsteps_s
          · have hsplit : k = s + (k - s) := by omega
            rw [hsplit, zf344LogNSteps_add, hsteps_s, Option.bind_some] at hk
            have hm' : zf344MainNSteps (m + 1) zfMainInit = some (projMainCfg10 regs') := by
              rw [hproj']
              exact zf344MainNSteps_bind_eq hm (by simp [zf344MainNSteps, hstep])
            exact ih (k - s) (by omega) regs' (m + 1) hInv' hm' hk
    exact haux n (List.replicate 10 0) 0 ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hn
  · intro ⟨n, cf, hn, hnone⟩
    have hreach : ∀ m cm, zf344MainNSteps m zfMainInit = some cm →
        ∃ s regs, RegsInv10 regs ∧ projMainCfg10 regs = cm ∧
          zf344LogNSteps s ⟨[], List.replicate 10 0⟩ = some ⟨[], regs⟩ := by
      intro m; induction m with
      | zero =>
        intro cm h0; injection h0 with h'; subst h'
        exact ⟨0, List.replicate 10 0, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      | succ m ih =>
        intro cm hm
        rw [show m + 1 = m + 1 from rfl, zf344MainNSteps_add] at hm
        rcases hm' : zf344MainNSteps m zfMainInit with _ | c_mid
        · rw [hm'] at hm; cases hm
        · rw [hm', Option.bind_some] at hm
          simp only [zf344MainNSteps] at hm
          rcases hs_mid : zf344MainStep c_mid with _ | c_next
          · rw [hs_mid] at hm; cases hm
          · rw [hs_mid, Option.bind_some] at hm
            injection hm with hcm; subst hcm
            obtain ⟨s₁, regs₁, hInv₁, hproj₁, hsteps₁⟩ := ih c_mid hm'
            have hiter := log_one_iter_344 hInv₁
            rw [hproj₁, hs_mid] at hiter
            obtain ⟨s₂, _, regs₂, hInv₂, hproj₂, hsteps₂⟩ := hiter
            exact ⟨s₁ + s₂, regs₂, hInv₂, hproj₂, zf344LogNSteps_bind_eq hsteps₁ hsteps₂⟩
    obtain ⟨s₁, regs, hInv, hproj, hsteps₁⟩ := hreach n cf hn
    have hiter := log_one_iter_344 hInv
    rw [hproj, hnone] at hiter
    obtain ⟨s₂, ch, hsteps₂, hnone_ch⟩ := hiter
    exact ⟨s₁ + s₂, ch, zf344LogNSteps_bind_eq hsteps₁ hsteps₂, hnone_ch⟩

/-! ### 5.5 Soundness & Completeness of `Zf344MainHalts` for `ZFInconsistent` -/

theorem zf344ClauseDispatch_preserves_provable {topwff wffstack : ℕ}
    (h : StackAllZfProvable topwff wffstack) (ac p1 p2 p3 : ℕ) :
    let res := zf344ClauseDispatch topwff wffstack ac p1 p2 p3
    StackAllZfProvable res.1 res.2 := by
  have hmoot : ZFProvable 0 := ZFProvable.moot
  have hpush0 : StackAllZfProvable 0 (cantorPair topwff wffstack) := h.push hmoot
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  · exact hpush0
  · exact h.push ZFProvable.ext
  · exact h.push (ZFProvable.b6b p1 p2 p3)
  · exact h.push (ZFProvable.b4 p1 p2 p3)
  · exact h.push (ZFProvable.b7 p1 p2)
  · exact h.push (ZFProvable.b1 p3 p1 p2)
  · exact h.push (ZFProvable.rep p1)
  · exact h.push (ZFProvable.b8c p3 p2 p1)
  · exact h.push (ZFProvable.b6c p1 p3)
  · exact h.push ZFProvable.uni
  · exact h.push (ZFProvable.b8b p3 p1 p2)
  · exact h.push (ZFProvable.b3 p1 p3)
  · exact h.push ZFProvable.inf
  · exact h.push (ZFProvable.b2 p3)
  · exact h.push ZFProvable.pow
  · exact h.push (ZFProvable.b8a p3 p1 p2)
  · dsimp only [zf344ClauseDispatch]
    split_ifs with h6a
    · exact hpush0
    · rcases not_or.mp h6a with ⟨hne1, hne2⟩
      exact h.push (ZFProvable.b6a p1 p2 p3 hne1 (Ne.symm hne2))
  · dsimp only [zf344ClauseDispatch]
    have hpop1 := hpush0.pop
    have hall : ZFProvable (zfAll p1 (cantorUnpair (cantorPair topwff wffstack)).1) :=
      ZFProvable.gen p1 hpop1.top
    intro n
    cases n with
    | zero => exact hall
    | succ n => exact hpop1 (n + 1)
  · dsimp only [zf344ClauseDispatch]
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

theorem zf344MainNext_preserves_provable {c : ZfMainCfg}
    (h : StackAllZfProvable c.topwff c.wffstack) :
    StackAllZfProvable (zf344MainNext c).topwff (zf344MainNext c).wffstack :=
  zf344ClauseDispatch_preserves_provable h _ _ _ _

theorem zf344MainNSteps_preserves_provable {n : ℕ} {c₁ c₂ : ZfMainCfg}
    (h : StackAllZfProvable c₁.topwff c₁.wffstack)
    (hsteps : zf344MainNSteps n c₁ = some c₂) :
    StackAllZfProvable c₂.topwff c₂.wffstack := by
  induction n generalizing c₁ with
  | zero => injection hsteps with h'; subst h'; exact h
  | succ n ih =>
    unfold zf344MainNSteps at hsteps
    rcases hs : zf344MainStep c₁ with _ | c'
    · rw [hs] at hsteps; cases hsteps
    · rw [hs, Option.bind_some] at hsteps
      unfold zf344MainStep at hs
      dsimp only at hs
      split_ifs at hs with h1
      injection hs with hs'; subst hs'
      exact ih (zf344MainNext_preserves_provable h) hsteps

theorem zfInconsistent_of_zf344MainHalts (hHalts : Zf344MainHalts) : ZFInconsistent := by
  obtain ⟨n, c, hn, hnone⟩ := hHalts
  have hprov := zf344MainNSteps_preserves_provable stackAllZfProvable_init hn
  have hnext := zf344MainNext_preserves_provable hprov
  unfold zf344MainStep at hnone
  dsimp only at hnone
  split_ifs at hnone with htop1
  have h1 : ZFProvable (zf344MainNext c).topwff := hnext.top
  rw [htop1] at h1
  exact h1

def execStep344 (s : ProofStep) (p : ℕ × ℕ) : ℕ × ℕ :=
  zf344ClauseDispatch p.1 p.2 s.1 s.2.1 s.2.2.1 s.2.2.2

def execList344 : List ProofStep → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | s :: rest, p => execList344 rest (execStep344 s p)

@[simp]
theorem execList344_append (L₁ L₂ : List ProofStep) (p : ℕ × ℕ) :
    execList344 (L₁ ++ L₂) p = execList344 L₂ (execList344 L₁ p) := by
  induction L₁ generalizing p with
  | nil => rfl
  | cons s rest ih => exact ih (execStep344 s p)

theorem exists_proofList344_of_zfProvable {φ : ℕ} (h : ZFProvable φ) :
    ∃ L : List ProofStep, L ≠ [] ∧
      ∀ top stk : ℕ, execList344 L (top, stk) = (φ, cantorPair top stk) := by
  induction h with
  | moot => exact ⟨[(0, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | @mp φ ψ hφ himp ihφ ihimp =>
    obtain ⟨L_imp, _, himp_eval⟩ := ihimp
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_imp ++ L_φ ++ [(18, ψ, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList344_append, execList344_append, himp_eval, hφ_eval]
    simp [execList344, execStep344, zf344ClauseDispatch]
  | @gen x φ hφ ihφ =>
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_φ ++ [(17, x, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList344_append, hφ_eval]
    simp [execList344, execStep344, zf344ClauseDispatch]
  | b1 φ ψ χ => exact ⟨[(5, ψ, χ, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b2 φ => exact ⟨[(13, 0, 0, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b3 φ ψ => exact ⟨[(11, φ, 0, ψ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b4 x φ ψ => exact ⟨[(3, x, φ, ψ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6a x y z hxz hzy =>
    refine ⟨[(16, x, y, z)], List.cons_ne_nil _ _, fun top stk => ?_⟩
    have hcond : ¬ (x = z ∨ y = z) := not_or.mpr ⟨hxz, Ne.symm hzy⟩
    simp [execList344, execStep344, zf344ClauseDispatch, hcond]
  | b6b x y φ => exact ⟨[(2, x, y, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6c x φ => exact ⟨[(8, x, 0, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b7 x y => exact ⟨[(4, x, y, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8a x y z => exact ⟨[(15, y, z, x)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8b x y z => exact ⟨[(10, y, z, x)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8c x y z => exact ⟨[(7, z, y, x)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | ext => exact ⟨[(1, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | rep φ => exact ⟨[(6, φ, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | pow => exact ⟨[(14, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | uni => exact ⟨[(9, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | inf => exact ⟨[(12, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩

theorem zf344MainNext_packProofStep (s : ProofStep) (rest np top stk : ℕ) :
    zf344MainNext ⟨packProofStep s rest, np, top, stk⟩ =
      ⟨rest, np, (execStep344 s (top, stk)).1, (execStep344 s (top, stk)).2⟩ := by
  unfold zf344MainNext; simp [packProofStep, execStep344]

theorem zf344MainNext_zero_prooflist (P top stk : ℕ) :
    zf344MainNext ⟨0, P, top, stk⟩ = zf344MainNext ⟨P + 1, P + 1, top, stk⟩ := by
  unfold zf344MainNext; simp

theorem zf344MainNext_prooflist_lt {c : ZfMainCfg} (hpos : 0 < c.prooflist) :
    (zf344MainNext c).prooflist < c.prooflist ∧ (zf344MainNext c).nextproof = c.nextproof := by
  unfold zf344MainNext
  have hne : c.prooflist ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have h1 := cantorUnpair_snd_le (c.prooflist - 1)
  have h2 := cantorUnpair_snd_le (cantorUnpair (c.prooflist - 1)).2
  have h3 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2
  have h4 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2).2
  omega

private theorem step344_or_halts {n : ℕ} {c : ZfMainCfg}
    (hn : zf344MainNSteps n zfMainInit = some c) :
    Zf344MainHalts ∨ zf344MainNSteps (n + 1) zfMainInit = some (zf344MainNext c) := by
  by_cases h1 : (zf344MainNext c).topwff = 1
  · left; exact ⟨n, c, hn, by simp [zf344MainStep, h1]⟩
  · right
    have hstep : zf344MainStep c = some (zf344MainNext c) := by simp [zf344MainStep, h1]
    exact zf344MainNSteps_bind_eq hn (by simp [zf344MainNSteps, hstep])

private theorem drain344_prooflist_or_halts (pl : ℕ) :
    ∀ n np top stk,
      zf344MainNSteps n zfMainInit = some ⟨pl, np, top, stk⟩ →
      Zf344MainHalts ∨
        ∃ m top' stk', zf344MainNSteps m zfMainInit = some ⟨0, np, top', stk'⟩ := by
  induction pl using Nat.strong_induction_on with
  | h pl ih =>
    intro n np top stk hn
    rcases pl with _ | pl'
    · exact Or.inr ⟨n, top, stk, hn⟩
    · rcases step344_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · have hlt := zf344MainNext_prooflist_lt (c := ⟨pl' + 1, np, top, stk⟩) (Nat.succ_pos pl')
        rcases hlt with ⟨hpl_lt, hnp_eq⟩
        have hcfg : zf344MainNext ⟨pl' + 1, np, top, stk⟩ =
            ⟨(zf344MainNext ⟨pl' + 1, np, top, stk⟩).prooflist, np,
             (zf344MainNext ⟨pl' + 1, np, top, stk⟩).topwff,
             (zf344MainNext ⟨pl' + 1, np, top, stk⟩).wffstack⟩ := by
          cases h : zf344MainNext ⟨pl' + 1, np, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact ih _ hpl_lt (n + 1) np _ _ hnext

private theorem reaches344_nextproof_or_halts (N : ℕ) :
    Zf344MainHalts ∨
      ∃ n top stk, zf344MainNSteps n zfMainInit = some ⟨0, N, top, stk⟩ := by
  induction N with
  | zero => exact Or.inr ⟨0, 0, 0, rfl⟩
  | succ N ih =>
    rcases ih with hHalt | ⟨n, top, stk, hn⟩
    · exact Or.inl hHalt
    · rcases step344_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · rw [zf344MainNext_zero_prooflist] at hnext
        have hlt := zf344MainNext_prooflist_lt (c := ⟨N + 1, N + 1, top, stk⟩) (Nat.succ_pos N)
        have hcfg : zf344MainNext ⟨N + 1, N + 1, top, stk⟩ =
            ⟨(zf344MainNext ⟨N + 1, N + 1, top, stk⟩).prooflist, N + 1,
             (zf344MainNext ⟨N + 1, N + 1, top, stk⟩).topwff,
             (zf344MainNext ⟨N + 1, N + 1, top, stk⟩).wffstack⟩ := by
          cases h : zf344MainNext ⟨N + 1, N + 1, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact drain344_prooflist_or_halts _ (n + 1) (N + 1) _ _ hnext

private def packProofList : List ProofStep → ℕ
  | [] => 0
  | s :: rest => packProofStep s (packProofList rest)

private theorem exec344_prefix_or_halts (LInit : List ProofStep) (sLast : ProofStep) :
    ∀ n np top stk,
      zf344MainNSteps n zfMainInit =
        some ⟨packProofList (LInit ++ [sLast]), np, top, stk⟩ →
      Zf344MainHalts ∨
        zf344MainNSteps (n + LInit.length) zfMainInit =
          some ⟨packProofStep sLast 0, np,
            (execList344 LInit (top, stk)).1, (execList344 LInit (top, stk)).2⟩ := by
  induction LInit with
  | nil => intro n np top stk hn; exact Or.inr hn
  | cons s rest ih =>
    intro n np top stk hn
    simp only [List.cons_append, packProofList] at hn
    rcases step344_or_halts hn with hHalt | hnext
    · exact Or.inl hHalt
    · rw [zf344MainNext_packProofStep] at hnext
      rcases ih (n + 1) np (execStep344 s (top, stk)).1 (execStep344 s (top, stk)).2 hnext with
        hHalt | hdone
      · exact Or.inl hHalt
      · right
        have hlen : n + (s :: rest).length = n + 1 + rest.length := by simp; omega
        rw [hlen]; exact hdone

theorem zf344MainHalts_of_zfInconsistent (hInc : ZFInconsistent) : Zf344MainHalts := by
  obtain ⟨L, hne, hL⟩ := exists_proofList344_of_zfProvable hInc
  have hsplit : ∃ (LInit : List ProofStep) (sLast : ProofStep), L = LInit ++ [sLast] := by
    refine ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨LInit, sLast, hLeq⟩ := hsplit
  rcases LInit with _ | ⟨s0, rest⟩
  · have hpos : 0 < packProofStep sLast 0 := by unfold packProofStep; omega
    set P := packProofStep sLast 0 - 1
    have hP1 : P + 1 = packProofStep sLast 0 := Nat.sub_add_cancel hpos
    rcases reaches344_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · refine ⟨n, ⟨0, P, top, stk⟩, hn, ?_⟩
      unfold zf344MainStep
      rw [zf344MainNext_zero_prooflist, hP1, zf344MainNext_packProofStep]
      have h1 : (execStep344 sLast (top, stk)).1 = 1 := by
        have := hL top stk; rw [hLeq] at this; simp only [List.nil_append, execList344] at this; exact congrArg Prod.fst this
      simp [h1]
  · have hpos : 0 < packProofList (s0 :: rest ++ [sLast]) := by
      simp only [List.cons_append, packProofList]; unfold packProofStep; omega
    set P := packProofList (s0 :: rest ++ [sLast]) - 1
    have hP1 : P + 1 = packProofList (s0 :: rest ++ [sLast]) := Nat.sub_add_cancel hpos
    rcases reaches344_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · rcases step344_or_halts hn with hHalt | hnext
      · exact hHalt
      · rw [zf344MainNext_zero_prooflist, hP1] at hnext
        simp only [List.cons_append, packProofList] at hnext
        rw [zf344MainNext_packProofStep] at hnext
        rcases exec344_prefix_or_halts rest sLast (n + 1) (P + 1)
            (execStep344 s0 (top, stk)).1 (execStep344 s0 (top, stk)).2 hnext with hHalt | hpre
        · exact hHalt
        · refine ⟨n + 1 + rest.length, _, hpre, ?_⟩
          unfold zf344MainStep
          rw [zf344MainNext_packProofStep]
          have h1 : (execStep344 sLast (execList344 rest (execStep344 s0 (top, stk)))).1 = 1 := by
            have := hL top stk
            rw [hLeq, List.cons_append, execList344, execList344_append] at this
            simp only [execList344] at this
            exact congrArg Prod.fst this
          simp [h1]

theorem zf344MainHalts_iff_zfInconsistent : Zf344MainHalts ↔ ZFInconsistent :=
  ⟨zfInconsistent_of_zf344MainHalts, zf344MainHalts_of_zfInconsistent⟩

theorem zf344RegHalts_iff_zfInconsistent : Zf344RegHalts ↔ ZFInconsistent :=
  zf344RegHalts_iff_zf344MainHalts.trans zf344MainHalts_iff_zfInconsistent

theorem zf344RegHalts_iff_zf393RegHalts : Zf344RegHalts ↔ Zf393RegHalts :=
  zf344RegHalts_iff_zfInconsistent.trans zf393RegHalts_iff_zfInconsistent.symm

theorem zf344_halts_from_root20_iff_zf393RegHalts {pre : List ℕ} [Fact (pre ≠ [])] :
    (eval (step zf344) ⟨343, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf393RegHalts :=
  (zf344_halts_from_root20_iff_zf344RegHalts (pre := pre)).trans zf344RegHalts_iff_zf393RegHalts

end ConjectureMachines.Zf344
