/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry
public import Cryptids.Semantics.Zf393.Program

/-!
# Intermediate 361-State ZF Machine (`Cryptids.Zf361`)

`zf361` is obtained from Wade's 393-state machine `zf393` by eight register-level algebraic
reductions plus SLP call-tree compression:
1. All six register-level reductions from `Zf367` (`cons()`, `select()`, `S_sc1`, eliminating
   `6.break.2` and `6.continue.3`, header clear reordering).
2. Swapping `scratch2`/`scratch3` in `B6a` distinct-variable checks (`p1 -> sc3`, `p2 -> sc3`,
   `p3 -> sc2`), eliminating `while_decnz(param2, 99).0`.
3. Moving `GEN` and `DET` (Modus Ponens) to the end of `main()` (`ac = 19` for `GEN`, `ac ≥ 20`
   for `DET`), replacing the 8-state `cparam().n_076` (`ac = 1`) gadget with the 4-state
   `cparam_ge1` (`ac > 0`) gadget and dropping the redundant second `cparam(param3)` call.
4. Compressing the unified `A_set` binary DAG (`2,890` leaves) to `210` states with
   `max_z_walked = 8` (8-state `4.dispatch`).

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf361`
started at `main().0` (`State 360`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts (via `ZFInconsistent`).
-/

@[expose] public section

namespace ConjectureMachines.Zf361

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

/-! ## 1. Definition of `zf361` and Single-Step Lemmas -/
def zf361Trans_0 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 16 then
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
  else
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
            if a == 0 then some (0, .left, 25) else some (0, .left, 60)
        else
          if q.val < 27 then
            if a == 0 then some (0, .left, 27) else some (1, .left, 26)
          else
            if a == 0 then some (0, .left, 28) else some (1, .left, 26)
      else
        if q.val < 30 then
          if q.val < 29 then
            if a == 0 then some (0, .left, 28) else some (0, .left, 61)
          else
            if a == 0 then some (0, .right, 17) else some (1, .right, 49)
        else
          if q.val < 31 then
            if a == 0 then some (0, .right, 17) else some (1, .right, 50)
          else
            if a == 0 then some (0, .right, 17) else some (1, .right, 39)

def zf361Trans_1 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 48 then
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
            if a == 0 then some (0, .right, 17) else some (1, .right, 43)
        else
          if q.val < 47 then
            if a == 0 then some (0, .right, 17) else some (1, .right, 44)
          else
            if a == 0 then some (0, .right, 17) else some (1, .right, 31)
  else
    if q.val < 56 then
      if q.val < 52 then
        if q.val < 50 then
          if q.val < 49 then
            if a == 0 then some (0, .right, 17) else some (1, .right, 32)
          else
            if a == 0 then some (0, .right, 17) else some (1, .right, 47)
        else
          if q.val < 51 then
            if a == 0 then some (0, .right, 17) else some (1, .right, 48)
          else
            if a == 0 then some (0, .left, 52) else some (1, .left, 62)
      else
        if q.val < 54 then
          if q.val < 53 then
            if a == 0 then some (0, .left, 53) else some (1, .left, 62)
          else
            if a == 0 then some (0, .left, 54) else some (1, .left, 62)
        else
          if q.val < 55 then
            if a == 0 then some (0, .left, 55) else some (1, .left, 62)
          else
            if a == 0 then some (0, .left, 56) else some (1, .left, 62)
    else
      if q.val < 60 then
        if q.val < 58 then
          if q.val < 57 then
            if a == 0 then some (0, .left, 57) else some (1, .left, 62)
          else
            if a == 0 then some (0, .left, 58) else some (1, .left, 62)
        else
          if q.val < 59 then
            if a == 0 then some (0, .right, 59) else some (1, .left, 62)
          else
            if a == 0 then some (0, .right, 59) else some (1, .right, 360)
      else
        if q.val < 62 then
          if q.val < 61 then
            if a == 0 then some (1, .left, 62) else some (0, .left, 60)
          else
            if a == 0 then some (0, .left, 60) else some (0, .left, 61)
        else
          if q.val < 63 then
            if a == 0 then some (0, .left, 51) else some (1, .left, 62)
          else
            if a == 0 then some (0, .left, 63) else some (0, .left, 62)

def zf361Trans_2 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 80 then
    if q.val < 72 then
      if q.val < 68 then
        if q.val < 66 then
          if q.val < 65 then
            if a == 0 then some (0, .left, 64) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 42) else some (0, .left, 64)
        else
          if q.val < 67 then
            if a == 0 then some (0, .right, 67) else some (0, .left, 61)
          else
            if a == 0 then some (0, .right, 29) else some (1, .right, 68)
      else
        if q.val < 70 then
          if q.val < 69 then
            if a == 0 then some (0, .right, 69) else some (0, .left, 61)
          else
            if a == 0 then some (0, .right, 30) else some (1, .right, 93)
        else
          if q.val < 71 then
            if a == 0 then some (0, .right, 66) else some (1, .right, 71)
          else
            if a == 0 then some (0, .right, 120) else some (1, .right, 133)
    else
      if q.val < 76 then
        if q.val < 74 then
          if q.val < 73 then
            if a == 0 then some (0, .right, 66) else some (1, .right, 73)
          else
            if a == 0 then some (0, .right, 123) else some (1, .right, 135)
        else
          if q.val < 75 then
            if a == 0 then some (0, .right, 145) else some (1, .right, 138)
          else
            if a == 0 then some (0, .right, 76) else some (1, .right, 80)
      else
        if q.val < 78 then
          if q.val < 77 then
            if a == 0 then some (0, .right, 43) else some (1, .right, 77)
          else
            if a == 0 then some (0, .right, 78) else some (1, .right, 79)
        else
          if q.val < 79 then
            if a == 0 then some (0, .right, 45) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 140) else some (1, .right, 46)
  else
    if q.val < 88 then
      if q.val < 84 then
        if q.val < 82 then
          if q.val < 81 then
            if a == 0 then some (0, .right, 45) else some (1, .right, 81)
          else
            if a == 0 then some (0, .right, 144) else some (0, .left, 61)
        else
          if q.val < 83 then
            if a == 0 then some (0, .right, 75) else some (1, .right, 145)
          else
            if a == 0 then some (0, .right, 75) else some (1, .right, 98)
      else
        if q.val < 86 then
          if q.val < 85 then
            if a == 0 then some (0, .right, 85) else some (1, .right, 86)
          else
            if a == 0 then some (0, .right, 39) else some (0, .left, 61)
        else
          if q.val < 87 then
            if a == 0 then some (0, .right, 115) else some (1, .right, 87)
          else
            if a == 0 then some (0, .right, 129) else some (1, .right, 32)
    else
      if q.val < 92 then
        if q.val < 90 then
          if q.val < 89 then
            if a == 0 then some (0, .right, 47) else some (1, .right, 89)
          else
            if a == 0 then some (0, .right, 90) else none
        else
          if q.val < 91 then
            if a == 0 then some (0, .right, 47) else some (1, .right, 91)
          else
            if a == 0 then some (0, .right, 92) else some (0, .left, 61)
      else
        if q.val < 94 then
          if q.val < 93 then
            if a == 0 then some (0, .right, 48) else some (1, .right, 48)
          else
            if a == 0 then some (0, .right, 107) else some (1, .right, 143)
        else
          if q.val < 95 then
            if a == 0 then some (0, .right, 146) else some (1, .right, 95)
          else
            if a == 0 then some (0, .right, 49) else some (1, .right, 96)

def zf361Trans_3 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 112 then
    if q.val < 104 then
      if q.val < 100 then
        if q.val < 98 then
          if q.val < 97 then
            if a == 0 then some (0, .right, 97) else some (0, .left, 64)
          else
            if a == 0 then some (0, .right, 42) else some (1, .right, 149)
        else
          if q.val < 99 then
            if a == 0 then some (0, .right, 118) else some (1, .right, 131)
          else
            if a == 0 then some (0, .right, 100) else some (1, .right, 74)
      else
        if q.val < 102 then
          if q.val < 101 then
            if a == 0 then some (0, .right, 29) else some (1, .right, 101)
          else
            if a == 0 then some (0, .right, 126) else some (0, .left, 61)
        else
          if q.val < 103 then
            if a == 0 then some (0, .right, 43) else some (0, .left, 64)
          else
            if a == 0 then some (0, .right, 104) else some (1, .right, 105)
    else
      if q.val < 108 then
        if q.val < 106 then
          if q.val < 105 then
            if a == 0 then some (0, .right, 42) else some (1, .right, 102)
          else
            if a == 0 then some (0, .right, 137) else some (0, .left, 64)
        else
          if q.val < 107 then
            if a == 0 then some (0, .right, 39) else some (1, .right, 103)
          else
            if a == 0 then some (0, .right, 49) else some (1, .right, 103)
      else
        if q.val < 110 then
          if q.val < 109 then
            if a == 0 then some (0, .right, 44) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 50) else some (0, .left, 63)
        else
          if q.val < 111 then
            if a == 0 then some (0, .right, 48) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 48) else some (1, .right, 65)
  else
    if q.val < 120 then
      if q.val < 116 then
        if q.val < 114 then
          if q.val < 113 then
            if a == 0 then some (0, .right, 46) else some (1, .right, 65)
          else
            if a == 0 then some (0, .right, 44) else some (1, .right, 65)
        else
          if q.val < 115 then
            if a == 0 then some (0, .right, 29) else some (0, .left, 62)
          else
            if a == 0 then some (0, .right, 31) else some (1, .right, 116)
      else
        if q.val < 118 then
          if q.val < 117 then
            if a == 0 then some (0, .right, 40) else some (1, .right, 65)
          else
            if a == 0 then some (0, .right, 33) else some (0, .left, 62)
        else
          if q.val < 119 then
            if a == 0 then some (0, .right, 33) else some (1, .right, 111)
          else
            if a == 0 then some (0, .right, 33) else some (1, .right, 112)
    else
      if q.val < 124 then
        if q.val < 122 then
          if q.val < 121 then
            if a == 0 then some (0, .right, 35) else some (0, .left, 62)
          else
            if a == 0 then some (0, .right, 35) else some (1, .right, 111)
        else
          if q.val < 123 then
            if a == 0 then some (0, .right, 35) else some (1, .right, 112)
          else
            if a == 0 then some (0, .right, 37) else some (0, .left, 62)
      else
        if q.val < 126 then
          if q.val < 125 then
            if a == 0 then some (0, .right, 37) else some (1, .right, 111)
          else
            if a == 0 then some (0, .right, 37) else some (1, .right, 113)
        else
          if q.val < 127 then
            if a == 0 then some (0, .right, 41) else some (0, .left, 62)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 128)

def zf361Trans_4 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 144 then
    if q.val < 136 then
      if q.val < 132 then
        if q.val < 130 then
          if q.val < 129 then
            if a == 0 then some (0, .right, 30) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 130)
        else
          if q.val < 131 then
            if a == 0 then some (0, .right, 32) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 132)
      else
        if q.val < 134 then
          if q.val < 133 then
            if a == 0 then some (0, .right, 34) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 134)
        else
          if q.val < 135 then
            if a == 0 then some (0, .right, 36) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 136)
    else
      if q.val < 140 then
        if q.val < 138 then
          if q.val < 137 then
            if a == 0 then some (0, .right, 38) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 108)
        else
          if q.val < 139 then
            if a == 0 then some (0, .right, 41) else some (1, .right, 110)
          else
            if a == 0 then some (0, .right, 41) else some (1, .right, 109)
      else
        if q.val < 142 then
          if q.val < 141 then
            if a == 0 then some (0, .right, 43) else some (0, .left, 62)
          else
            if a == 0 then some (0, .right, 43) else some (1, .right, 142)
        else
          if q.val < 143 then
            if a == 0 then some (0, .right, 40) else some (0, .left, 63)
          else
            if a == 0 then some (0, .right, 43) else some (1, .right, 109)
  else
    if q.val < 152 then
      if q.val < 148 then
        if q.val < 146 then
          if q.val < 145 then
            if a == 0 then some (0, .right, 45) else some (0, .left, 62)
          else
            if a == 0 then some (0, .right, 47) else some (0, .left, 62)
        else
          if q.val < 147 then
            if a == 0 then some (0, .right, 47) else some (1, .right, 147)
          else
            if a == 0 then some (0, .right, 50) else some (1, .right, 65)
      else
        if q.val < 150 then
          if q.val < 149 then
            if a == 0 then some (0, .right, 47) else some (1, .right, 108)
          else
            if a == 0 then some (0, .right, 49) else some (1, .right, 110)
        else
          if q.val < 151 then
            if a == 0 then some (0, .right, 47) else some (1, .right, 109)
          else
            if a == 0 then some (0, .right, 114) else some (1, .right, 117)
    else
      if q.val < 156 then
        if q.val < 154 then
          if q.val < 153 then
            if a == 0 then some (0, .right, 106) else some (1, .right, 141)
          else
            if a == 0 then some (0, .right, 151) else some (1, .right, 152)
        else
          if q.val < 155 then
            if a == 0 then some (0, .right, 127) else some (1, .right, 152)
          else
            if a == 0 then some (0, .right, 131) else some (1, .right, 152)
      else
        if q.val < 158 then
          if q.val < 157 then
            if a == 0 then some (0, .right, 155) else some (1, .right, 71)
          else
            if a == 0 then some (0, .right, 152) else some (1, .right, 73)
        else
          if q.val < 159 then
            if a == 0 then some (0, .right, 156) else some (1, .right, 157)
          else
            if a == 0 then some (0, .right, 94) else some (1, .right, 139)

def zf361Trans_5 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 176 then
    if q.val < 168 then
      if q.val < 164 then
        if q.val < 162 then
          if q.val < 161 then
            if a == 0 then some (0, .right, 159) else some (1, .right, 48)
          else
            if a == 0 then some (0, .right, 160) else some (1, .right, 92)
        else
          if q.val < 163 then
            if a == 0 then some (0, .right, 159) else some (1, .right, 161)
          else
            if a == 0 then some (0, .right, 159) else some (1, .right, 92)
      else
        if q.val < 166 then
          if q.val < 165 then
            if a == 0 then some (0, .right, 160) else some (1, .right, 163)
          else
            if a == 0 then some (0, .right, 159) else some (1, .right, 98)
        else
          if q.val < 167 then
            if a == 0 then some (0, .right, 138) else some (1, .right, 94)
          else
            if a == 0 then some (0, .right, 150) else some (1, .right, 166)
    else
      if q.val < 172 then
        if q.val < 170 then
          if q.val < 169 then
            if a == 0 then some (0, .right, 138) else some (1, .right, 143)
          else
            if a == 0 then some (0, .right, 167) else some (1, .right, 168)
        else
          if q.val < 171 then
            if a == 0 then some (0, .right, 107) else some (1, .right, 169)
          else
            if a == 0 then some (0, .right, 92) else some (1, .right, 170)
      else
        if q.val < 174 then
          if q.val < 173 then
            if a == 0 then some (0, .right, 163) else some (1, .right, 171)
          else
            if a == 0 then some (0, .right, 170) else some (1, .right, 172)
        else
          if q.val < 175 then
            if a == 0 then some (0, .right, 165) else some (1, .right, 173)
          else
            if a == 0 then some (0, .right, 160) else some (1, .right, 174)
  else
    if q.val < 184 then
      if q.val < 180 then
        if q.val < 178 then
          if q.val < 177 then
            if a == 0 then some (0, .right, 170) else some (1, .right, 159)
          else
            if a == 0 then some (0, .right, 176) else some (1, .right, 170)
        else
          if q.val < 179 then
            if a == 0 then some (0, .right, 160) else some (1, .right, 177)
          else
            if a == 0 then some (0, .right, 176) else some (1, .right, 171)
      else
        if q.val < 182 then
          if q.val < 181 then
            if a == 0 then some (0, .right, 178) else some (1, .right, 179)
          else
            if a == 0 then some (0, .right, 163) else some (1, .right, 180)
        else
          if q.val < 183 then
            if a == 0 then some (0, .right, 175) else some (1, .right, 181)
          else
            if a == 0 then some (0, .right, 164) else some (1, .right, 182)
    else
      if q.val < 188 then
        if q.val < 186 then
          if q.val < 185 then
            if a == 0 then some (0, .right, 160) else some (1, .right, 171)
          else
            if a == 0 then some (0, .right, 173) else some (1, .right, 184)
        else
          if q.val < 187 then
            if a == 0 then some (0, .right, 184) else some (1, .right, 185)
          else
            if a == 0 then some (0, .right, 173) else some (1, .right, 186)
      else
        if q.val < 190 then
          if q.val < 189 then
            if a == 0 then some (0, .right, 187) else some (1, .right, 173)
          else
            if a == 0 then some (0, .right, 188) else some (1, .right, 164)
        else
          if q.val < 191 then
            if a == 0 then some (0, .right, 183) else some (1, .right, 189)
          else
            if a == 0 then some (0, .right, 160) else some (1, .right, 170)

def zf361Trans_6 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 208 then
    if q.val < 200 then
      if q.val < 196 then
        if q.val < 194 then
          if q.val < 193 then
            if a == 0 then some (0, .right, 170) else some (1, .right, 191)
          else
            if a == 0 then some (0, .right, 160) else some (1, .right, 192)
        else
          if q.val < 195 then
            if a == 0 then some (0, .right, 163) else some (1, .right, 193)
          else
            if a == 0 then some (0, .right, 159) else some (1, .right, 192)
      else
        if q.val < 198 then
          if q.val < 197 then
            if a == 0 then some (0, .right, 161) else some (1, .right, 195)
          else
            if a == 0 then some (0, .right, 161) else some (1, .right, 196)
        else
          if q.val < 199 then
            if a == 0 then some (0, .right, 184) else some (1, .right, 179)
          else
            if a == 0 then some (0, .right, 198) else some (1, .right, 184)
    else
      if q.val < 204 then
        if q.val < 202 then
          if q.val < 201 then
            if a == 0 then some (0, .right, 199) else some (1, .right, 186)
          else
            if a == 0 then some (0, .right, 175) else some (1, .right, 200)
        else
          if q.val < 203 then
            if a == 0 then some (0, .right, 197) else some (1, .right, 201)
          else
            if a == 0 then some (0, .right, 194) else some (1, .right, 202)
      else
        if q.val < 206 then
          if q.val < 205 then
            if a == 0 then some (0, .right, 179) else some (1, .right, 202)
          else
            if a == 0 then some (0, .right, 203) else some (1, .right, 204)
        else
          if q.val < 207 then
            if a == 0 then some (0, .right, 194) else some (1, .right, 179)
          else
            if a == 0 then some (0, .right, 206) else some (1, .right, 199)
  else
    if q.val < 216 then
      if q.val < 212 then
        if q.val < 210 then
          if q.val < 209 then
            if a == 0 then some (0, .right, 93) else some (1, .right, 99)
          else
            if a == 0 then some (0, .right, 179) else some (1, .right, 208)
        else
          if q.val < 211 then
            if a == 0 then some (0, .right, 209) else some (1, .right, 160)
          else
            if a == 0 then some (0, .right, 163) else some (1, .right, 161)
      else
        if q.val < 214 then
          if q.val < 213 then
            if a == 0 then some (0, .right, 210) else some (1, .right, 211)
          else
            if a == 0 then some (0, .right, 187) else some (1, .right, 212)
        else
          if q.val < 215 then
            if a == 0 then some (0, .right, 161) else some (1, .right, 163)
          else
            if a == 0 then some (0, .right, 192) else some (1, .right, 196)
    else
      if q.val < 220 then
        if q.val < 218 then
          if q.val < 217 then
            if a == 0 then some (0, .right, 179) else some (1, .right, 173)
          else
            if a == 0 then some (0, .right, 215) else some (1, .right, 216)
        else
          if q.val < 219 then
            if a == 0 then some (0, .right, 206) else some (1, .right, 187)
          else
            if a == 0 then some (0, .right, 208) else some (1, .right, 165)
      else
        if q.val < 222 then
          if q.val < 221 then
            if a == 0 then some (0, .right, 219) else some (1, .right, 184)
          else
            if a == 0 then some (0, .right, 218) else some (1, .right, 220)
        else
          if q.val < 223 then
            if a == 0 then some (0, .right, 217) else some (1, .right, 221)
          else
            if a == 0 then some (0, .right, 165) else some (1, .right, 179)

def zf361Trans_7 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 240 then
    if q.val < 232 then
      if q.val < 228 then
        if q.val < 226 then
          if q.val < 225 then
            if a == 0 then some (0, .right, 223) else some (1, .right, 165)
          else
            if a == 0 then some (0, .right, 222) else some (1, .right, 224)
        else
          if q.val < 227 then
            if a == 0 then some (0, .right, 214) else some (1, .right, 225)
          else
            if a == 0 then some (0, .right, 226) else some (1, .right, 212)
      else
        if q.val < 230 then
          if q.val < 229 then
            if a == 0 then some (0, .right, 213) else some (1, .right, 227)
          else
            if a == 0 then some (0, .right, 228) else some (1, .right, 211)
        else
          if q.val < 231 then
            if a == 0 then some (0, .right, 207) else some (1, .right, 229)
          else
            if a == 0 then some (0, .right, 205) else some (1, .right, 230)
    else
      if q.val < 236 then
        if q.val < 234 then
          if q.val < 233 then
            if a == 0 then some (0, .right, 190) else some (1, .right, 231)
          else
            if a == 0 then some (0, .right, 162) else some (1, .right, 232)
        else
          if q.val < 235 then
            if a == 0 then some (0, .right, 158) else some (1, .right, 233)
          else
            if a == 0 then some (0, .right, 234) else some (1, .right, 215)
      else
        if q.val < 238 then
          if q.val < 237 then
            if a == 0 then some (0, .right, 235) else some (1, .right, 200)
          else
            if a == 0 then some (0, .right, 154) else some (1, .right, 236)
        else
          if q.val < 239 then
            if a == 0 then some (0, .right, 153) else some (1, .right, 237)
          else
            if a == 0 then some (0, .right, 165) else some (1, .right, 184)
  else
    if q.val < 248 then
      if q.val < 244 then
        if q.val < 242 then
          if q.val < 241 then
            if a == 0 then some (0, .right, 219) else some (1, .right, 239)
          else
            if a == 0 then some (0, .right, 121) else some (1, .right, 133)
        else
          if q.val < 243 then
            if a == 0 then some (0, .right, 159) else some (1, .right, 241)
          else
            if a == 0 then some (0, .right, 179) else some (1, .right, 209)
      else
        if q.val < 246 then
          if q.val < 245 then
            if a == 0 then some (0, .right, 165) else some (1, .right, 242)
          else
            if a == 0 then some (0, .right, 244) else some (1, .right, 177)
        else
          if q.val < 247 then
            if a == 0 then some (0, .right, 124) else some (1, .right, 135)
          else
            if a == 0 then some (0, .right, 159) else some (1, .right, 246)
    else
      if q.val < 252 then
        if q.val < 250 then
          if q.val < 249 then
            if a == 0 then some (0, .right, 165) else some (1, .right, 247)
          else
            if a == 0 then some (0, .right, 245) else some (1, .right, 248)
        else
          if q.val < 251 then
            if a == 0 then some (0, .right, 243) else some (1, .right, 249)
          else
            if a == 0 then some (0, .right, 242) else some (1, .right, 247)
      else
        if q.val < 254 then
          if q.val < 253 then
            if a == 0 then some (0, .right, 192) else some (1, .right, 251)
          else
            if a == 0 then some (0, .right, 250) else some (1, .right, 252)
        else
          if q.val < 255 then
            if a == 0 then some (0, .right, 192) else some (1, .right, 243)
          else
            if a == 0 then some (0, .right, 245) else some (1, .right, 247)

def zf361Trans_8 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 272 then
    if q.val < 264 then
      if q.val < 260 then
        if q.val < 258 then
          if q.val < 257 then
            if a == 0 then some (0, .right, 255) else some (1, .right, 165)
          else
            if a == 0 then some (0, .right, 254) else some (1, .right, 256)
        else
          if q.val < 259 then
            if a == 0 then some (0, .right, 253) else some (1, .right, 257)
          else
            if a == 0 then some (0, .right, 242) else some (1, .right, 258)
      else
        if q.val < 262 then
          if q.val < 261 then
            if a == 0 then some (0, .right, 242) else some (1, .right, 177)
          else
            if a == 0 then some (0, .right, 173) else some (1, .right, 179)
        else
          if q.val < 263 then
            if a == 0 then some (0, .right, 192) else some (1, .right, 247)
          else
            if a == 0 then some (0, .right, 244) else some (1, .right, 192)
    else
      if q.val < 268 then
        if q.val < 266 then
          if q.val < 265 then
            if a == 0 then some (0, .right, 261) else some (1, .right, 199)
          else
            if a == 0 then some (0, .right, 264) else some (1, .right, 119)
        else
          if q.val < 267 then
            if a == 0 then some (0, .right, 125) else some (1, .right, 135)
          else
            if a == 0 then some (0, .right, 266) else some (1, .right, 82)
      else
        if q.val < 270 then
          if q.val < 269 then
            if a == 0 then some (0, .right, 122) else some (1, .right, 133)
          else
            if a == 0 then some (0, .right, 268) else some (1, .right, 267)
        else
          if q.val < 271 then
            if a == 0 then some (0, .right, 219) else some (1, .right, 251)
          else
            if a == 0 then some (0, .right, 173) else some (1, .right, 173)
  else
    if q.val < 280 then
      if q.val < 276 then
        if q.val < 274 then
          if q.val < 273 then
            if a == 0 then some (0, .right, 270) else some (1, .right, 271)
          else
            if a == 0 then some (0, .right, 248) else some (1, .right, 173)
        else
          if q.val < 275 then
            if a == 0 then some (0, .right, 242) else some (1, .right, 273)
          else
            if a == 0 then some (0, .right, 272) else some (1, .right, 274)
      else
        if q.val < 278 then
          if q.val < 277 then
            if a == 0 then some (0, .right, 219) else some (1, .right, 244)
          else
            if a == 0 then some (0, .right, 261) else some (1, .right, 276)
        else
          if q.val < 279 then
            if a == 0 then some (0, .right, 275) else some (1, .right, 277)
          else
            if a == 0 then some (0, .right, 269) else some (1, .right, 278)
    else
      if q.val < 284 then
        if q.val < 282 then
          if q.val < 281 then
            if a == 0 then some (0, .right, 279) else some (1, .right, 177)
          else
            if a == 0 then some (0, .right, 186) else some (1, .right, 270)
        else
          if q.val < 283 then
            if a == 0 then some (0, .right, 280) else some (1, .right, 281)
          else
            if a == 0 then some (0, .right, 267) else some (1, .right, 282)
      else
        if q.val < 286 then
          if q.val < 285 then
            if a == 0 then some (0, .right, 131) else some (1, .right, 283)
          else
            if a == 0 then some (0, .right, 244) else some (1, .right, 173)
        else
          if q.val < 287 then
            if a == 0 then some (0, .right, 177) else some (1, .right, 251)
          else
            if a == 0 then some (0, .right, 177) else some (1, .right, 258)

def zf361Trans_9 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 304 then
    if q.val < 296 then
      if q.val < 292 then
        if q.val < 290 then
          if q.val < 289 then
            if a == 0 then some (0, .right, 287) else some (1, .right, 262)
          else
            if a == 0 then some (0, .right, 286) else some (1, .right, 288)
        else
          if q.val < 291 then
            if a == 0 then some (0, .right, 250) else some (1, .right, 289)
          else
            if a == 0 then some (0, .right, 290) else some (1, .right, 242)
      else
        if q.val < 294 then
          if q.val < 293 then
            if a == 0 then some (0, .right, 273) else some (1, .right, 291)
          else
            if a == 0 then some (0, .right, 179) else some (1, .right, 251)
        else
          if q.val < 295 then
            if a == 0 then some (0, .right, 293) else some (1, .right, 179)
          else
            if a == 0 then some (0, .right, 244) else some (1, .right, 294)
    else
      if q.val < 300 then
        if q.val < 298 then
          if q.val < 297 then
            if a == 0 then some (0, .right, 295) else some (1, .right, 248)
          else
            if a == 0 then some (0, .right, 179) else some (1, .right, 243)
        else
          if q.val < 299 then
            if a == 0 then some (0, .right, 296) else some (1, .right, 297)
          else
            if a == 0 then some (0, .right, 254) else some (1, .right, 298)
      else
        if q.val < 302 then
          if q.val < 301 then
            if a == 0 then some (0, .right, 292) else some (1, .right, 299)
          else
            if a == 0 then some (0, .right, 285) else some (1, .right, 300)
        else
          if q.val < 303 then
            if a == 0 then some (0, .right, 216) else some (1, .right, 301)
          else
            if a == 0 then some (0, .right, 284) else some (1, .right, 302)
  else
    if q.val < 312 then
      if q.val < 308 then
        if q.val < 306 then
          if q.val < 305 then
            if a == 0 then some (0, .right, 303) else some (1, .right, 163)
          else
            if a == 0 then some (0, .right, 163) else some (1, .right, 195)
        else
          if q.val < 307 then
            if a == 0 then some (0, .right, 304) else some (1, .right, 305)
          else
            if a == 0 then some (0, .right, 306) else some (1, .right, 206)
      else
        if q.val < 310 then
          if q.val < 309 then
            if a == 0 then some (0, .right, 194) else some (1, .right, 305)
          else
            if a == 0 then some (0, .right, 199) else some (1, .right, 173)
        else
          if q.val < 311 then
            if a == 0 then some (0, .right, 179) else some (1, .right, 309)
          else
            if a == 0 then some (0, .right, 308) else some (1, .right, 310)
    else
      if q.val < 316 then
        if q.val < 314 then
          if q.val < 313 then
            if a == 0 then some (0, .right, 159) else some (1, .right, 180)
          else
            if a == 0 then some (0, .right, 312) else some (1, .right, 278)
        else
          if q.val < 315 then
            if a == 0 then some (0, .right, 187) else some (1, .right, 242)
          else
            if a == 0 then some (0, .right, 313) else some (1, .right, 314)
      else
        if q.val < 318 then
          if q.val < 317 then
            if a == 0 then some (0, .right, 311) else some (1, .right, 315)
          else
            if a == 0 then some (0, .right, 307) else some (1, .right, 316)
        else
          if q.val < 319 then
            if a == 0 then some (0, .right, 265) else some (1, .right, 317)
          else
            if a == 0 then some (0, .right, 263) else some (1, .right, 318)

def zf361Trans_10 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 336 then
    if q.val < 328 then
      if q.val < 324 then
        if q.val < 322 then
          if q.val < 321 then
            if a == 0 then some (0, .right, 262) else some (1, .right, 319)
          else
            if a == 0 then some (0, .right, 244) else some (1, .right, 320)
        else
          if q.val < 323 then
            if a == 0 then some (0, .right, 261) else some (1, .right, 321)
          else
            if a == 0 then some (0, .right, 159) else some (1, .right, 193)
      else
        if q.val < 326 then
          if q.val < 325 then
            if a == 0 then some (0, .right, 323) else some (1, .right, 159)
          else
            if a == 0 then some (0, .right, 163) else some (1, .right, 194)
        else
          if q.val < 327 then
            if a == 0 then some (0, .right, 323) else some (1, .right, 325)
          else
            if a == 0 then some (0, .right, 324) else some (1, .right, 326)
    else
      if q.val < 332 then
        if q.val < 330 then
          if q.val < 329 then
            if a == 0 then some (0, .right, 210) else some (1, .right, 327)
          else
            if a == 0 then some (0, .right, 322) else some (1, .right, 328)
        else
          if q.val < 331 then
            if a == 0 then some (0, .right, 164) else some (1, .right, 192)
          else
            if a == 0 then some (0, .right, 160) else some (1, .right, 330)
      else
        if q.val < 334 then
          if q.val < 333 then
            if a == 0 then some (0, .right, 160) else some (1, .right, 159)
          else
            if a == 0 then some (0, .right, 332) else some (1, .right, 177)
        else
          if q.val < 335 then
            if a == 0 then some (0, .right, 333) else some (1, .right, 330)
          else
            if a == 0 then some (0, .right, 310) else some (1, .right, 200)
  else
    if q.val < 344 then
      if q.val < 340 then
        if q.val < 338 then
          if q.val < 337 then
            if a == 0 then some (0, .right, 334) else some (1, .right, 335)
          else
            if a == 0 then some (0, .right, 179) else some (1, .right, 336)
        else
          if q.val < 339 then
            if a == 0 then some (0, .right, 216) else some (1, .right, 200)
          else
            if a == 0 then some (0, .right, 337) else some (1, .right, 338)
      else
        if q.val < 342 then
          if q.val < 341 then
            if a == 0 then some (0, .right, 208) else some (1, .right, 72)
          else
            if a == 0 then some (0, .right, 339) else some (1, .right, 340)
        else
          if q.val < 343 then
            if a == 0 then some (0, .right, 341) else some (1, .right, 273)
          else
            if a == 0 then some (0, .right, 333) else some (1, .right, 342)
    else
      if q.val < 348 then
        if q.val < 346 then
          if q.val < 345 then
            if a == 0 then some (0, .right, 70) else some (1, .right, 247)
          else
            if a == 0 then some (0, .right, 208) else some (1, .right, 344)
        else
          if q.val < 347 then
            if a == 0 then some (0, .right, 223) else some (1, .right, 148)
          else
            if a == 0 then some (0, .right, 345) else some (1, .right, 346)
      else
        if q.val < 350 then
          if q.val < 349 then
            if a == 0 then some (0, .right, 343) else some (1, .right, 347)
          else
            if a == 0 then some (0, .right, 331) else some (1, .right, 348)
        else
          if q.val < 351 then
            if a == 0 then some (0, .right, 329) else some (1, .right, 349)
          else
            if a == 0 then some (0, .right, 260) else some (1, .right, 350)

def zf361Trans_11 (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 356 then
    if q.val < 354 then
      if q.val < 353 then
        if a == 0 then some (0, .right, 259) else some (1, .right, 351)
      else
        if a == 0 then some (0, .right, 240) else some (1, .right, 352)
    else
      if q.val < 355 then
        if a == 0 then some (0, .right, 268) else some (1, .right, 83)
      else
        if a == 0 then some (0, .right, 353) else some (1, .right, 354)
  else
    if q.val < 358 then
      if q.val < 357 then
        if a == 0 then some (0, .right, 218) else some (1, .right, 355)
      else
        if a == 0 then some (0, .right, 238) else some (1, .right, 356)
    else
      if q.val < 359 then
        if a == 0 then some (0, .right, 84) else some (1, .right, 357)
      else
        if q.val < 360 then
          if a == 0 then some (0, .right, 208) else some (1, .right, 88)
        else
          if a == 0 then some (0, .right, 358) else some (1, .right, 359)

def zf361Trans (q : Fin 361) (a : Fin 2) : Option (Fin 2 × Dir × Fin 361) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 32 then
        zf361Trans_0 q a
      else
        if q.val < 64 then
          zf361Trans_1 q a
        else
          zf361Trans_2 q a
    else
      if q.val < 128 then
        zf361Trans_3 q a
      else
        if q.val < 160 then
          zf361Trans_4 q a
        else
          zf361Trans_5 q a
  else
    if q.val < 288 then
      if q.val < 224 then
        zf361Trans_6 q a
      else
        if q.val < 256 then
          zf361Trans_7 q a
        else
          zf361Trans_8 q a
    else
      if q.val < 320 then
        zf361Trans_9 q a
      else
        if q.val < 352 then
          zf361Trans_10 q a
        else
          zf361Trans_11 q a

def zf361 : Machine 361 2 := ⟨zf361Trans⟩

theorem step_mkL_left361 {q q' : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf361 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf361, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right361 {q q' : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf361 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf361, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right361 {q q' : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf361 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf361, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left361 {q q' : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf361 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf361, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none361 {q : Fin 361} {a : Fin 2}
    (h : zf361Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf361 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf361, h, Tape.mk']

theorem nSteps_mkL_left_scan361 {q : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left361 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan361 {q : Fin 361} {a b : Fin 2}
    (h : zf361Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right361 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]

/-! ## 2. Canonical Root Configuration & 9-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg361 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 361 2 :=
  ⟨360, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf361ScanState : ℕ → Fin 361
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

/-- Boolean check that scanning `rev` from `zf361ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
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

theorem zf361Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf361 rev.length ⟨zf361ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf361ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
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
        have htr0 : zf361Trans (zf361ScanState z) 0 = some (0, .left, zf361ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf361 ⟨zf361ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf361ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left361 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf361Trans (zf361ScanState z) 1 = some (1, .left, zf361ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf361 ⟨zf361ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf361ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left361 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf361Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf361 (2 * (8 - z) + 1) ⟨zf361ScanState z, Tape.mkL default R⟩ =
      some ⟨59, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right361 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf361Trans (zf361ScanState z) 0 = some (0, .left, zf361ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf361 ⟨zf361ScanState z, Tape.mkL default R⟩ =
        some ⟨zf361ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left361 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf361 ⟨59, Tape.mk' default (R.cons 0)⟩ =
        some ⟨59, Tape.mk' default R⟩ := by
      rw [step_mk'_right361 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_361 (R : ListBlank (Fin 2)) :
    step zf361 ⟨59, Tape.mk' default (R.cons 1)⟩ =
      some ⟨360, Tape.mk' LB01 R⟩ :=
  step_mk'_right361 (by rfl) default R

theorem scan_reaches_main0_361 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf361 s ⟨zf361ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨360, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf361Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf361Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_361 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState361 : ℕ → Fin 361
  | 0 => 60
  | _ => 61

def continueState361 : ℕ → Fin 361
  | 0 => 62
  | 1 => 63
  | _ => 64

def isLeafState361 (q : Fin 361) : Bool :=
  29 ≤ q.val && q.val ≤ 50

def isLeafInc361 (q : Fin 361) : Bool :=
  q.val % 2 == 0

def leafReg361 (q : Fin 361) : Fin 11 :=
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

inductive WalkRes361 where
  | halt (q : Fin 361) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 361) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 361) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape361 (q : Fin 361) (walked : List (Fin 2)) : List (Fin 2) → WalkRes361
  | [] => .outOfFuel
  | b :: rem =>
    match zf361Trans q b with
    | none => .halt q walked (b :: rem)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rem else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState361 q' then .regLeaf q' (walked ++ [w]) rem
        else walkTape361 q' (walked ++ [w]) rem
      else .outOfFuel

/-! ## 3. Ported Generic-Prefix Register-Machine Gadgets (`break`, `continue`, `sel`, `inc`, `decnz`) -/

section GenericPrefix361

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]
theorem continueState_step0 (k : Fin 2) :
    zf361Trans (continueState361 (k.val + 1)) 0 = some (0, .left, continueState361 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 2) :
    zf361Trans (continueState361 (k.val + 1)) 1 = some (0, .left, continueState361 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk2 : k ≤ 2) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf361 s ⟨continueState361 k, Tape.mkL (ListBlank.append rev L) R⟩ =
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
        have hstep : step zf361
            ⟨continueState361 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState361 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left361 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk2 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf361
            ⟨continueState361 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState361 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left361 htr1 _ _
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
      nSteps zf361 s ⟨continueState361 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg361 pre slot ip' regs) := by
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
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_361 0 (by decide) raw.reverse hok_raw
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s ⟨breakState361 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨62, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf361 ⟨60, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨62, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left361 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'0 : k' = 0 := by omega
        have htr0 : zf361Trans (breakState361 (k' + 1)) 0 = some (0, .left, breakState361 k') := by
          subst hk'0; rfl
        have hstep : step zf361
            ⟨breakState361 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState361 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left361 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf361Trans (breakState361 k) 1 = some (0, .left, breakState361 k) := by
        match k with | 0 | 1 => rfl | _ + 2 => omega
      have hstep : step zf361 ⟨breakState361 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState361 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left361 htr1 _ _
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
      nSteps zf361 s ⟨breakState361 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg361 pre (breakSlot k slot P) ip' regs) := by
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
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_361 0 (by decide) ip'.reverse.tail.reverse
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
    have hbounce := zf361Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_361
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
    nSteps zf361 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf361
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have h2 : step zf361
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan361 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf361
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hz2 : step zf361
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan361 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf361
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨60, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf361
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have h2 : step zf361
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan361 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨61, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf361
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hz2 : step zf361
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan361 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf361
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨61, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf361
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan361 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf361
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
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
  have hs1 : step zf361
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan361 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf361 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf361 (u₀ + 2)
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
      have ha1 := step_mk'_right361 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan361 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right361 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf361 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left361 (by rfl) _ _
  have he0 : step zf361 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left361 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan361 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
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
  have hf0 : step zf361 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right361 (by rfl) _ _
  have he1 : step zf361 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left361 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf393SelRight pre m regs))⟩ =
      some ⟨360, Tape.mk' LB01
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
  have hb0 : step zf361 ⟨60, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨62, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left361 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_361 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf393SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf361
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan361 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf361
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf361 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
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
  have hs1 : step zf361
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan361 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf361 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf361 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right361 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan361 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right361 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf361
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left361 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (@rootCfg361 pre (breakSlot 0 slot walked) (retStack walked)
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right361 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf361 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right361 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan361 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right361 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf361 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right361 (by rfl) L default
    have h2 : step zf361 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left361 (by rfl), default_cons_zero]
    have h3 : step zf361 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left361 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf361
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right361 (by rfl) _ _
    have h2 : step zf361
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right361 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan361 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf361 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left361 (by rfl) _ _
    have h4 : step zf361 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left361 (by rfl) _ _
    have h5 : step zf361
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right361 (by rfl) _ _
    have h6 : step zf361
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right361 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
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
  have hs1 : step zf361
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right361 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan361 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf361
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf361
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right361 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right361 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf361 s_sh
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
  have hscan_v := nSteps_mk'_right_scan361 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf361
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left361 (by rfl) _ _
  have hd1 : step zf361
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left361 (by rfl) _ _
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
    have hg0 : step zf361 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left361 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan361 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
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
    have hg1 : step zf361
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right361 (by rfl) _ _
    have hh1 : step zf361
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right361 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf361 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg361 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg361 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
def regIncStage3_361 : Fin 11 → Fin 361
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
def regDecnzStage3_361 : Fin 11 → Fin 361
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

theorem isLeafState_iff (q : Fin 361) :
    (29 ≤ q.val ∧ q.val ≤ 50) ↔
      (∃ r : Fin 11, q = regIncStage3_361 r) ∨ (∃ r : Fin 11, q = regDecnzStage3_361 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 10) :
    zf361Trans (regIncStage3_361 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_361 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 10) :
    zf361Trans (regDecnzStage3_361 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_361 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 11) :
    zf361Trans (regIncStage3_361 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 11) :
    zf361Trans (regDecnzStage3_361 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf361 j ⟨regIncStage3_361 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_361 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf361Trans (regIncStage3_361 r) 1 =
        some (1, .right, regIncStage3_361 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right361 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf361 j ⟨regDecnzStage3_361 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_361 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf361Trans (regDecnzStage3_361 r) 1 =
        some (1, .right, regDecnzStage3_361 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right361 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf361 ↔ Zf393RegHalts`
-/

theorem leafReg361_inc_spec (q : Fin 361) (hl : isLeafState361 q = true) (hi : isLeafInc361 q = true) :
    q = regIncStage3_361 (leafReg361 q) := by
  revert q hl hi; decide

theorem leafReg361_decnz_spec (q : Fin 361) (hl : isLeafState361 q = true) (hi : isLeafInc361 q = false) :
    q = regDecnzStage3_361 (leafReg361 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 361) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 361 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape361_sound (q : Fin 361) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape361 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf361 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf361 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf361 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf361 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape361]
    rcases htr : zf361Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none361 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left361 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf361 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right361 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState361 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape361 q' (walked ++ [w]) rem' with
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

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 360`):
runs all `(11 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 11 - r.val`) followed by
`1.inc`, landing at `@rootCfg361 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape361 360 [] walked = .regLeaf (regIncStage3_361 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf361 s
        ⟨360, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg361 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf361 sw
        ⟨360, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_361 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape361_sound 360 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf361 s
        ⟨360, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (@rootCfg361 pre (breakSlot 0 slot walked) (retStack walked)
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
      have hs10 : step zf361
          ⟨regIncStage3_361 10, Tape.mk'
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
        have h := step_mk'_right361 (q := regIncStage3_361 10) (q' := 13) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf361Trans (regIncStage3_361 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf361
          ⟨regIncStage3_361 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right361 htr0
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

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 360`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape361 360 [] walked = .regLeaf (regDecnzStage3_361 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf361 s
        ⟨360, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg361 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg361 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf361 sw
        ⟨360, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_361 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape361_sound 360 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf361 s
        ⟨360, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg361 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg361 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
      have hs10 : step zf361
          ⟨regDecnzStage3_361 10, Tape.mk'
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
        have h := step_mk'_right361 (q := regDecnzStage3_361 10) (q' := 5) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf361Trans (regDecnzStage3_361 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf361
          ⟨regDecnzStage3_361 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right361 htr0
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



/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 56`), `zf361RegStep`, and `slot 20 -> 56` -/

def staysInDag361 : Fin 361 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf361Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState361 q') && staysInDag361 q' xs
    | _ => false

theorem staysInDag361_prefix (q : Fin 361) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag361 q w = true) :
    staysInDag361 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag361] at hw ⊢
      rcases htr : zf361Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape361_staysInDag (q : Fin 361) (walked p rest : List (Fin 2))
    (hp : staysInDag361 q p = true) :
    ∃ q', walkTape361 q walked (p ++ rest) = walkTape361 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag361] at hp
    rcases htr : zf361Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape361, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape361_zeros_tail (q : Fin 361) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape361 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape361]
    rcases zf361Trans q 0 with _ | ⟨w, d, q'⟩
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
          by_cases hleaf : isLeafState361 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape361_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag361 360 ip.dropLast = true) :
    match walkTape361 360 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape361_zeros_tail 360 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape361 360 [] (ip ++ List.replicate n 0) =
        walkTape361 360 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape361_staysInDag 360 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape361]
    rcases zf361Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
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
          by_cases hleaf : isLeafState361 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape361_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed361 : WalkRes361 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (11 - (leafReg361 q).val) + 3
  | .outOfFuel => 1000

def trailZeros361 : List (Fin 2) → ℕ
  | [] => 0
  | b :: xs => if b == 0 then trailZeros361 xs + 1 else 0

theorem scanZerosOk8_cons_rev (z : ℕ) (xs : List (Fin 2))
    (hok : scanZerosOk8 0 (xs ++ [1]) = true)
    (hz : ∀ k, k ≤ trailZeros361 xs → k + z ≤ 8) :
    scanZerosOk8 z (xs ++ [1]) = true := by
  induction xs generalizing z with
  | nil => simp [scanZerosOk8]
  | cons a rest ih =>
    rcases fin2_cases a with rfl | rfl
    · have htz : trailZeros361 (0 :: rest) = trailZeros361 rest + 1 := rfl
      have hz8 : ¬ (8 ≤ z) := by have := hz 1 (by rw [htz]; omega); omega
      simp only [List.cons_append, scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte, hz8]
      exact ih (z + 1) (scanZerosOk8_tail hok) (fun k hk => by
        have := hz (k + 1) (by rw [htz]; omega); omega)
    · exact hok

theorem scanZerosOk8_snoc_bit (walked : List (Fin 2)) (w : Fin 2)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (htz : (if w = 0 then trailZeros361 walked.reverse + 1 else 0) ≤ 8) :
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

def dagSafe361 : ℕ → Fin 361 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf361Trans q b with
      | none => depth + 1 ≤ 56
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 56 &&
        ((60 ≤ q'.val && q'.val ≤ 61) || (62 ≤ q'.val && q'.val ≤ 64 && q'.val - 62 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState361 q' then
          depth + 1 + (11 - (leafReg361 q').val) + 3 ≤ 56
        else
          dagSafe361 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

set_option maxHeartbeats 0 in
-- Exhaustive static DAG safety check across all paths from main().0.
theorem dagSafe361_root : dagSafe361 68 360 0 0 0 = true := by
  decide

theorem dagSafe361_sound (fuel : ℕ) (q : Fin 361) (walked rest : List (Fin 2))
    (hsafe : dagSafe361 fuel q walked.length (trailZeros361 walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape361 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 56 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape361 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape361 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 56 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag361 q suf = true) ∧
      ((60 ≤ q'.val ∧ q'.val ≤ 61) ∨ (62 ≤ q'.val ∧ q'.val ≤ 64 ∧ q'.val - 62 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape361 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape361 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState361 q' = true ∧
      w_l.length + (11 - (leafReg361 q').val) + 3 ≤ 56 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag361 q suf.dropLast = true ∧
        walkTape361 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape361 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape361 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe361] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe361, Bool.and_eq_true] at hsafe
      have hb : (match zf361Trans q b with
        | none => walked.length + 1 ≤ 56
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 56 &&
          ((60 ≤ q'.val && q'.val ≤ 61) || (62 ≤ q'.val && q'.val ≤ 64 && q'.val - 62 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros361 walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState361 q' then
            walked.length + 1 + (11 - (leafReg361 q').val) + 3 ≤ 56
          else
            dagSafe361 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape361]
      rcases htr : zf361Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape361, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape361, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape361, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape361, htr]⟩
        | right =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨hwb, hnz, hrest⟩ := hb
          subst hwb
          simp only [BEq.rfl, ↓reduceIte]
          have hok' : scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true :=
            scanZerosOk8_snoc_bit walked w hok hnz
          have hlen' : (walked ++ [w]).length = walked.length + 1 := by simp
          have htz' : trailZeros361 (walked ++ [w]).reverse =
              if w = 0 then trailZeros361 walked.reverse + 1 else 0 := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            rcases fin2_cases w with rfl | rfl <;> rfl
          have hcnt' : (walked ++ [w]).count 1 =
              if w = 1 then walked.count 1 + 1 else walked.count 1 := by
            rw [List.count_append]
            rcases fin2_cases w with rfl | rfl
            · exact Nat.add_zero _
            · rfl
          by_cases hleaf : isLeafState361 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape361, htr, hleaf]⟩,
              fun ext => by simp [walkTape361, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape361, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape361 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape361, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape361_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape361, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag361, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape361, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape361, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape361] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag361, htr, hleaf, hsuf_st], by
                  simp [walkTape361, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape361, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape361, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf361RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape361 360 [] (c.ip ++ List.replicate 68 0) with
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
    let r := (leafReg361 q').val
    let v := c.regs.getD r 0
    if isLeafInc361 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf361RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf361RegStep c).bind (zf361RegNSteps n)

def Zf361RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf361RegNSteps n c₀ = some c ∧ zf361RegStep c = none

def Zf361RegHalts : Prop :=
  Zf361RegHaltsFrom zf393RegInit

theorem zf361RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf361RegNSteps n c₀ = some c) (h2 : zf361RegStep c = some c') :
    zf361RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf361RegNSteps, h2]
  | succ m ih =>
    simp only [zf361RegNSteps] at h1 ⊢
    rcases hst : zf361RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf361RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf361RegNSteps (m + n) c₀ = (zf361RegNSteps m c₀).bind (zf361RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf361RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf361RegNSteps]
    rcases zf361RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot361 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape361 360 [] (c.ip ++ List.replicate 68 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => breakSlot 0 slot w
    | 61 => breakSlot 1 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg361 q').val
    let v := c.regs.getD r 0
    if isLeafInc361 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk361 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed361 (walkTape361 360 [] (ip ++ List.replicate 68 0)) ≤ slot

theorem stepSlotOk361_of_ge_56 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 56) (hsl : 56 ≤ slot) :
    stepSlotOk361 ip slot = true := by
  have hs := dagSafe361_sound 68 360 [] (ip ++ List.replicate 68 0) dagSafe361_root rfl (by simp)
  unfold stepSlotOk361
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape361 360 [] (ip ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed361]; omega
  · rw [hwalk] at hs; simp only [walkNeed361]; omega
  · rw [hwalk] at hs; simp only [walkNeed361]; omega
  · rw [hwalk] at hs; exact False.elim hs

theorem tm_simulates_zf361RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 11) (hdag_in : staysInDag361 360 c.ip.dropLast = true)
    (hok_sl : stepSlotOk361 c.ip slot = true) :
    match zf361RegStep c with
    | none =>
      ∃ s ch, nSteps zf361 s (@rootCfg361 pre slot c.ip c.regs) = some ch ∧ step zf361 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 11 ∧ c'.ip.length ≤ 56 ∧
        staysInDag361 360 c'.ip.dropLast = true ∧ slot ≤ nextSlot361 c slot ∧
        nSteps zf361 s (@rootCfg361 pre slot c.ip c.regs) =
          some (@rootCfg361 pre (nextSlot361 c slot) c'.ip c'.regs) := by
  have hs := dagSafe361_sound 68 360 [] (c.ip ++ List.replicate 68 0) dagSafe361_root rfl (by simp)
  unfold stepSlotOk361 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf361RegStep nextSlot361
  rcases hwalk : walkTape361 360 [] (c.ip ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed361] at hneed_sl
    have hmatch : ∃ r_s, walkTape361 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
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
    have hws := walkTape361_sound 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg361 pre slot c.ip c.regs =
        treeWalkCfg 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg361, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_lepad, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed361] at hneed_sl
    have hmatch : ∃ r_s, walkTape361 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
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
    have hzt := walkTape361_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape361_sound 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg361 pre slot c.ip c.regs =
        treeWalkCfg 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg361, treeWalkCfg, ListBlank.append_assoc]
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
        have hq_eq : q' = breakState361 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag361_prefix 360 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag361_prefix 360 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState361 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag361_prefix 360 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag361_prefix 360 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · have hmatch_q : q'.val = 62 ∨ q'.val = 63 ∨ q'.val = 64 :=
        if h0 : q'.val = 62 then Or.inl h0
        else if h1 : q'.val = 63 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 64 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState361 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag361_prefix 360 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState361 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag361_prefix 360 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState361 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag361_prefix 360 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, hw_need, hw_lepad, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed361] at hneed_sl
    have hmatch : ∃ r_s, walkTape361 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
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
    have hzt := walkTape361_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape361_sound 360 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg361 pre slot c.ip c.regs =
        ⟨360, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg361; rw [hcat]
    have hlt_r : (leafReg361 q').val < c.regs.length := hregs.symm ▸ (leafReg361 q').isLt
    have hgetD : c.regs.getD (leafReg361 q').val 0 = c.regs[(leafReg361 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg361 q').val hlt_r]
    have hw_l_le : w_l.length ≤ 56 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hw_need)
    have hip0_len : (retStack w_l).length ≤ 56 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
    have hdag0 : staysInDag361 360 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag361_prefix 360 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc361 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg361_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg361 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg361_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg361 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg361 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 56 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
        have hdag1 : staysInDag361 360 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag361_prefix 360 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

def simStepWithSlot361 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk361 st.1.ip st.2 then
    match zf361RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot361 st.1 st.2)
  else none

def simNWithSlot361 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot361 st).bind (simNWithSlot361 n)

def ip61 : List (Fin 2) := [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1]
def regs61 : List ℕ := [0, 0, 6, 0, 0, 0, 0, 2, 0, 1, 0]
def cfg61 : Zf393RegCfg := ⟨ip61, regs61⟩

set_option maxHeartbeats 0 in
-- Concrete 61-step register simulation verifying slot growth from 20 to 56.
theorem sim61_reaches_56 :
    simNWithSlot361 61 (zf393RegInit, 20) = some (cfg61, 56) := by
  decide

theorem simNWithSlot361_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 56)
    (hdag : staysInDag361 360 c₀.ip.dropLast = true)
    (hsim : simNWithSlot361 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf361RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 11 ∧ c₁.ip.length ≤ 56 ∧
    staysInDag361 360 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf361 s (@rootCfg361 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg361 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot361, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot361, simStepWithSlot361] at hsim
    by_cases hok : stepSlotOk361 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf361RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf361RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot361 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf361RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot56_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 56)
    (hdag0 : staysInDag361 360 c₀.ip.dropLast = true) (hsl0 : 56 ≤ sl₀) :
    (eval (step zf361) (@rootCfg361 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf361RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf361RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 56 ≤ sl ∧
        c.regs.length = 11 ∧ c.ip.length ≤ 56 ∧ staysInDag361 360 c.ip.dropLast = true ∧
        zf361RegNSteps n c₀ = some c ∧
        nSteps zf361 s (@rootCfg361 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg361 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ m ih =>
        rcases ih with h | ⟨sl, s, c, hms, hsl, hregs, hip, hdag, hnm, htm⟩
        · exact Or.inl h
        · have hok := stepSlotOk361_of_ge_56 c.ip sl hip hsl
          have hstep := tm_simulates_zf361RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf361RegStep c with _ | c'
          · exact Or.inl ⟨m, c, hnm, hst⟩
          · rw [hst] at hstep
            obtain ⟨ds, hds, hregs', hip', hdag', hsl', hds_tm⟩ := hstep
            exact Or.inr ⟨nextSlot361 c sl, s + ds, c', by omega, le_trans hsl hsl',
              hregs', hip', hdag', zf361RegNSteps_snoc m c₀ c c' hnm hst,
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
    have hreach : ∀ k : ℕ, ∀ ck, zf361RegNSteps k c₀ = some ck →
        ∃ sl s, 56 ≤ sl ∧ ck.regs.length = 11 ∧ ck.ip.length ≤ 56 ∧
          staysInDag361 360 ck.ip.dropLast = true ∧
          nSteps zf361 s (@rootCfg361 pre sl₀ c₀.ip c₀.regs) =
            some (@rootCfg361 pre sl ck.ip ck.regs) := by
      intro k
      induction k with
      | zero =>
        intro ck h0; obtain rfl := Option.some.inj h0
        exact ⟨sl₀, 0, hsl0, hregs0, hip0, hdag0, rfl⟩
      | succ m ih =>
        intro ck hmk
        have hstep_dec : ∃ cm, zf361RegNSteps m c₀ = some cm ∧ zf361RegStep cm = some ck := by
          rw [show m + 1 = m + 1 from rfl, zf361RegNSteps_add] at hmk
          rcases hm : zf361RegNSteps m c₀ with _ | cm
          · rw [hm] at hmk; cases hmk
          · rw [hm, Option.bind_some] at hmk
            simp only [zf361RegNSteps] at hmk
            rcases hst : zf361RegStep cm with _ | c'
            · rw [hst] at hmk; cases hmk
            · rw [hst, Option.bind_some] at hmk
              exact ⟨cm, rfl, by rw [hst, Option.some.inj hmk]⟩
        obtain ⟨cm, hm, hst⟩ := hstep_dec
        obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := ih cm hm
        have hok := stepSlotOk361_of_ge_56 cm.ip sl hip hsl
        have hsim := tm_simulates_zf361RegStep_of_slot (pre := pre) hregs hdag hok
        rw [hst] at hsim
        obtain ⟨ds, _, hregs', hip', hdag', hsl', hds_tm⟩ := hsim
        exact ⟨nextSlot361 cm sl, s + ds, le_trans hsl hsl', hregs', hip', hdag',
          nSteps_bind_eq htm hds_tm⟩
    obtain ⟨sl, s₁, hsl, hregs, hip, hdag, htm₁⟩ := hreach n cf hnf
    have hok := stepSlotOk361_of_ge_56 cf.ip sl hip hsl
    have hsim := tm_simulates_zf361RegStep_of_slot (pre := pre) hregs hdag hok
    rw [hnone] at hsim
    obtain ⟨s₂, ch, hs₂, hhalt⟩ := hsim
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq htm₁ hs₂, hhalt⟩

theorem zf361RegHaltsFrom_shift {n : ℕ} {c₀ c₁ : Zf393RegCfg}
    (hn : zf361RegNSteps n c₀ = some c₁) :
    Zf361RegHaltsFrom c₀ ↔ Zf361RegHaltsFrom c₁ := by
  constructor
  · rintro ⟨m, cf, hm, hnone⟩
    by_cases hle : n ≤ m
    · have hsplit : m = n + (m - n) := by omega
      rw [hsplit, zf361RegNSteps_add, hn, Option.bind_some] at hm
      exact ⟨m - n, cf, hm, hnone⟩
    · exfalso
      have hsplit : n = m + (n - m) := by omega
      rw [hsplit, zf361RegNSteps_add, hm, Option.bind_some] at hn
      obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
      rw [hk, zf361RegNSteps, hnone, Option.bind_none] at hn
      cases hn
  · rintro ⟨m, cf, hm, hnone⟩
    exact ⟨n + m, cf, by rw [zf361RegNSteps_add, hn, Option.bind_some, hm], hnone⟩

theorem zf361_halts_from_root20_iff_zf361RegHalts :
    (eval (step zf361) ⟨360, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf361RegHalts := by
  have hroot0 : ⟨360, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩ =
      @rootCfg361 pre 20 zf393RegInit.ip zf393RegInit.regs := by
    simp [ConjectureMachines.ZfRootEntry.rootTape, Zf393.Layer1.rootCfg, rootCfg361,
      zf393RegInit, regsTape]
  rw [hroot0]
  obtain ⟨hreg42, hregs61, hip61, hdag61, s42, htm61⟩ :=
    simNWithSlot361_sound (pre := pre) 61 zf393RegInit cfg61 20 56
      rfl (by decide) rfl sim61_reaches_56
  rw [nSteps_eval_dom htm61, halts_from_slot56_iff hregs61 hip61 hdag61 (le_refl 56),
    ← zf361RegHaltsFrom_shift hreg42]
  rfl

end GenericPrefix361

/-! ## 5. Logical 11-Register Machine & Equivalence with `Zf393MainHalts` (`Zf393RegHalts`) -/

def logLeafReg361 (q : Fin 361) : ℕ :=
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

theorem ten_sub_leafReg361_eq_logLeafReg361 (q : Fin 361) :
    10 - (leafReg361 q).val = logLeafReg361 q := by
  revert q; decide

def evalStack361 (ip : List (Fin 2)) : StackInstr :=
  match walkTape361 360 [] (ip ++ List.replicate 68 0) with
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
    if isLeafInc361 q' then
      .inc (logLeafReg361 q') (retStack walked)
    else
      .decnz (logLeafReg361 q') (retStack walked) (popBreakRev 1 walked.reverse).reverse

def zf361LogStep (c : ZfLogCfg) : Option ZfLogCfg :=
  match evalStack361 c.stack with
  | .halt => none
  | .jump s' => some ⟨s', c.regs⟩
  | .inc r s_succ => some ⟨s_succ, c.regs.set r (c.regs.getD r 0 + 1)⟩
  | .decnz r s_succ s_fail =>
    let v := c.regs.getD r 0
    if v == 0 then some ⟨s_fail, c.regs⟩
    else some ⟨s_succ, c.regs.set r (v - 1)⟩

def zf361LogNSteps : ℕ → ZfLogCfg → Option ZfLogCfg
  | 0, c => some c
  | n + 1, c => (zf361LogStep c).bind (zf361LogNSteps n)

def Zf361LogHalts : Prop :=
  ∃ n c, zf361LogNSteps n zfLogInit = some c ∧ zf361LogStep c = none

theorem zf361LogNSteps_zero (c : ZfLogCfg) : zf361LogNSteps 0 c = some c := rfl
theorem zf361LogNSteps_succ (n : ℕ) (c : ZfLogCfg) :
    zf361LogNSteps (n + 1) c = (zf361LogStep c).bind (zf361LogNSteps n) := rfl
theorem zf361LogStep_one {c c' : ZfLogCfg} (h : zf361LogStep c = some c') :
    zf361LogNSteps 1 c = some c' := by simp [zf361LogNSteps, h]
theorem step_zf361LogNSteps {n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf361LogStep c₁ = some c₂) (h2 : zf361LogNSteps n c₂ = some c₃) :
    zf361LogNSteps (n + 1) c₁ = some c₃ := by simp [zf361LogNSteps, h1, h2]
theorem zf361LogNSteps_add (m n : ℕ) (c : ZfLogCfg) :
    zf361LogNSteps (m + n) c = (zf361LogNSteps m c).bind (zf361LogNSteps n) := by
  induction m generalizing c with
  | zero => simp [zf361LogNSteps]
  | succ m ih =>
    rw [Nat.succ_add, zf361LogNSteps_succ, zf361LogNSteps_succ]
    cases zf361LogStep c with
    | none => rfl
    | some c' => exact ih c'
theorem zf361LogNSteps_bind_eq {m n : ℕ} {c₁ c₂ c₃ : ZfLogCfg}
    (h1 : zf361LogNSteps m c₁ = some c₂) (h2 : zf361LogNSteps n c₂ = some c₃) :
    zf361LogNSteps (m + n) c₁ = some c₃ := by rw [zf361LogNSteps_add, h1, Option.bind_some, h2]
theorem zf361LogNSteps_of_halt {c : ZfLogCfg} (h : zf361LogStep c = none) {k : ℕ} (hk : 1 ≤ k) :
    zf361LogNSteps k c = none := by
  cases k with
  | zero => omega
  | succ k => simp [zf361LogNSteps_succ, h]

theorem zf361RegStep_eq_zf361LogStep (ip : List (Fin 2)) {regs : List ℕ}
    (hlen : regs.length = 11) :
    zf361RegStep ⟨ip, regs.reverse⟩ =
      (zf361LogStep ⟨ip, regs⟩).map (fun c' => ⟨c'.stack, c'.regs.reverse⟩) := by
  unfold zf361RegStep zf361LogStep evalStack361
  generalize walkTape361 360 [] (ip ++ List.replicate 68 0) = out
  cases out with
  | halt _ _ _ => rfl
  | outOfFuel => rfl
  | jumpLeft q' walked _ =>
    dsimp only
    split <;> simp [Option.map]
  | regLeaf q' walked _ =>
    dsimp only
    obtain ⟨hget, hset⟩ := rev11_getD_set hlen (leafReg361 q')
    rw [ten_sub_leafReg361_eq_logLeafReg361 q'] at hget hset
    rcases isLeafInc361 q' with _ | _
    · rw [hget]
      by_cases hz : regs.getD (logLeafReg361 q') 0 = 0
      · simp only [Bool.false_eq_true, ↓reduceIte, hz, BEq.rfl, Option.map]
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, Option.map, hset]
    · simp only [↓reduceIte, Option.map, hget, hset]

theorem zf361LogStep_length {c c' : ZfLogCfg} (hlen : c.regs.length = 11)
    (hs : zf361LogStep c = some c') : c'.regs.length = 11 := by
  unfold zf361LogStep at hs
  rcases h : evalStack361 c.stack with _ | s' | ⟨r, s_succ⟩ | ⟨r, s_succ, s_fail⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; injection hs with h'; rw [← h']; exact hlen
  · rw [h] at hs; injection hs with h'; rw [← h']; simp [hlen]
  · rw [h] at hs
    dsimp only at hs
    rcases hz : (c.regs.getD r 0 == 0) with _ | _
    · rw [hz] at hs; injection hs with h'; rw [← h']; simp [hlen]
    · rw [hz] at hs; injection hs with h'; rw [← h']; exact hlen

theorem zf361RegHalts_iff_zf361LogHalts :
    Zf361RegHalts ↔ Zf361LogHalts := by
  have hinit : zf393RegInit = ⟨zfLogInit.stack, zfLogInit.regs.reverse⟩ := rfl
  constructor
  · rintro ⟨n, ch, hn, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 11 →
        zf361RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ch →
        ∃ chL, zf361LogNSteps m cL = some chL ∧ chL.regs.length = 11 ∧
          ch = ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; exact ⟨cL, rfl, hlen, hm'.symm⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf361RegNSteps, zf361RegStep_eq_zf361LogStep cL.stack hlen] at hm
        rcases hs : zf361LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs] at hm
          rw [zf361LogNSteps_succ, hs, Option.bind_some]
          exact ih cL' (zf361LogStep_length hlen hs) hm
    obtain ⟨chL, hnL, hlenL, rfl⟩ := aux n zfLogInit rfl (by rwa [← hinit])
    rw [zf361RegStep_eq_zf361LogStep chL.stack hlenL] at hnone
    rcases hs : zf361LogStep chL with _ | _
    · exact ⟨n, chL, hnL, hs⟩
    · rw [hs] at hnone; cases hnone
  · rintro ⟨n, chL, hnL, hnone⟩
    have aux : ∀ m (cL : ZfLogCfg), cL.regs.length = 11 →
        zf361LogNSteps m cL = some chL →
        chL.regs.length = 11 ∧
          zf361RegNSteps m ⟨cL.stack, cL.regs.reverse⟩ = some ⟨chL.stack, chL.regs.reverse⟩ := by
      intro m
      induction m with
      | zero =>
        intro cL hlen hm; injection hm with hm'; subst hm'; exact ⟨hlen, rfl⟩
      | succ m ih =>
        intro cL hlen hm
        simp only [zf361LogNSteps] at hm
        rcases hs : zf361LogStep cL with _ | cL'
        · rw [hs] at hm; cases hm
        · rw [hs, Option.bind_some] at hm
          simp only [zf361RegNSteps, zf361RegStep_eq_zf361LogStep cL.stack hlen, hs]
          exact ih cL' (zf361LogStep_length hlen hs) hm
    obtain ⟨hlenL, hn⟩ := aux n zfLogInit rfl hnL
    refine ⟨n, ⟨chL.stack, chL.regs.reverse⟩, by rwa [hinit], ?_⟩
    rw [zf361RegStep_eq_zf361LogStep chL.stack hlenL, hnone]
    rfl

/-! ### 5.1 Call-Tree Walking (`walkReach361`) & `SubEval361` Combinators -/

def walkReach361 (q : Fin 361) : List (Fin 2) → Option (Fin 361)
  | [] => some q
  | b :: bs =>
    if 65 ≤ q.val then
      match zf361Trans q b with
      | some (w, .right, q') =>
        if w == b then walkReach361 q' bs else none
      | _ => none
    else none

theorem walkReach361_append (q : Fin 361) (P Q : List (Fin 2)) :
    walkReach361 q (P ++ Q) = (walkReach361 q P).bind (fun q' => walkReach361 q' Q) := by
  induction P generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, walkReach361]
    split
    · rcases htr : zf361Trans q b with _ | ⟨w, d, q1⟩
      · rfl
      · cases d with
        | left => rfl
        | right =>
          dsimp only
          split
          · exact ih q1
          · rfl
    · rfl

theorem walkReach361_snoc {q q_mid q_end : Fin 361} {P : List (Fin 2)} {b : Fin 2}
    (hP : walkReach361 q P = some q_mid) (hmid : 65 ≤ q_mid.val)
    (htr : zf361Trans q_mid b = some (b, .right, q_end)) :
    walkReach361 q (P ++ [b]) = some q_end := by
  rw [walkReach361_append, hP, Option.bind_some]
  simp [walkReach361, hmid, htr]

theorem walkTape361_of_walkReach361 {q q' : Fin 361} {P : List (Fin 2)}
    (h : walkReach361 q P = some q') (hq : 65 ≤ q.val) (walked rest : List (Fin 2)) :
    if isLeafState361 q' then
      walkTape361 q walked (P ++ rest) = .regLeaf q' (walked ++ P) rest
    else
      walkTape361 q walked (P ++ rest) = walkTape361 q' (walked ++ P) rest := by
  induction P generalizing q walked with
  | nil =>
    simp only [walkReach361, Option.some.injEq] at h; subst h
    have hnot : isLeafState361 q = false := by
      unfold isLeafState361; simp; omega
    simp [hnot]
  | cons b bs ih =>
    simp only [walkReach361, hq, ↓reduceIte] at h
    rcases htr : zf361Trans q b with _ | ⟨w, d, q1⟩
    · rw [htr] at h; cases h
    · rw [htr] at h
      cases d with
      | left => cases h
      | right =>
        dsimp only at h
        split at h
        · rename_i hwb
          have hwb' : w = b := beq_iff_eq.mp hwb; subst hwb'
          by_cases hleaf1 : isLeafState361 q1 = true
          · have hlt65 : ¬ (65 ≤ q1.val) := by
              unfold isLeafState361 at hleaf1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf1; omega
            cases bs with
            | nil =>
              simp only [walkReach361, Option.some.injEq] at h; subst h
              simp [walkTape361, htr, hleaf1]
            | cons _ _ => simp [walkReach361, hlt65] at h
          · simp only [Bool.not_eq_true] at hleaf1
            by_cases h65_1 : 65 ≤ q1.val
            · have hih := ih h h65_1 (walked ++ [w])
              have hstep : walkTape361 q walked (w :: bs ++ rest) =
                  walkTape361 q1 (walked ++ [w]) (bs ++ rest) := by
                simp [walkTape361, htr, hleaf1]
              rw [hstep]
              simpa [List.append_assoc] using hih
            · cases bs with
              | nil =>
                simp only [walkReach361, Option.some.injEq] at h; subst h
                simp [walkTape361, htr, hleaf1]
              | cons _ _ => simp [walkReach361, h65_1] at h
        · cases h

theorem evalStack361_trimZeros (P : List (Fin 2)) :
    evalStack361 (trimZeros P) = evalStack361 P := by
  have hk := eq_trimZeros_append_replicate P
  set k := P.length - (trimZeros P).length
  have hs := dagSafe361_sound 68 360 [] (trimZeros P ++ List.replicate 68 0)
    dagSafe361_root rfl (by simp)
  have hcat : P ++ List.replicate 68 0 =
      (trimZeros P ++ List.replicate 68 0) ++ List.replicate k 0 := by
    conv_lhs => rw [hk]
    rw [List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.replicate_add,
      Nat.add_comm]
  unfold evalStack361
  rw [hcat]
  rcases hout : walkTape361 360 [] (trimZeros P ++ List.replicate 68 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hout] at hs; rw [hs.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; rw [hs.2.2.2.2.2.1]
  · rw [hout] at hs; exact False.elim hs

theorem evalStack361_leaf_inc {P : List (Fin 2)} {q : Fin 361}
    (hP : walkReach361 360 P = some q)
    (hleaf : isLeafState361 q = true) (hinc : isLeafInc361 q = true) :
    evalStack361 P = .inc (logLeafReg361 q) (retStack P) := by
  have hw := walkTape361_of_walkReach361 hP (by decide) [] (List.replicate 68 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  unfold evalStack361
  rw [hw]
  simp [hinc]

theorem evalStack361_leaf0 {P : List (Fin 2)} {q q' : Fin 361}
    (hP : walkReach361 360 P = some q) (hq : 65 ≤ q.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q'))
    (hleaf : isLeafState361 q' = true) :
    evalStack361 P =
      if isLeafInc361 q' then .inc (logLeafReg361 q') (P ++ [1])
      else .decnz (logLeafReg361 q') (P ++ [1]) (retStack P) := by
  have hP0 : walkReach361 360 (P ++ [0]) = some q' := walkReach361_snoc hP hq htr0
  have hw := walkTape361_of_walkReach361 hP0 (by decide) [] (List.replicate (68 - 1) 0)
  simp only [hleaf, ↓reduceIte, List.nil_append] at hw
  have hcat : P ++ List.replicate 68 0 = (P ++ [0]) ++ List.replicate (68 - 1) 0 := by
    rw [List.append_assoc]; rfl
  unfold evalStack361
  rw [hcat, hw]
  dsimp only
  rw [retStack_append_zero]
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [hbrk]

theorem evalStack361_leaf1_inc {P : List (Fin 2)} {q q' : Fin 361}
    (hP : walkReach361 360 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf361Trans q 1 = some (1, .right, q'))
    (hleaf : isLeafState361 q' = true) (hinc : isLeafInc361 q' = true) :
    evalStack361 (P ++ [1]) = .inc (logLeafReg361 q') (retStack P) := by
  have hP1 : walkReach361 360 (P ++ [1]) = some q' := walkReach361_snoc hP hq htr1
  rw [evalStack361_leaf_inc hP1 hleaf hinc, retStack_append_one]

theorem evalStack361_break1 {P : List (Fin 2)} {q : Fin 361} {k : ℕ} (hk : k ≤ 1)
    (hP : walkReach361 360 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf361Trans q 1 = some (0, .left, breakState361 k)) :
    evalStack361 (P ++ [1]) = .jump (popBreakRev k P.reverse).reverse := by
  have hnot : isLeafState361 q = false := by unfold isLeafState361; simp; omega
  have hw := walkTape361_of_walkReach361 hP (by decide) [] (1 :: List.replicate 68 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack361
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape361, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem evalStack361_continue1 {P : List (Fin 2)} {q : Fin 361} {k : ℕ} (hk : k ≤ 2)
    (hP : walkReach361 360 P = some q) (hq : 65 ≤ q.val)
    (htr1 : zf361Trans q 1 = some (0, .left, continueState361 k)) :
    evalStack361 (P ++ [1]) = .jump (popContinueRev k P.reverse).reverse := by
  have hnot : isLeafState361 q = false := by unfold isLeafState361; simp; omega
  have hw := walkTape361_of_walkReach361 hP (by decide) [] (1 :: List.replicate 68 0)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
  unfold evalStack361
  rw [List.append_assoc, List.singleton_append, hw]
  simp only [walkTape361, htr1, BEq.rfl, ↓reduceIte]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem zf361LogStep_of_jump {s s' : List (Fin 2)} {regs : List ℕ}
    (h : evalStack361 s = .jump s') : zf361LogStep ⟨s, regs⟩ = some ⟨s', regs⟩ := by
  unfold zf361LogStep; dsimp only; rw [h]

theorem zf361LogStep_of_inc {s s' : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack361 s = .inc r s') :
    zf361LogStep ⟨s, regs⟩ = some ⟨s', regs.set r (regs.getD r 0 + 1)⟩ := by
  unfold zf361LogStep; dsimp only; rw [h]

theorem zf361LogStep_of_decnz_zero {s s_succ s_fail : List (Fin 2)} {r : ℕ} {regs : List ℕ}
    (h : evalStack361 s = .decnz r s_succ s_fail) (hz : regs.getD r 0 = 0) :
    zf361LogStep ⟨s, regs⟩ = some ⟨s_fail, regs⟩ := by
  unfold zf361LogStep; dsimp only; rw [h]; dsimp only; rw [hz]; rfl

theorem zf361LogStep_of_decnz_succ {s s_succ s_fail : List (Fin 2)} {r v : ℕ} {regs : List ℕ}
    (h : evalStack361 s = .decnz r s_succ s_fail) (hv : regs.getD r 0 = v + 1) :
    zf361LogStep ⟨s, regs⟩ = some ⟨s_succ, regs.set r v⟩ := by
  unfold zf361LogStep; dsimp only; rw [h]; dsimp only; rw [hv]; rfl

def SubEval361 (q : Fin 361) (f : List ℕ → List ℕ) : Prop :=
  ∀ (P : List (Fin 2)),
    walkReach361 360 P = some q →
    ∀ (regs : List ℕ), regs.length = 11 →
      ∃ steps ≥ 1, zf361LogNSteps steps ⟨trimZeros P, regs⟩ = some ⟨retStack P, f regs⟩ ∧
        (f regs).length = 11

theorem SubEval361.congr {q : Fin 361} {f g : List ℕ → List ℕ}
    (hf : SubEval361 q f) (heq : ∀ regs, regs.length = 11 → f regs = g regs) :
    SubEval361 q g := by
  intro P hP regs hlen
  obtain ⟨steps, hsteps, heval, hlen'⟩ := hf P hP regs hlen
  rw [heq regs hlen] at heval hlen'
  exact ⟨steps, hsteps, heval, hlen'⟩

theorem subEval361_leaf_inc {q : Fin 361}
    (hleaf : isLeafState361 q = true) (hinc : isLeafInc361 q = true) :
    SubEval361 q (fun regs => regs.set (logLeafReg361 q) (regs.getD (logLeafReg361 q) 0 + 1)) := by
  intro P hP regs hlen
  have hev : evalStack361 (trimZeros P) = .inc (logLeafReg361 q) (retStack P) := by
    rw [evalStack361_trimZeros, evalStack361_leaf_inc hP hleaf hinc]
  exact ⟨1, le_refl 1, zf361LogStep_one (zf361LogStep_of_inc hev), by simp [hlen]⟩

theorem subEval361_seq {q q₀ q₁ : Fin 361} {f₀ f₁ : List ℕ → List ℕ}
    (hq : 65 ≤ q.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q₀))
    (htr1 : zf361Trans q 1 = some (1, .right, q₁))
    (h₀ : SubEval361 q₀ f₀) (h₁ : SubEval361 q₁ f₁) :
    SubEval361 q (fun regs => f₁ (f₀ regs)) := by
  intro P hP regs hlen
  have hP0 := walkReach361_snoc hP hq htr0
  have hP1 := walkReach361_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h₀ (P ++ [0]) hP0 regs hlen
  rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
  obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h₁ (P ++ [1]) hP1 (f₀ regs) hlen₀
  rw [trimZeros_append_one, retStack_append_one] at hsteps₁
  exact ⟨s₀ + s₁, by omega, zf361LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩

theorem subEval361_cond {q q₀ q₁ : Fin 361} {cond : List ℕ → Prop} [DecidablePred cond]
    {f₀ f₁ : List ℕ → List ℕ}
    (hq : 65 ≤ q.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q₀))
    (htr1 : zf361Trans q 1 = some (1, .right, q₁))
    (h0 : ∀ (Q : List (Fin 2)), walkReach361 360 Q = some q₀ →
      ∀ (regs : List ℕ), regs.length = 11 →
        ∃ s ≥ 1,
          zf361LogNSteps s ⟨trimZeros Q, regs⟩ =
            some ⟨if cond regs then retStack Q else (popBreakRev 1 Q.reverse).reverse, f₀ regs⟩ ∧
          (f₀ regs).length = 11)
    (h1 : SubEval361 q₁ f₁) :
    SubEval361 q (fun regs => if cond regs then f₁ (f₀ regs) else f₀ regs) := by
  intro P hP regs hlen
  have hP0 := walkReach361_snoc hP hq htr0
  have hP1 := walkReach361_snoc hP hq htr1
  obtain ⟨s₀, hs₀, hsteps₀, hlen₀⟩ := h0 (P ++ [0]) hP0 regs hlen
  have hbrk : (popBreakRev 1 (P ++ [0]).reverse).reverse = retStack P := by simp [retStack]
  rw [trimZeros_append_zero, retStack_append_zero, hbrk] at hsteps₀
  by_cases hc : cond regs
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    obtain ⟨s₁, hs₁, hsteps₁, hlen₁⟩ := h1 (P ++ [1]) hP1 (f₀ regs) hlen₀
    rw [trimZeros_append_one, retStack_append_one] at hsteps₁
    exact ⟨s₀ + s₁, by omega, zf361LogNSteps_bind_eq hsteps₀ hsteps₁, hlen₁⟩
  · simp only [hc, ↓reduceIte] at hsteps₀ ⊢
    exact ⟨s₀, hs₀, hsteps₀, hlen₀⟩

theorem subEval361_while_clear {q q_dec : Fin 361} (r : ℕ) (hr : r < 11) (hq : 65 ≤ q.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState361 q_dec = true) (hdec : isLeafInc361 q_dec = false)
    (hlr : logLeafReg361 q_dec = r)
    (htr1 : zf361Trans q 1 = some (0, .left, 62)) :
    SubEval361 q (fun regs => regs.set r 0) := by
  intro P hP
  have hev0 : evalStack361 (trimZeros P) = .decnz r (P ++ [1]) (retStack P) := by
    rw [evalStack361_trimZeros, evalStack361_leaf0 hP hq htr0 hleaf]
    simp [hdec, hlr]
  have hev1 : evalStack361 (P ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P) (k := 0) (by decide) hP hq htr1
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r 0 = v →
      ∃ s ≥ 1, zf361LogNSteps s ⟨trimZeros P, regs⟩ = some ⟨retStack P, regs.set r 0⟩ ∧
        (regs.set r 0).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      rw [set_eq_self_of_getD_eq hv]
      exact ⟨1, le_refl 1, zf361LogStep_one (zf361LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf361LogStep_of_decnz_succ hev0 hv
      have h2 := zf361LogStep_of_jump (regs := regs.set r v) hev1
      obtain ⟨s, hs, hrest, _⟩ := ih (regs.set r v) (by simp [hlen]) (getD_set_self regs r v (by omega))
      rw [List.set_set] at hrest
      exact ⟨s + 2, by omega, step_zf361LogNSteps h1 (step_zf361LogNSteps h2 hrest), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r 0) regs hlen rfl

theorem subEval361_while_move1 {q q_dec q₁ q_inc : Fin 361} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 11) (hr₂ : r₂ < 11) (hne : r₁ ≠ r₂)
    (hq : 65 ≤ q.val) (hq₁ : 65 ≤ q₁.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState361 q_dec = true) (hdec : isLeafInc361 q_dec = false)
    (hlr1 : logLeafReg361 q_dec = r₁)
    (htr1 : zf361Trans q 1 = some (1, .right, q₁))
    (htr10 : zf361Trans q₁ 0 = some (0, .right, q_inc))
    (hleaf_i : isLeafState361 q_inc = true) (hinc : isLeafInc361 q_inc = true)
    (hlr2 : logLeafReg361 q_inc = r₂)
    (htr11 : zf361Trans q₁ 1 = some (0, .left, 63)) :
    SubEval361 q (fun regs => (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach361_snoc hP hq htr1
  have hev0 : evalStack361 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack361_trimZeros, evalStack361_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack361 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack361_leaf0 hP1 hq₁ htr10 hleaf_i]; simp [hinc, hlr2]
  have hev11 : evalStack361 (P ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P ++ [1]) (k := 1) (by decide) hP1 hq₁ htr11
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf361LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)⟩ ∧
        ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : (regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0) = regs := by
        rw [Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf361LogStep_one (zf361LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf361LogStep_of_decnz_succ hev0 hv
      have h2 := zf361LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne] at h2
      let regs₁ := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)
      have h3 := zf361LogStep_of_jump (regs := regs₁) hev11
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
        step_zf361LogNSteps h1 (step_zf361LogNSteps h2 (step_zf361LogNSteps h3 hrest)),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

theorem subEval361_while_move2_right {q q_dec q₁ q_inc1 : Fin 361} (r₁ r₂ : ℕ)
    (hr₁ : r₁ < 11) (hr₂ : r₂ < 11)
    (hne12 : r₁ ≠ r₂) (hne18 : r₁ ≠ 8) (hne28 : r₂ ≠ 8)
    (hq : 65 ≤ q.val) (hq₁ : 65 ≤ q₁.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q_dec))
    (hleaf_d : isLeafState361 q_dec = true) (hdec : isLeafInc361 q_dec = false)
    (hlr1 : logLeafReg361 q_dec = r₁)
    (htr1 : zf361Trans q 1 = some (1, .right, q₁))
    (htr10 : zf361Trans q₁ 0 = some (0, .right, q_inc1))
    (hleaf_i1 : isLeafState361 q_inc1 = true) (hinc1 : isLeafInc361 q_inc1 = true)
    (hlr2 : logLeafReg361 q_inc1 = r₂)
    (htr11 : zf361Trans q₁ 1 = some (1, .right, 65)) :
    SubEval361 q (fun regs =>
      ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + regs.getD r₁ 0)).set
        8 (regs.getD 8 0 + regs.getD r₁ 0)) := by
  intro P hP
  have hP1 := walkReach361_snoc hP hq htr1
  have hP11 := walkReach361_snoc hP1 hq₁ htr11
  have hev0 : evalStack361 (trimZeros P) = .decnz r₁ (P ++ [1]) (retStack P) := by
    rw [evalStack361_trimZeros, evalStack361_leaf0 hP hq htr0 hleaf_d]
    simp [hdec, hlr1]
  have hev10 : evalStack361 (P ++ [1]) = .inc r₂ (P ++ [1] ++ [1]) := by
    rw [evalStack361_leaf0 hP1 hq₁ htr10 hleaf_i1]; simp [hinc1, hlr2]
  have hev65_0 : evalStack361 (P ++ [1] ++ [1]) = .inc 8 (P ++ [1] ++ [1] ++ [1]) := by
    rw [evalStack361_leaf0 hP11 (by decide) rfl (by decide)]; rfl
  have hev65_1 : evalStack361 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD r₁ 0 = v →
      ∃ s ≥ 1, zf361LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)⟩ ∧
        (((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + v)).set 8 (regs.getD 8 0 + v)).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have hset : ((regs.set r₁ 0).set r₂ (regs.getD r₂ 0 + 0)).set 8 (regs.getD 8 0 + 0) = regs := by
        rw [Nat.add_zero, Nat.add_zero, set_eq_self_of_getD_eq hv, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf361LogStep_one (zf361LogStep_of_decnz_zero hev0 hv), hlen⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf361LogStep_of_decnz_succ hev0 hv
      have h2 := zf361LogStep_of_inc (regs := regs.set r₁ v) hev10
      rw [getD_set_ne regs v hne12] at h2
      have h3 := zf361LogStep_of_inc (regs := (regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)) hev65_0
      rw [getD_set_ne _ _ hne28, getD_set_ne _ _ hne18] at h3
      let regs₁ := ((regs.set r₁ v).set r₂ (regs.getD r₂ 0 + 1)).set 8 (regs.getD 8 0 + 1)
      have h4 := zf361LogStep_of_jump (regs := regs₁) hev65_1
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
        step_zf361LogNSteps h1 (step_zf361LogNSteps h2 (step_zf361LogNSteps h3 (step_zf361LogNSteps h4 hrest))),
        by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD r₁ 0) regs hlen rfl

/-! ### 5.2 Concrete `SubEval361` Instantiations for All 33 Non-Halt Leaves -/

theorem subEval361_48 : SubEval361 48 (fun regs => regs.set 2 (regs.getD 2 0 + 1)) :=
  subEval361_leaf_inc (by decide) (by decide)

theorem subEval361_92 : SubEval361 92 (fun regs => regs.set 2 (regs.getD 2 0 + 2)) := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_48 subEval361_48).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 _ (by omega), List.set_set]

theorem subEval361_114 : SubEval361 114 (fun regs => regs.set 4 0) :=
  subEval361_while_clear 4 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_117 : SubEval361 117 (fun regs => regs.set 5 0) :=
  subEval361_while_clear 5 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_120 : SubEval361 120 (fun regs => regs.set 6 0) :=
  subEval361_while_clear 6 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_123 : SubEval361 123 (fun regs => regs.set 7 0) :=
  subEval361_while_clear 7 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_126 : SubEval361 126 (fun regs => regs.set 8 0) :=
  subEval361_while_clear 8 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_140 : SubEval361 140 (fun regs => regs.set 9 0) :=
  subEval361_while_clear 9 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_144 : SubEval361 144 (fun regs => regs.set 10 0) :=
  subEval361_while_clear 10 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl
theorem subEval361_145 : SubEval361 145 (fun regs => regs.set 2 0) :=
  subEval361_while_clear 2 (by omega) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval361_127 : SubEval361 127 (fun regs => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 4 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_129 : SubEval361 129 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 1 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_131 : SubEval361 131 (fun regs => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 5 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_133 : SubEval361 133 (fun regs => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 6 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_135 : SubEval361 135 (fun regs => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 7 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_137 : SubEval361 137 (fun regs => (regs.set 8 0).set 9 (regs.getD 9 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_138 : SubEval361 138 (fun regs => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_139 : SubEval361 139 (fun regs => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)) :=
  subEval361_while_move1 8 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_141 : SubEval361 141 (fun regs => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)) :=
  subEval361_while_move1 9 0 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_143 : SubEval361 143 (fun regs => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)) :=
  subEval361_while_move1 9 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_148 : SubEval361 148 (fun regs => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)) :=
  subEval361_while_move1 2 9 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_149 : SubEval361 149 (fun regs => (regs.set 3 0).set 2 (regs.getD 2 0 + regs.getD 3 0)) :=
  subEval361_while_move1 3 2 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_150 : SubEval361 150 (fun regs => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)) :=
  subEval361_while_move1 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval361_115 : SubEval361 115 (fun regs => ((regs.set 1 0).set 0 (regs.getD 0 0 + regs.getD 1 0)).set 8 (regs.getD 8 0 + regs.getD 1 0)) :=
  subEval361_while_move2_right 1 0 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_118 : SubEval361 118 (fun regs => ((regs.set 5 0).set 2 (regs.getD 2 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval361_while_move2_right 5 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_119 : SubEval361 119 (fun regs => ((regs.set 5 0).set 10 (regs.getD 10 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)) :=
  subEval361_while_move2_right 5 10 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_121 : SubEval361 121 (fun regs => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval361_while_move2_right 6 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_122 : SubEval361 122 (fun regs => ((regs.set 6 0).set 10 (regs.getD 10 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)) :=
  subEval361_while_move2_right 6 10 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_124 : SubEval361 124 (fun regs => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval361_while_move2_right 7 2 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_125 : SubEval361 125 (fun regs => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)) :=
  subEval361_while_move2_right 7 9 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl
theorem subEval361_146 : SubEval361 146 (fun regs => ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)) :=
  subEval361_while_move2_right 2 3 (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl rfl

theorem subEval361_98 : SubEval361 98 reg299Op := by
  unfold reg299Op
  exact subEval361_seq (by decide) rfl rfl subEval361_118 subEval361_131

theorem subEval361_71 : SubEval361 71 (fun regs => (regs.set 8 0).set 6 (regs.getD 8 0)) := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_120 subEval361_133).congr ?_
  intro regs hlen
  rw [getD_set_self regs 6 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval361_73 : SubEval361 73 (fun regs => (regs.set 8 0).set 7 (regs.getD 8 0)) := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_123 subEval361_135).congr ?_
  intro regs hlen
  rw [getD_set_self regs 7 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval361_74 : SubEval361 74 (fun regs => (regs.set 8 0).set 2 (regs.getD 8 0)) := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_145 subEval361_138).congr ?_
  intro regs hlen
  rw [getD_set_self regs 2 0 (by omega), getD_set_ne regs 0 (by decide), Nat.zero_add,
    set_comm_of_ne regs 0 0 (by decide), List.set_set]

theorem subEval361_97 :
    SubEval361 97 (fun regs =>
      let r₀ := regs.set 8 (regs.getD 8 0 + 1)
      (r₀.set 3 0).set 2 (r₀.getD 2 0 + r₀.getD 3 0)) :=
  subEval361_seq (by decide) rfl rfl (subEval361_leaf_inc (q := 42) (by decide) (by decide)) subEval361_149

theorem subEval361_94 : SubEval361 94 (regPairOp 8 2 3) := by
  intro P hP
  have hP0 := walkReach361_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach361_snoc hP (by decide) (b := 1) rfl
  have hP11 := walkReach361_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach361_snoc hP11 (by decide) (b := 0) rfl
  have hev10 : evalStack361 (P ++ [1]) = .decnz 3 (P ++ [1] ++ [1]) (retStack P) := by
    rw [evalStack361_leaf0 hP1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev21 : evalStack361 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (n : ℕ) (regs : List ℕ), regs.length = 11 →
      regs.getD 2 0 + regs.getD 3 0 = n →
      ∃ s ≥ 1, zf361LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P,
          ((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))⟩ ∧
        (((regs.set 2 0).set 3 0).set 8 (triLoop n (regs.getD 8 0 + regs.getD 2 0))).length = 11 := by
    intro n; induction n with
    | zero =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval361_146 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf361LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_zero : regs₁.getD 3 0 = 0 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf361LogStep_of_decnz_zero (regs := regs₁) hev10 hr3_zero
      have hregs_eq : regs₁ = ((regs.set 2 0).set 3 0).set 8 (triLoop 0 (regs.getD 8 0 + regs.getD 2 0)) := by
        dsimp [regs₁, triLoop]
        have hsum : regs.getD 3 0 + regs.getD 2 0 = 0 := by omega
        rw [hsum]
      rw [hregs_eq] at hsteps₀ hstep1
      exact ⟨s₀ + 1, by omega, zf361LogNSteps_bind_eq hsteps₀ (zf361LogStep_one hstep1), by simp [hlen]⟩
    | succ m ih =>
      intro regs hlen hn
      obtain ⟨s₀, hs₀, hsteps₀, _⟩ := subEval361_146 (P ++ [0]) hP0 regs hlen
      rw [trimZeros_append_zero, retStack_append_zero] at hsteps₀
      dsimp only at hsteps₀
      let regs₁ := ((regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)).set 8 (regs.getD 8 0 + regs.getD 2 0)
      change zf361LogNSteps s₀ ⟨trimZeros P, regs⟩ = some ⟨P ++ [1], regs₁⟩ at hsteps₀
      have hr3_succ : regs₁.getD 3 0 = m + 1 := by
        dsimp [regs₁]
        rw [getD_set_ne _ _ (by decide), getD_set_self _ 3 _ (by simp; omega)]; omega
      have hstep1 := zf361LogStep_of_decnz_succ (regs := regs₁) hev10 hr3_succ
      obtain ⟨s₃, hs₃, hsteps₃, _⟩ := subEval361_97 (P ++ [1] ++ [1] ++ [0]) hP110 (regs₁.set 3 m) (by simp [regs₁, hlen])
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
      have hstep_jmp := zf361LogStep_of_jump (regs := regs₂) hev21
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
      have hc1 := zf361LogNSteps_bind_eq hsteps₀ (step_zf361LogNSteps hstep1 hsteps₃)
      exact ⟨(s₀ + (s₃ + 1)) + (s_ih + 1), by omega,
        zf361LogNSteps_bind_eq hc1 (step_zf361LogNSteps hstep_jmp hsteps_ih), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 2 0 + regs.getD 3 0) regs hlen rfl

/-- Left-associated `unpair(scratch1, scratch2, rin)` (`110` for `rin = 0`, `111` for `rin = 3`),
eliminating `6.continue.3`. -/
theorem subEval361_unpair_left {q q_dec : Fin 361} (rin : ℕ)
    (hrin : rin < 11) (hne8 : rin ≠ 8) (hne9 : rin ≠ 9) (hq : 65 ≤ q.val)
    (htr0 : zf361Trans q 0 = some (0, .right, q_dec))
    (hleaf : isLeafState361 q_dec = true) (hdec : isLeafInc361 q_dec = false)
    (hlr : logLeafReg361 q_dec = rin)
    (htr1 : zf361Trans q 1 = some (1, .right, 103)) :
    SubEval361 q (regUnpairGen 8 9 rin) := by
  intro P hP
  have hP1 := walkReach361_snoc hP hq htr1
  have hP10 := walkReach361_snoc hP1 (by decide) (b := 0) rfl
  have hP101 := walkReach361_snoc hP10 (by decide) (b := 1) rfl
  have hP11 := walkReach361_snoc hP1 (by decide) (b := 1) rfl
  have hP110 := walkReach361_snoc hP11 (by decide) (b := 0) rfl
  have hev0 : evalStack361 (trimZeros P) = .decnz rin (P ++ [1]) (retStack P) := by
    rw [evalStack361_trimZeros, evalStack361_leaf0 hP hq htr0 hleaf]; simp [hdec, hlr]
  have hev100 : evalStack361 (P ++ [1]) = .inc 8 (P ++ [1] ++ [0] ++ [1]) := by
    have h1 := evalStack361_leaf0 hP10 (by decide) rfl (by decide)
    rw [← evalStack361_trimZeros (P ++ [1] ++ [0]), trimZeros_append_zero, trimZeros_append_one] at h1
    exact h1
  have hev101 : evalStack361 (P ++ [1] ++ [0] ++ [1]) =
      .decnz 9 (P ++ [1] ++ [0] ++ [1] ++ [1]) (P ++ [1] ++ [1]) := by
    have h1 := evalStack361_leaf0 hP101 (by decide) rfl (by decide)
    rw [retStack_append_one, retStack_append_zero] at h1
    exact h1
  have hev1011 : evalStack361 (P ++ [1] ++ [0] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P ++ [1] ++ [0] ++ [1]) (k := 2) (by decide) hP101 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev111 : evalStack361 (P ++ [1] ++ [1] ++ [1]) = .jump (trimZeros P) := by
    have h := evalStack361_continue1 (P := P ++ [1] ++ [1]) (k := 2) (by decide) hP11 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hloop : ∀ (z : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD rin 0 = z →
      ∃ s ≥ 1, zf361LogNSteps s ⟨trimZeros P, regs⟩ =
        some ⟨retStack P, regUnpairGen 8 9 rin regs⟩ ∧
        (regUnpairGen 8 9 rin regs).length = 11 := by
    intro z; induction z with
    | zero =>
      intro regs hlen hz
      have hstep := zf361LogStep_of_decnz_zero hev0 hz
      have hset : regUnpairGen 8 9 rin regs = regs := by
        unfold regUnpairGen; rw [hz]; dsimp [unpairLoop]
        rw [set_eq_self_of_getD_eq hz, set_getD_self, set_getD_self]
      rw [hset]
      exact ⟨1, le_refl 1, zf361LogStep_one hstep, hlen⟩
    | succ z ih =>
      intro regs hlen hz
      have hstep1 := zf361LogStep_of_decnz_succ hev0 hz
      let regs₁ := (regs.set rin z).set 8 (regs.getD 8 0 + 1)
      have hstep2 : zf361LogStep ⟨P ++ [1], regs.set rin z⟩ =
          some ⟨P ++ [1] ++ [0] ++ [1], regs₁⟩ := by
        rw [zf361LogStep_of_inc hev100, getD_set_ne _ _ hne8]
      have hr9_1 : regs₁.getD 9 0 = regs.getD 9 0 := by
        dsimp [regs₁]; rw [getD_set_ne _ _ (by decide), getD_set_ne _ _ hne9]
      rcases hy : regs.getD 9 0 with _ | y
      · have hstep3 := zf361LogStep_of_decnz_zero (regs := regs₁) hev101 (by rw [hr9_1, hy])
        obtain ⟨sm, hsm, hsteps_m, _⟩ := subEval361_137 (P ++ [1] ++ [1] ++ [0]) hP110 regs₁ (by simp [regs₁, hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_m
        dsimp only at hsteps_m
        let regs₂ := ((regs.set rin z).set 8 0).set 9 (regs.getD 8 0 + 1)
        have hm_eq : (regs₁.set 8 0).set 9 (regs₁.getD 9 0 + regs₁.getD 8 0) = regs₂ := by
          rw [hr9_1, hy, Nat.zero_add]; dsimp [regs₁, regs₂]
          rw [getD_set_self _ 8 _ (by simp; omega), List.set_set]
        rw [hm_eq] at hsteps_m
        have hstep_jmp := zf361LogStep_of_jump (regs := regs₂) hev111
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
        have hc1 := step_zf361LogNSteps hstep1 (step_zf361LogNSteps hstep2 (step_zf361LogNSteps hstep3 hsteps_m))
        exact ⟨(sm + 3) + (s_ih + 1), by omega,
          zf361LogNSteps_bind_eq hc1 (step_zf361LogNSteps hstep_jmp hsteps_ih), by simp [regUnpairGen, hlen]⟩
      · have hstep3 := zf361LogStep_of_decnz_succ (regs := regs₁) hev101 (by rw [hr9_1, hy])
        let regs₂ := regs₁.set 9 y
        have hstep_jmp := zf361LogStep_of_jump (regs := regs₂) hev1011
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
          step_zf361LogNSteps hstep1 (step_zf361LogNSteps hstep2
            (step_zf361LogNSteps hstep3 (step_zf361LogNSteps hstep_jmp hsteps_ih))),
          by simp [regUnpairGen, hlen]⟩
  intro regs hlen; exact hloop (regs.getD rin 0) regs hlen rfl

theorem subEval361_106 : SubEval361 106 (regUnpairGen 8 9 0) :=
  subEval361_unpair_left 0 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval361_107 : SubEval361 107 (regUnpairGen 8 9 3) :=
  subEval361_unpair_left 3 (by omega) (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl

theorem subEval361_93 : SubEval361 93 reg289Op := by
  unfold reg289Op
  exact subEval361_seq (by decide) rfl rfl subEval361_107 subEval361_143

def regCparam2Ge1Op (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 > 0 then
    ((reg289Op regs).set 8 0).set 6 ((reg289Op regs).getD 8 0)
  else regs

def regCparam3Ge1Op (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 > 0 then
    ((reg289Op regs).set 8 0).set 7 ((reg289Op regs).getD 8 0)
  else regs

theorem subEval361_69 : SubEval361 69 (fun regs => reg289Op (regs.set 4 (regs.getD 4 0 + 1))) :=
  subEval361_seq (by decide) rfl rfl (subEval361_leaf_inc (q := 30) (by decide) (by decide)) subEval361_93

theorem subEval361_66 (Q : List (Fin 2)) (hQ : walkReach361 360 Q = some 66)
    (regs : List ℕ) (hlen : regs.length = 11) :
    ∃ s ≥ 1,
      zf361LogNSteps s ⟨trimZeros Q, regs⟩ =
        some ⟨if regs.getD 4 0 > 0 then retStack Q else (popBreakRev 1 Q.reverse).reverse,
              if regs.getD 4 0 > 0 then reg289Op regs else regs⟩ ∧
      (if regs.getD 4 0 > 0 then reg289Op regs else regs).length = 11 := by
  have hQ0 := walkReach361_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach361_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach361_snoc hQ01 (by decide) (b := 0) rfl
  have hev0 : evalStack361 (trimZeros Q) = .decnz 4 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack361_trimZeros, evalStack361_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev_brk : evalStack361 (Q ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse :=
    evalStack361_break1 (k := 1) (by decide) hQ (by decide) rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
    exact ⟨2, by omega, step_zf361LogNSteps (zf361LogStep_of_decnz_zero hev0 hv)
      (zf361LogStep_one (zf361LogStep_of_jump hev_brk)), hlen⟩
  · simp only [gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte]
    have h1 := zf361LogStep_of_decnz_succ hev0 hv
    have hv' : (regs.set 4 v).getD 4 0 = v := getD_set_self regs 4 v (by omega)
    obtain ⟨s, hs, hsteps_69, hlen_69⟩ := subEval361_69 (Q ++ [0] ++ [1] ++ [0]) hQ010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_69
    dsimp only at hsteps_69 hlen_69
    have hrestore : (regs.set 4 v).set 4 ((regs.set 4 v).getD 4 0 + 1) = regs := by
      rw [hv', List.set_set, set_eq_self_of_getD_eq hv]
    rw [hrestore] at hsteps_69 hlen_69
    have hev_ret : evalStack361 (Q ++ [0] ++ [1] ++ [1]) = .jump (retStack Q) := by
      have h := evalStack361_break1 (P := Q ++ [0] ++ [1]) (k := 1) (by decide) hQ01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf361LogStep_of_jump (regs := reg289Op regs) hev_ret
    exact ⟨s + 2, by omega, step_zf361LogNSteps h1
      (zf361LogNSteps_bind_eq hsteps_69 (zf361LogStep_one h3)), hlen_69⟩

theorem subEval361_70 : SubEval361 70 regCparam2Ge1Op := by
  refine (subEval361_cond (cond := fun regs => regs.getD 4 0 > 0) (by decide) rfl rfl subEval361_66 subEval361_71).congr ?_
  intro regs _hlen; unfold regCparam2Ge1Op; split_ifs <;> rfl

theorem subEval361_72 : SubEval361 72 regCparam3Ge1Op := by
  refine (subEval361_cond (cond := fun regs => regs.getD 4 0 > 0) (by decide) rfl rfl subEval361_66 subEval361_73).congr ?_
  intro regs _hlen; unfold regCparam3Ge1Op; split_ifs <;> rfl

/-- `select().1` (State `99`): if `axiomcode = 0`, moves `scratch1` (`8`) to `topwff` (`2`);
otherwise decrements `axiomcode` (`4`) and clears `scratch1` (`8`). -/
def regSelect1Op361 (regs : List ℕ) : List ℕ :=
  if regs.getD 4 0 = 0 then
    (regs.set 8 0).set 2 (regs.getD 8 0)
  else
    (regs.set 4 (regs.getD 4 0 - 1)).set 8 0

theorem subEval361_99 : SubEval361 99 regSelect1Op361 := by
  intro P hP regs hlen
  unfold regSelect1Op361
  have hP0 := walkReach361_snoc hP (by decide) (b := 0) rfl
  have hP01 := walkReach361_snoc hP0 (by decide) (b := 1) rfl
  have hP010 := walkReach361_snoc hP01 (by decide) (b := 0) rfl
  have hP1 := walkReach361_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack361 (trimZeros P) = .decnz 4 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack361_trimZeros, evalStack361_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 4 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf361LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps_78, hlen_78⟩ := subEval361_74 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps_78
    exact ⟨s + 1, by omega, step_zf361LogNSteps h1 hsteps_78, hlen_78⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf361LogStep_of_decnz_succ hev0 hv
    obtain ⟨s, hs, hsteps_131, _⟩ := subEval361_126 (P ++ [0] ++ [1] ++ [0]) hP010 (regs.set 4 v) (by simp [hlen])
    rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_131
    have hev_brk : evalStack361 (P ++ [0] ++ [1] ++ [1]) = .jump (retStack P) := by
      have h := evalStack361_break1 (P := P ++ [0] ++ [1]) (k := 1) (by decide) hP01 (by decide) rfl
      simpa [retStack] using h
    have h3 := zf361LogStep_of_jump (regs := (regs.set 4 v).set 8 0) hev_brk
    exact ⟨s + 2, by omega, step_zf361LogNSteps h1 (zf361LogNSteps_bind_eq hsteps_131 (zf361LogStep_one h3)), by simp [hlen]⟩

/-- `if_eq().n_097.0` (State `75`) without `6.break.2`: zeroes `scratch2` (`9`) and `scratch3` (`10`),
returning normally to `retStack Q` iff equal, else breaking 1 level via `83 -> 84 -> 85 -> 61`. -/
theorem subEval361_75 (Q : List (Fin 2)) (hQ : walkReach361 360 Q = some 75) :
    ∀ (regs : List ℕ), regs.length = 11 →
      ∃ s ≥ 1,
        zf361LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if regs.getD 9 0 = regs.getD 10 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 10 0⟩ ∧
        ((regs.set 9 0).set 10 0).length = 11 := by
  have hQ0 := walkReach361_snoc hQ (by decide) (b := 0) rfl
  have hQ01 := walkReach361_snoc hQ0 (by decide) (b := 1) rfl
  have hQ010 := walkReach361_snoc hQ01 (by decide) (b := 0) rfl
  have hQ011 := walkReach361_snoc hQ01 (by decide) (b := 1) rfl
  have hQ0110 := walkReach361_snoc hQ011 (by decide) (b := 0) rfl
  have hQ1 := walkReach361_snoc hQ (by decide) (b := 1) rfl
  have hQ11 := walkReach361_snoc hQ1 (by decide) (b := 1) rfl
  have hQ110 := walkReach361_snoc hQ11 (by decide) (b := 0) rfl
  have hev80 : evalStack361 (trimZeros Q) = .decnz 9 (Q ++ [0] ++ [1]) (Q ++ [1]) := by
    rw [← trimZeros_append_zero Q, evalStack361_trimZeros, evalStack361_leaf0 hQ0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  have hev82 : evalStack361 (Q ++ [0] ++ [1]) =
      .decnz 10 (Q ++ [0] ++ [1] ++ [0] ++ [1]) (Q ++ [0] ++ [1] ++ [1]) := by
    have h := evalStack361_leaf0 hQ010 (by decide) rfl (by decide)
    rw [← evalStack361_trimZeros (Q ++ [0] ++ [1] ++ [0]), trimZeros_append_zero,
      trimZeros_append_one, retStack_append_zero] at h
    exact h
  have hev82_cont : evalStack361 (Q ++ [0] ++ [1] ++ [0] ++ [1]) = .jump (trimZeros Q) := by
    have h := evalStack361_continue1 (P := Q ++ [0] ++ [1] ++ [0]) (k := 1) (by decide) hQ010 (by decide) rfl
    simpa [popContinueRev_zero_eq_dropLeadingZeros, trimZeros] using h
  have hev83_inc : evalStack361 (Q ++ [0] ++ [1] ++ [1] ++ [1]) = .inc 10 (Q ++ [1]) := by
    have h := evalStack361_leaf1_inc hQ011 (by decide) rfl (by decide) (by decide)
    rw [retStack_append_one, retStack_append_one, retStack_append_zero] at h
    exact h
  have hev84 : evalStack361 (Q ++ [1]) = .decnz 10 (Q ++ [1] ++ [1]) (retStack Q) := by
    rw [evalStack361_leaf0 hQ1 (by decide) rfl (by decide), retStack_append_one]; rfl
  have hev85_brk : evalStack361 (Q ++ [1] ++ [1] ++ [1]) = .jump (popBreakRev 1 Q.reverse).reverse := by
    have h := evalStack361_break1 (P := Q ++ [1] ++ [1]) (k := 1) (by decide) hQ11 (by decide) rfl
    simpa using h
  have hloop : ∀ (v : ℕ) (regs : List ℕ), regs.length = 11 → regs.getD 9 0 = v →
      ∃ s ≥ 1,
        zf361LogNSteps s ⟨trimZeros Q, regs⟩ =
          some ⟨if v = regs.getD 10 0 then retStack Q
                else (popBreakRev 1 Q.reverse).reverse,
                (regs.set 9 0).set 10 0⟩ ∧
        ((regs.set 9 0).set 10 0).length = 11 := by
    intro v; induction v with
    | zero =>
      intro regs hlen hv
      have h1 := zf361LogStep_of_decnz_zero hev80 hv
      rcases hw : regs.getD 10 0 with _ | w
      · simp only [↓reduceIte]
        have h2 := zf361LogStep_of_decnz_zero hev84 hw
        rw [set_eq_self_of_getD_eq hv, set_eq_self_of_getD_eq hw]
        exact ⟨2, by omega, step_zf361LogNSteps h1 (zf361LogStep_one h2), hlen⟩
      · have hne : 0 ≠ w + 1 := by omega
        simp only [hne, ↓reduceIte]
        have h2 := zf361LogStep_of_decnz_succ hev84 hw
        obtain ⟨s, hs, hsteps_149, _⟩ := subEval361_144 (Q ++ [1] ++ [1] ++ [0]) hQ110 (regs.set 10 w) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_149
        dsimp only at hsteps_149; rw [List.set_set] at hsteps_149
        have h4 := zf361LogStep_of_jump (regs := regs.set 10 0) hev85_brk
        rw [set_eq_self_of_getD_eq hv]
        exact ⟨s + 3, by omega, step_zf361LogNSteps h1 (step_zf361LogNSteps h2
          (zf361LogNSteps_bind_eq hsteps_149 (zf361LogStep_one h4))), by simp [hlen]⟩
    | succ v ih =>
      intro regs hlen hv
      have h1 := zf361LogStep_of_decnz_succ hev80 hv
      rcases hw : regs.getD 10 0 with _ | w
      · have hne : v + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hw' : (regs.set 9 v).getD 10 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf361LogStep_of_decnz_zero hev82 hw'
        obtain ⟨s1, hs1, hsteps_145, _⟩ := subEval361_140 (Q ++ [0] ++ [1] ++ [1] ++ [0]) hQ0110 (regs.set 9 v) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_145
        dsimp only at hsteps_145; rw [List.set_set] at hsteps_145
        have h3 := zf361LogStep_of_inc (regs := regs.set 9 0) hev83_inc
        have hw0 : (regs.set 9 0).getD 10 0 = 0 := by rw [getD_set_ne _ _ (by decide), hw]
        rw [hw0, Nat.zero_add] at h3
        have hw1 : ((regs.set 9 0).set 10 1).getD 10 0 = 1 := getD_set_self _ 10 1 (by simp [hlen])
        have h4 := zf361LogStep_of_decnz_succ (regs := (regs.set 9 0).set 10 1) hev84 hw1
        rw [List.set_set] at h4
        obtain ⟨s2, hs2, hsteps_149, _⟩ := subEval361_144 (Q ++ [1] ++ [1] ++ [0]) hQ110 ((regs.set 9 0).set 10 0) (by simp [hlen])
        rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps_149
        dsimp only at hsteps_149; rw [List.set_set] at hsteps_149
        have h6 := zf361LogStep_of_jump (regs := (regs.set 9 0).set 10 0) hev85_brk
        have hc := step_zf361LogNSteps h1 (step_zf361LogNSteps h2
          (zf361LogNSteps_bind_eq hsteps_145 (step_zf361LogNSteps h3
            (step_zf361LogNSteps h4 (zf361LogNSteps_bind_eq hsteps_149 (zf361LogStep_one h6))))))
        exact ⟨_, by omega, hc, by simp [hlen]⟩
      · have hw' : (regs.set 9 v).getD 10 0 = w + 1 := by rw [getD_set_ne _ _ (by decide), hw]
        have h2 := zf361LogStep_of_decnz_succ hev82 hw'
        let regs₁ := (regs.set 9 v).set 10 w
        have h3 := zf361LogStep_of_jump (regs := regs₁) hev82_cont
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
          step_zf361LogNSteps h1 (step_zf361LogNSteps h2 (step_zf361LogNSteps h3 hsteps_ih)), by simp [hlen]⟩
  intro regs hlen; exact hloop (regs.getD 9 0) regs hlen rfl

theorem subEval361_82 : SubEval361 82 reg92Op :=
  subEval361_cond (cond := fun regs => regs.getD 9 0 = regs.getD 10 0) (by decide) rfl rfl subEval361_75 subEval361_145

theorem subEval361_83 : SubEval361 83 reg93Op := by
  refine (subEval361_cond (cond := fun regs => regs.getD 9 0 = regs.getD 10 0) (by decide) rfl rfl subEval361_75 subEval361_98).congr ?_
  intro regs _hlen
  unfold reg93Op reg94Op reg299Op
  split_ifs
  · simp only [set_comm_of_ne _ _ _ (by decide : (2 : ℕ) ≠ 8)]
  · rfl

theorem subEval361_87 : SubEval361 87 (fun regs => (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)) := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_129 (subEval361_leaf_inc (q := 32) (by decide) (by decide))).congr ?_
  intro regs hlen
  change ((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).set 1
    (((regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0)).getD 1 0 + 1) =
    (regs.set 8 0).set 1 (regs.getD 1 0 + regs.getD 8 0 + 1)
  rw [getD_set_self _ 1 _ (by simp [hlen]), List.set_set]

theorem subEval361_86 : SubEval361 86 reg97Op := by
  refine (subEval361_seq (by decide) rfl rfl subEval361_115 subEval361_87).congr ?_
  intro regs _hlen
  unfold reg97Op
  simp only [set_comm_of_ne _ _ _ (by decide : (0 : ℕ) ≠ 8)]

theorem subEval361_84 : SubEval361 84 reg95Op := by
  intro P hP regs hlen
  unfold reg95Op
  have hP0 := walkReach361_snoc hP (by decide) (b := 0) rfl
  have hP1 := walkReach361_snoc hP (by decide) (b := 1) rfl
  have hev0 : evalStack361 (trimZeros P) = .decnz 0 (P ++ [0] ++ [1]) (P ++ [1]) := by
    rw [← trimZeros_append_zero P, evalStack361_trimZeros, evalStack361_leaf0 hP0 (by decide) rfl (by decide),
      retStack_append_zero]; rfl
  rcases hv : regs.getD 0 0 with _ | v
  · simp only [↓reduceIte]
    have h1 := zf361LogStep_of_decnz_zero hev0 hv
    obtain ⟨s, hs, hsteps, hlen'⟩ := subEval361_86 (P ++ [1]) hP1 regs hlen
    rw [trimZeros_append_one, retStack_append_one] at hsteps
    exact ⟨s + 1, by omega, step_zf361LogNSteps h1 hsteps, hlen'⟩
  · have hne : v + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := zf361LogStep_of_decnz_succ hev0 hv
    have hev_brk : evalStack361 (P ++ [0] ++ [1]) = .jump (retStack P) := by
      have h := evalStack361_break1 (P := P ++ [0]) (k := 1) (by decide) hP0 (by decide) rfl
      simpa [retStack] using h
    exact ⟨2, by omega, step_zf361LogNSteps h1 (zf361LogStep_one (zf361LogStep_of_jump hev_brk)), by simp [hlen]⟩

/-! ### 5.3 Binary Call-Tree Flattening (`BTree361`) & Clause Dispatch (`zf361ClauseDispatch`) -/

def evalOp361 (q : Fin 361) (regs : List ℕ) : List ℕ :=
  match q.val with
  | 48 => regs.set 2 (regs.getD 2 0 + 1)
  | 70 => regCparam2Ge1Op regs
  | 71 => (regs.set 8 0).set 6 (regs.getD 8 0)
  | 72 => regCparam3Ge1Op regs
  | 73 => (regs.set 8 0).set 7 (regs.getD 8 0)
  | 82 => reg92Op regs
  | 83 => reg93Op regs
  | 84 => reg95Op regs
  | 92 => regs.set 2 (regs.getD 2 0 + 2)
  | 93 => reg289Op regs
  | 94 => regPairOp 8 2 3 regs
  | 98 => reg299Op regs
  | 99 => regSelect1Op361 regs
  | 106 => regUnpairGen 8 9 0 regs
  | 107 => regUnpairGen 8 9 3 regs
  | 114 => regs.set 4 0
  | 117 => regs.set 5 0
  | 119 => ((regs.set 5 0).set 10 (regs.getD 10 0 + regs.getD 5 0)).set 8 (regs.getD 8 0 + regs.getD 5 0)
  | 121 => ((regs.set 6 0).set 2 (regs.getD 2 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 122 => ((regs.set 6 0).set 10 (regs.getD 10 0 + regs.getD 6 0)).set 8 (regs.getD 8 0 + regs.getD 6 0)
  | 124 => ((regs.set 7 0).set 2 (regs.getD 2 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 125 => ((regs.set 7 0).set 9 (regs.getD 9 0 + regs.getD 7 0)).set 8 (regs.getD 8 0 + regs.getD 7 0)
  | 127 => (regs.set 8 0).set 4 (regs.getD 4 0 + regs.getD 8 0)
  | 131 => (regs.set 8 0).set 5 (regs.getD 5 0 + regs.getD 8 0)
  | 133 => (regs.set 8 0).set 6 (regs.getD 6 0 + regs.getD 8 0)
  | 135 => (regs.set 8 0).set 7 (regs.getD 7 0 + regs.getD 8 0)
  | 138 => (regs.set 8 0).set 2 (regs.getD 2 0 + regs.getD 8 0)
  | 139 => (regs.set 8 0).set 3 (regs.getD 3 0 + regs.getD 8 0)
  | 141 => (regs.set 9 0).set 0 (regs.getD 0 0 + regs.getD 9 0)
  | 143 => (regs.set 9 0).set 3 (regs.getD 3 0 + regs.getD 9 0)
  | 148 => (regs.set 2 0).set 9 (regs.getD 9 0 + regs.getD 2 0)
  | 150 => (regs.set 2 0).set 3 (regs.getD 3 0 + regs.getD 2 0)
  | _ => regs

def validLeaf361 (q : Fin 361) : Bool :=
  q.val ∈ [48, 70, 71, 72, 73, 82, 83, 84, 92, 93, 94, 98, 99, 106, 107, 114, 117, 119, 121, 122, 124, 125, 127, 131, 133, 135, 138, 139, 141, 143, 148, 150]

theorem subEval361_evalOp361 {q : Fin 361} (hv : validLeaf361 q = true) :
    SubEval361 q (evalOp361 q) := by
  have hmem : q.val = 48 ∨ q.val = 70 ∨ q.val = 71 ∨ q.val = 72 ∨ q.val = 73 ∨ q.val = 82 ∨ q.val = 83 ∨ q.val = 84 ∨ q.val = 92 ∨ q.val = 93 ∨ q.val = 94 ∨ q.val = 98 ∨ q.val = 99 ∨ q.val = 106 ∨ q.val = 107 ∨ q.val = 114 ∨ q.val = 117 ∨ q.val = 119 ∨ q.val = 121 ∨ q.val = 122 ∨ q.val = 124 ∨ q.val = 125 ∨ q.val = 127 ∨ q.val = 131 ∨ q.val = 133 ∨ q.val = 135 ∨ q.val = 138 ∨ q.val = 139 ∨ q.val = 141 ∨ q.val = 143 ∨ q.val = 148 ∨ q.val = 150 := by
    simpa [validLeaf361] using hv
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have : q = 48 := by ext; exact h
    subst this; exact subEval361_48
  · have : q = 70 := by ext; exact h
    subst this; exact subEval361_70
  · have : q = 71 := by ext; exact h
    subst this; exact subEval361_71
  · have : q = 72 := by ext; exact h
    subst this; exact subEval361_72
  · have : q = 73 := by ext; exact h
    subst this; exact subEval361_73
  · have : q = 82 := by ext; exact h
    subst this; exact subEval361_82
  · have : q = 83 := by ext; exact h
    subst this; exact subEval361_83
  · have : q = 84 := by ext; exact h
    subst this; exact subEval361_84
  · have : q = 92 := by ext; exact h
    subst this; exact subEval361_92
  · have : q = 93 := by ext; exact h
    subst this; exact subEval361_93
  · have : q = 94 := by ext; exact h
    subst this; exact subEval361_94
  · have : q = 98 := by ext; exact h
    subst this; exact subEval361_98
  · have : q = 99 := by ext; exact h
    subst this; exact subEval361_99
  · have : q = 106 := by ext; exact h
    subst this; exact subEval361_106
  · have : q = 107 := by ext; exact h
    subst this; exact subEval361_107
  · have : q = 114 := by ext; exact h
    subst this; exact subEval361_114
  · have : q = 117 := by ext; exact h
    subst this; exact subEval361_117
  · have : q = 119 := by ext; exact h
    subst this; exact subEval361_119
  · have : q = 121 := by ext; exact h
    subst this; exact subEval361_121
  · have : q = 122 := by ext; exact h
    subst this; exact subEval361_122
  · have : q = 124 := by ext; exact h
    subst this; exact subEval361_124
  · have : q = 125 := by ext; exact h
    subst this; exact subEval361_125
  · have : q = 127 := by ext; exact h
    subst this; exact subEval361_127
  · have : q = 131 := by ext; exact h
    subst this; exact subEval361_131
  · have : q = 133 := by ext; exact h
    subst this; exact subEval361_133
  · have : q = 135 := by ext; exact h
    subst this; exact subEval361_135
  · have : q = 138 := by ext; exact h
    subst this; exact subEval361_138
  · have : q = 139 := by ext; exact h
    subst this; exact subEval361_139
  · have : q = 141 := by ext; exact h
    subst this; exact subEval361_141
  · have : q = 143 := by ext; exact h
    subst this; exact subEval361_143
  · have : q = 148 := by ext; exact h
    subst this; exact subEval361_148
  · have : q = 150 := by ext; exact h
    subst this; exact subEval361_150

def evalList361 (L : List (Fin 361)) (regs : List ℕ) : List ℕ :=
  L.foldl (fun r q => evalOp361 q r) regs

theorem evalList361_nil (regs : List ℕ) : evalList361 [] regs = regs := rfl
theorem evalList361_cons (q : Fin 361) (L : List (Fin 361)) (regs : List ℕ) :
    evalList361 (q :: L) regs = evalList361 L (evalOp361 q regs) := rfl
theorem evalList361_append (L₁ L₂ : List (Fin 361)) (regs : List ℕ) :
    evalList361 (L₁ ++ L₂) regs = evalList361 L₂ (evalList361 L₁ regs) :=
  List.foldl_append

inductive BTree361 where
  | leaf (q : Fin 361)
  | node (q : Fin 361) (l r : BTree361)
  deriving DecidableEq

def BTree361.root : BTree361 → Fin 361
  | .leaf q => q
  | .node q _ _ => q

def BTree361.flat : BTree361 → List (Fin 361)
  | .leaf q => [q]
  | .node _ l r => l.flat ++ r.flat

theorem BTree361.flat_ne_nil (t : BTree361) : t.flat ≠ [] := by
  induction t with
  | leaf _ => simp [BTree361.flat]
  | node _ l _ ihl _ => simp [BTree361.flat, ihl]

def BTree361.rightDepth : BTree361 → ℕ
  | .leaf _ => 0
  | .node _ _ r => r.rightDepth + 1

def BTree361.fullOk : BTree361 → Bool
  | .leaf q => validLeaf361 q
  | .node q l r =>
    decide (65 ≤ q.val) &&
    decide (zf361Trans q 0 = some (0, .right, l.root)) &&
    decide (zf361Trans q 1 = some (1, .right, r.root)) &&
    l.fullOk && r.fullOk

def BTree361.rightmostOk : BTree361 → Bool
  | .leaf _ => true
  | .node q l r =>
    decide (65 ≤ q.val) &&
    decide (zf361Trans q 0 = some (0, .right, l.root)) &&
    decide (zf361Trans q 1 = some (1, .right, r.root)) &&
    l.fullOk && r.rightmostOk

theorem BTree361.eval_full (t : BTree361) (hok : t.fullOk = true) :
    SubEval361 t.root (evalList361 t.flat) := by
  induction t with
  | leaf q =>
    exact (subEval361_evalOp361 hok).congr (fun _ _ => rfl)
  | node q l r ihl ihr =>
    simp only [BTree361.fullOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    exact (subEval361_seq hq h0 h1 (ihl hl) (ihr hr)).congr
      (fun regs _ => (evalList361_append l.flat r.flat regs).symm)

theorem BTree361.eval_rightmost (t : BTree361) (hok : t.rightmostOk = true) :
    ∀ (Q : List (Fin 2)), walkReach361 360 Q = some t.root →
      ∀ (regs : List ℕ), regs.length = 11 →
        ∃ s, zf361LogNSteps s ⟨trimZeros Q, regs⟩ =
              some ⟨trimZeros (Q ++ List.replicate t.rightDepth 1),
                    evalList361 t.flat.dropLast regs⟩ ∧
            (evalList361 t.flat.dropLast regs).length = 11 := by
  induction t with
  | leaf q =>
    intro Q _ regs hlen
    exact ⟨0, by simp [BTree361.rightDepth, BTree361.flat, evalList361, zf361LogNSteps], hlen⟩
  | node q l r _ ihr =>
    simp only [BTree361.rightmostOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, hl⟩, hr⟩ := hok
    intro Q hQ regs hlen
    have hQ0 : walkReach361 360 (Q ++ [0]) = some l.root := walkReach361_snoc hQ hq h0
    have hQ1 : walkReach361 360 (Q ++ [1]) = some r.root := walkReach361_snoc hQ hq h1
    obtain ⟨s₁, _, hsteps₁, hlen₁⟩ := BTree361.eval_full l hl (Q ++ [0]) hQ0 regs hlen
    rw [trimZeros_append_zero, retStack_append_zero] at hsteps₁
    obtain ⟨s₂, hsteps₂, hlen₂⟩ := ihr hr (Q ++ [1]) hQ1 (evalList361 l.flat regs) hlen₁
    rw [trimZeros_append_one] at hsteps₂
    have hcomb := zf361LogNSteps_bind_eq hsteps₁ hsteps₂
    have hrep : Q ++ [1] ++ List.replicate r.rightDepth (1 : Fin 2) =
        Q ++ List.replicate (r.rightDepth + 1) 1 := by
      simp [List.replicate_succ, List.append_assoc]
    have hdrop : (l.flat ++ r.flat).dropLast = l.flat ++ r.flat.dropLast :=
      List.dropLast_append_of_ne_nil r.flat_ne_nil
    rw [hrep] at hcomb
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · simpa [BTree361.rightDepth, BTree361.flat, hdrop, evalList361_append] using hcomb
    · simpa [BTree361.flat, hdrop, evalList361_append] using hlen₂

def buildTree361 : ℕ → Fin 361 → BTree361
  | 0, q => .leaf q
  | fuel + 1, q =>
    if q.val < 151 then .leaf q
    else
      match zf361Trans q 0, zf361Trans q 1 with
      | some (_, _, q0), some (_, _, q1) =>
        .node q (buildTree361 fuel q0) (buildTree361 fuel q1)
      | _, _ => .leaf q

def tree361 : BTree361 := buildTree361 45 360

set_option maxHeartbeats 0 in
-- Structural check of the 2,890-leaf binary call tree of `zf361`.
theorem tree361_rightmostOk : tree361.rightmostOk = true := by decide

theorem tree361_root : tree361.root = 360 := rfl
theorem tree361_rightDepth : tree361.rightDepth = 2 := by decide

def header361 : List (Fin 361) :=
  [84, 114, 117, 106, 141, 127, 106, 141, 131, 106, 141, 71, 106, 141, 73]

def WffList361 (L : List (Fin 361)) (op : WffState → WffState) : Prop :=
  ∀ pl np s, evalList361 L (wffStateToRegs pl np s) = wffStateToRegs pl np (op s)

theorem wffList361_append {L₁ L₂ : List (Fin 361)} {op₁ op₂ op : WffState → WffState}
    (h1 : WffList361 L₁ op₁) (h2 : WffList361 L₂ op₂)
    (heq : (fun s => op₂ (op₁ s)) = op := by rfl) :
    WffList361 (L₁ ++ L₂) op := by
  subst heq; intro pl np s
  rw [evalList361_append, h1, h2]

def rpnCparam2Ge1 (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    { s with param2 := u.1, wffstack := u.2 }
  else s

def rpnCparam3Ge1 (s : WffState) : WffState :=
  if s.axiomcode > 0 then
    let u := cantorUnpair s.wffstack
    { s with param3 := u.1, wffstack := u.2 }
  else s

@[simp]
theorem regCparam2Ge1Op_eval (pl np : ℕ) (s : WffState) :
    regCparam2Ge1Op (wffStateToRegs pl np s) = wffStateToRegs pl np (rpnCparam2Ge1 s) := by
  unfold regCparam2Ge1Op rpnCparam2Ge1
  simp only [wffStateToRegs, reg289Op_eval, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.set_cons_zero, List.set_cons_succ]
  split_ifs <;> rfl

@[simp]
theorem regCparam3Ge1Op_eval (pl np : ℕ) (s : WffState) :
    regCparam3Ge1Op (wffStateToRegs pl np s) = wffStateToRegs pl np (rpnCparam3Ge1 s) := by
  unfold regCparam3Ge1Op rpnCparam3Ge1
  simp only [wffStateToRegs, reg289Op_eval, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.set_cons_zero, List.set_cons_succ]
  split_ifs <;> rfl

def L361_cons : List (Fin 361) := [107, 150, 138, 94, 138, 143]
def L361_304 : List (Fin 361) := [94, 139]
def L361_319 : List (Fin 361) := L361_304 ++ [48]
def L361_320 : List (Fin 361) := L361_304 ++ [92]
def L361_321 : List (Fin 361) := L361_319 ++ [92]
def L361_322 : List (Fin 361) := L361_320 ++ [92]
def L361_392 : List (Fin 361) := L361_321 ++ L361_cons
def L361_329 : List (Fin 361) := L361_cons ++ L361_304 ++ L361_cons
def L361_327 : List (Fin 361) := L361_cons ++ L361_319 ++ L361_cons
def L361_390 : List (Fin 361) := L361_cons ++ L361_320 ++ L361_cons
def L361_325 : List (Fin 361) := L361_cons ++ L361_322 ++ L361_cons
def L361_331 : List (Fin 361) := L361_392 ++ L361_325 ++ L361_392
def L361_323 : List (Fin 361) := L361_392 ++ L361_390 ++ L361_392
def L361_298 : List (Fin 361) := L361_304 ++ [98]
def L361_300 : List (Fin 361) := L361_304 ++ [121, 133]
def L361_302 : List (Fin 361) := L361_304 ++ [124, 135]
def L361_79 : List (Fin 361) := [70]
def L361_81 : List (Fin 361) := [72]
def L361_305 : List (Fin 361) := [93, 99]
def L361_55_58 : List (Fin 361) := [119, 131, 125, 135, 82]
def L361_58_61 : List (Fin 361) := [122, 133, 125, 135, 82]
def L361_97_101 : List (Fin 361) := [148, 122, 133, 83]

theorem wffList361_cons : WffList361 L361_cons rpnCons := by
  intro pl np s
  simp [L361_cons, evalList361, evalOp361, regUnpairGen, regPairOp, wffStateToRegs, rpnCons,
    unpairLoop_zero_zero, pairLoop_eq_cantorPair]

theorem wffList361_304 : WffList361 L361_304 (rpnVk 0) := by
  intro pl np s
  simp [L361_304, evalList361, evalOp361, regPairOp, wffStateToRegs, rpnVk, pairLoop_eq_cantorPair]

theorem wffList361_319 : WffList361 L361_319 (rpnVk 1) := by
  intro pl np s; rw [L361_319, evalList361_append, wffList361_304]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk]

theorem wffList361_320 : WffList361 L361_320 (rpnVk 2) := by
  intro pl np s; rw [L361_320, evalList361_append, wffList361_304]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk]

theorem wffList361_321 : WffList361 L361_321 (rpnVk 3) := by
  intro pl np s; rw [L361_321, evalList361_append, wffList361_319]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk]

theorem wffList361_322 : WffList361 L361_322 (rpnVk 4) := by
  intro pl np s; rw [L361_322, evalList361_append, wffList361_320]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk]

theorem wffList361_392 : WffList361 L361_392 rpnWn :=
  wffList361_append wffList361_321 wffList361_cons (by rfl)

theorem wffList361_329 : WffList361 L361_329 rpnWeq :=
  wffList361_append (wffList361_append wffList361_cons wffList361_304) wffList361_cons (by rfl)

theorem wffList361_327 : WffList361 L361_327 rpnWel :=
  wffList361_append (wffList361_append wffList361_cons wffList361_319) wffList361_cons (by rfl)

theorem wffList361_390 : WffList361 L361_390 rpnWim :=
  wffList361_append (wffList361_append wffList361_cons wffList361_320) wffList361_cons (by rfl)

theorem wffList361_325 : WffList361 L361_325 rpnWal :=
  wffList361_append (wffList361_append wffList361_cons wffList361_322) wffList361_cons (by rfl)

theorem wffList361_331 : WffList361 L361_331 rpnWex :=
  wffList361_append (wffList361_append wffList361_392 wffList361_325) wffList361_392 (by rfl)

theorem wffList361_323 : WffList361 L361_323 rpnWa :=
  wffList361_append (wffList361_append wffList361_392 wffList361_390) wffList361_392 (by rfl)

theorem wffList361_298 : WffList361 L361_298 rpnPar1 := by
  intro pl np s; rw [L361_298, evalList361_append, wffList361_304]
  simp [evalList361, evalOp361, reg299Op, wffStateToRegs, rpnVk, rpnPar1]

theorem wffList361_300 : WffList361 L361_300 rpnPar2 := by
  intro pl np s; rw [L361_300, evalList361_append, wffList361_304]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk, rpnPar2]

theorem wffList361_302 : WffList361 L361_302 rpnPar3 := by
  intro pl np s; rw [L361_302, evalList361_append, wffList361_304]
  simp [evalList361, evalOp361, wffStateToRegs, rpnVk, rpnPar3]

theorem wffList361_79 : WffList361 L361_79 rpnCparam2Ge1 := by
  intro pl np s; simp [L361_79, evalList361, evalOp361]

theorem wffList361_81 : WffList361 L361_81 rpnCparam3Ge1 := by
  intro pl np s; simp [L361_81, evalList361, evalOp361]

theorem wffList361_305 : WffList361 L361_305 rpnSelect := by
  intro pl np s
  simp only [L361_305, evalList361, List.foldl, evalOp361, reg289Op_eval, regSelect1Op361,
    wffStateToRegs, rpnSelect, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.set_cons_zero, List.set_cons_succ]
  cases s.axiomcode <;> rfl

theorem wffList361_55_58 : WffList361 L361_55_58 rpnZf393B6aCheck1 := by
  intro pl np s
  simp only [L361_55_58, evalList361, List.foldl]
  change reg92Op (evalOp361 135 (evalOp361 125 (evalOp361 131 (evalOp361 119 (wffStateToRegs pl np s))))) =
    wffStateToRegs pl np (rpnZf393B6aCheck1 s)
  by_cases h1 : s.param3 = s.param1
  · simp [evalOp361, reg92Op, wffStateToRegs, rpnZf393B6aCheck1, h1]
  · have h2 : s.param1 ≠ s.param3 := Ne.symm h1
    simp [evalOp361, reg92Op, wffStateToRegs, rpnZf393B6aCheck1, h1, h2]

theorem wffList361_58_61 : WffList361 L361_58_61 rpnZf393B6aCheck2 := by
  intro pl np s
  simp only [L361_58_61, evalList361, List.foldl]
  change reg92Op (evalOp361 135 (evalOp361 125 (evalOp361 133 (evalOp361 122 (wffStateToRegs pl np s))))) =
    wffStateToRegs pl np (rpnZf393B6aCheck2 s)
  by_cases h1 : s.param3 = s.param2
  · simp [evalOp361, reg92Op, wffStateToRegs, rpnZf393B6aCheck2, h1]
  · have h2 : s.param2 ≠ s.param3 := Ne.symm h1
    simp [evalOp361, reg92Op, wffStateToRegs, rpnZf393B6aCheck2, h1, h2]

theorem wffList361_97_101 : WffList361 L361_97_101 rpnDetCheck := by
  intro pl np s
  simp only [L361_97_101, evalList361, List.foldl]
  change reg93Op (evalOp361 133 (evalOp361 122 (evalOp361 148 (wffStateToRegs pl np s)))) =
    wffStateToRegs pl np (rpnDetCheck s)
  simp [evalOp361, reg93Op, reg94Op, wffStateToRegs, rpnDetCheck]
  split_ifs <;> rfl

def L361_277 : List (Fin 361) := L361_319 ++ L361_320
theorem wffList361_277 : WffList361 L361_277 wffOp_277 := wffList361_append wffList361_319 wffList361_320
def L361_266 : List (Fin 361) := L361_298 ++ L361_325
theorem wffList361_266 : WffList361 L361_266 wffOp_266 := wffList361_append wffList361_298 wffList361_325
def L361_265 : List (Fin 361) := L361_319 ++ L361_266
theorem wffList361_265 : WffList361 L361_265 wffOp_265 := wffList361_append wffList361_319 wffList361_266
def L361_258 : List (Fin 361) := L361_329 ++ L361_390
theorem wffList361_258 : WffList361 L361_258 wffOp_258 := wffList361_append wffList361_329 wffList361_390
def L361_257 : List (Fin 361) := L361_319 ++ L361_258
theorem wffList361_257 : WffList361 L361_257 wffOp_257 := wffList361_append wffList361_319 wffList361_258
def L361_270 : List (Fin 361) := L361_325 ++ L361_331
theorem wffList361_270 : WffList361 L361_270 wffOp_270 := wffList361_append wffList361_325 wffList361_331
def L361_280 : List (Fin 361) := L361_319 ++ L361_327
theorem wffList361_280 : WffList361 L361_280 wffOp_280 := wffList361_append wffList361_319 wffList361_327
def L361_263 : List (Fin 361) := L361_320 ++ L361_280
theorem wffList361_263 : WffList361 L361_263 wffOp_263 := wffList361_append wffList361_320 wffList361_280
def L361_249 : List (Fin 361) := L361_320 ++ L361_263
theorem wffList361_249 : WffList361 L361_249 wffOp_249 := wffList361_append wffList361_320 wffList361_263
def L361_287 : List (Fin 361) := L361_304 ++ L361_327
theorem wffList361_287 : WffList361 L361_287 wffOp_287 := wffList361_append wffList361_304 wffList361_327
def L361_264 : List (Fin 361) := L361_321 ++ L361_287
theorem wffList361_264 : WffList361 L361_264 wffOp_264 := wffList361_append wffList361_321 wffList361_287
def L361_278 : List (Fin 361) := L361_323 ++ L361_331
theorem wffList361_278 : WffList361 L361_278 wffOp_278 := wffList361_append wffList361_323 wffList361_331
def L361_240 : List (Fin 361) := L361_265 ++ L361_278
theorem wffList361_240 : WffList361 L361_240 wffOp_240 := wffList361_append wffList361_265 wffList361_278
def L361_239 : List (Fin 361) := L361_264 ++ L361_240
theorem wffList361_239 : WffList361 L361_239 wffOp_239 := wffList361_append wffList361_264 wffList361_240
def L361_238 : List (Fin 361) := L361_321 ++ L361_239
theorem wffList361_238 : WffList361 L361_238 wffOp_238 := wffList361_append wffList361_321 wffList361_239
def L361_248 : List (Fin 361) := L361_263 ++ L361_390
theorem wffList361_248 : WffList361 L361_248 wffOp_248 := wffList361_append wffList361_263 wffList361_390
def L361_281 : List (Fin 361) := L361_390 ++ L361_305
theorem wffList361_281 : WffList361 L361_281 wffOp_281 := wffList361_append wffList361_390 wffList361_305
def L361_267 : List (Fin 361) := L361_281 ++ L361_319
theorem wffList361_267 : WffList361 L361_267 wffOp_267 := wffList361_append wffList361_281 wffList361_319
def L361_285 : List (Fin 361) := L361_320 ++ L361_321
theorem wffList361_285 : WffList361 L361_285 wffOp_285 := wffList361_append wffList361_320 wffList361_321
def L361_245 : List (Fin 361) := L361_267 ++ L361_285
theorem wffList361_245 : WffList361 L361_245 wffOp_245 := wffList361_append wffList361_267 wffList361_285
def L361_247 : List (Fin 361) := L361_327 ++ L361_264
theorem wffList361_247 : WffList361 L361_247 wffOp_247 := wffList361_append wffList361_327 wffList361_264
def L361_272 : List (Fin 361) := L361_390 ++ L361_325
theorem wffList361_272 : WffList361 L361_272 wffOp_272 := wffList361_append wffList361_390 wffList361_325
def L361_283 : List (Fin 361) := L361_305 ++ L361_298
theorem wffList361_283 : WffList361 L361_283 wffOp_283 := wffList361_append wffList361_305 wffList361_298
def L361_242 : List (Fin 361) := L361_270 ++ L361_283
theorem wffList361_242 : WffList361 L361_242 wffOp_242 := wffList361_append wffList361_270 wffList361_283
def L361_241 : List (Fin 361) := L361_248 ++ L361_242
theorem wffList361_241 : WffList361 L361_241 wffOp_241 := wffList361_append wffList361_248 wffList361_242
def L361_274 : List (Fin 361) := L361_390 ++ L361_298
theorem wffList361_274 : WffList361 L361_274 wffOp_274 := wffList361_append wffList361_390 wffList361_298
def L361_268 : List (Fin 361) := L361_390 ++ L361_281
theorem wffList361_268 : WffList361 L361_268 wffOp_268 := wffList361_append wffList361_390 wffList361_281
def L361_279 : List (Fin 361) := L361_298 ++ L361_300
theorem wffList361_279 : WffList361 L361_279 wffOp_279 := wffList361_append wffList361_298 wffList361_300
def L361_246 : List (Fin 361) := L361_268 ++ L361_279
theorem wffList361_246 : WffList361 L361_246 wffOp_246 := wffList361_append wffList361_268 wffList361_279
def L361_284 : List (Fin 361) := L361_298 ++ L361_302
theorem wffList361_284 : WffList361 L361_284 wffOp_284 := wffList361_append wffList361_298 wffList361_302
def L361_286 : List (Fin 361) := L361_329 ++ L361_284
theorem wffList361_286 : WffList361 L361_286 wffOp_286 := wffList361_append wffList361_329 wffList361_284
def L361_243 : List (Fin 361) := L361_246 ++ L361_286
theorem wffList361_243 : WffList361 L361_243 wffOp_243 := wffList361_append wffList361_246 wffList361_286
def L361_273 : List (Fin 361) := L361_300 ++ L361_302
theorem wffList361_273 : WffList361 L361_273 wffOp_273 := wffList361_append wffList361_300 wffList361_302
def L361_244 : List (Fin 361) := L361_327 ++ L361_246
theorem wffList361_244 : WffList361 L361_244 wffOp_244 := wffList361_append wffList361_327 wffList361_246
def L361_282 : List (Fin 361) := L361_302 ++ L361_298
theorem wffList361_282 : WffList361 L361_282 wffOp_282 := wffList361_append wffList361_302 wffList361_298
def L361_230 : List (Fin 361) := L361_329 ++ L361_282
theorem wffList361_230 : WffList361 L361_230 wffOp_230 := wffList361_append wffList361_329 wffList361_282
def L361_229 : List (Fin 361) := L361_244 ++ L361_230
theorem wffList361_229 : WffList361 L361_229 wffOp_229 := wffList361_append wffList361_244 wffList361_230
def L361_228 : List (Fin 361) := L361_273 ++ L361_229
theorem wffList361_228 : WffList361 L361_228 wffOp_228 := wffList361_append wffList361_273 wffList361_229
def L361_227 : List (Fin 361) := L361_327 ++ L361_228
theorem wffList361_227 : WffList361 L361_227 wffOp_227 := wffList361_append wffList361_327 wffList361_228
def L361_226 : List (Fin 361) := L361_243 ++ L361_227
theorem wffList361_226 : WffList361 L361_226 wffOp_226 := wffList361_append wffList361_243 wffList361_227
def L361_271 : List (Fin 361) := L361_325 ++ L361_390
theorem wffList361_271 : WffList361 L361_271 wffOp_271 := wffList361_append wffList361_325 wffList361_390
def L361_254 : List (Fin 361) := L361_279 ++ L361_327
theorem wffList361_254 : WffList361 L361_254 wffOp_254 := wffList361_append wffList361_279 wffList361_327
def L361_253 : List (Fin 361) := L361_283 ++ L361_273
theorem wffList361_253 : WffList361 L361_253 wffOp_253 := wffList361_append wffList361_283 wffList361_273
def L361_259 : List (Fin 361) := L361_284 ++ L361_325
theorem wffList361_259 : WffList361 L361_259 wffOp_259 := wffList361_append wffList361_284 wffList361_325
def L361_237 : List (Fin 361) := L361_283 ++ L361_279
theorem wffList361_237 : WffList361 L361_237 wffOp_237 := wffList361_append wffList361_283 wffList361_279
def L361_236 : List (Fin 361) := L361_271 ++ L361_237
theorem wffList361_236 : WffList361 L361_236 wffOp_236 := wffList361_append wffList361_271 wffList361_237
def L361_235 : List (Fin 361) := L361_259 ++ L361_236
theorem wffList361_235 : WffList361 L361_235 wffOp_235 := wffList361_append wffList361_259 wffList361_236
def L361_234 : List (Fin 361) := L361_300 ++ L361_235
theorem wffList361_234 : WffList361 L361_234 wffOp_234 := wffList361_append wffList361_300 wffList361_235
def L361_233 : List (Fin 361) := L361_325 ++ L361_234
theorem wffList361_233 : WffList361 L361_233 wffOp_233 := wffList361_append wffList361_325 wffList361_234
def L361_232 : List (Fin 361) := L361_325 ++ L361_233
theorem wffList361_232 : WffList361 L361_232 wffOp_232 := wffList361_append wffList361_325 wffList361_233
def L361_231 : List (Fin 361) := L361_253 ++ L361_232
theorem wffList361_231 : WffList361 L361_231 wffOp_231 := wffList361_append wffList361_253 wffList361_232
def L361_275 : List (Fin 361) := L361_320 ++ L361_304
theorem wffList361_275 : WffList361 L361_275 wffOp_275 := wffList361_append wffList361_320 wffList361_304
def L361_252 : List (Fin 361) := L361_323 ++ L361_325
theorem wffList361_252 : WffList361 L361_252 wffOp_252 := wffList361_append wffList361_323 wffList361_325
def L361_251 : List (Fin 361) := L361_390 ++ L361_252
theorem wffList361_251 : WffList361 L361_251 wffOp_251 := wffList361_append wffList361_390 wffList361_252
def L361_250 : List (Fin 361) := L361_327 ++ L361_251
theorem wffList361_250 : WffList361 L361_250 wffOp_250 := wffList361_append wffList361_327 wffList361_251
def wffOp361_276 (s : WffState) : WffState := rpnCparam3Ge1 (rpnSelect s)
def L361_276 : List (Fin 361) := L361_305 ++ L361_81
theorem wffList361_276 : WffList361 L361_276 wffOp361_276 := wffList361_append wffList361_305 wffList361_81
def L361_260 : List (Fin 361) := L361_304 ++ L361_280
theorem wffList361_260 : WffList361 L361_260 wffOp_260 := wffList361_append wffList361_304 wffList361_280
def L361_262 : List (Fin 361) := L361_304 ++ L361_329
theorem wffList361_262 : WffList361 L361_262 wffOp_262 := wffList361_append wffList361_304 wffList361_329
def L361_261 : List (Fin 361) := L361_319 ++ L361_262
theorem wffList361_261 : WffList361 L361_261 wffOp_261 := wffList361_append wffList361_319 wffList361_262

def L361_13_21 : List (Fin 361) := L361_304 ++ L361_321 ++ L361_277 ++ L361_265 ++ L361_320 ++ L361_257 ++ L361_270 ++ L361_325
theorem wffList361_13_21 : WffList361 L361_13_21 wffSpineOp_13_21 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_304) wffList361_321) wffList361_277) wffList361_265) wffList361_320) wffList361_257) wffList361_270) wffList361_325
def L361_21_29 : List (Fin 361) := L361_319 ++ L361_249 ++ L361_238 ++ L361_390 ++ L361_238 ++ L361_248 ++ L361_323 ++ L361_270
theorem wffList361_21_29 : WffList361 L361_21_29 wffSpineOp_21_29 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_319) wffList361_249) wffList361_238) wffList361_390) wffList361_238) wffList361_248) wffList361_323) wffList361_270
def L361_29_37 : List (Fin 361) := L361_245 ++ L361_321 ++ L361_320 ++ L361_247 ++ L361_272 ++ L361_241 ++ L361_392 ++ L361_298
theorem wffList361_29_37 : WffList361 L361_29_37 wffSpineOp_29_37 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_245) wffList361_321) wffList361_320) wffList361_247) wffList361_272) wffList361_241) wffList361_392) wffList361_298
def L361_37_45 : List (Fin 361) := L361_274 ++ L361_245 ++ L361_285 ++ L361_247 ++ L361_278 ++ L361_241 ++ L361_298 ++ L361_392
theorem wffList361_37_45 : WffList361 L361_37_45 wffSpineOp_37_45 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_274) wffList361_245) wffList361_285) wffList361_247) wffList361_278) wffList361_241) wffList361_298) wffList361_392
def L361_45_55 : List (Fin 361) := L361_300 ++ L361_226 ++ L361_300 ++ L361_329 ++ L361_271 ++ L361_254 ++ L361_302 ++ L361_254 ++ L361_271 ++ L361_323
theorem wffList361_45_55 : WffList361 L361_45_55 wffSpineOp_45_55 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_300) wffList361_226) wffList361_300) wffList361_329) wffList361_271) wffList361_254) wffList361_302) wffList361_254) wffList361_271) wffList361_323
def L361_55_65 : List (Fin 361) := L361_55_58 ++ L361_58_61 ++ L361_231 ++ L361_329 ++ L361_331 ++ L361_253
theorem wffList361_55_65 : WffList361 L361_55_65 wffSpineOp_55_65 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_55_58) wffList361_58_61) wffList361_231) wffList361_329) wffList361_331) wffList361_253
def L361_65_73 : List (Fin 361) := L361_272 ++ L361_279 ++ L361_325 ++ L361_259 ++ L361_243 ++ L361_329 ++ L361_273 ++ L361_329
theorem wffList361_65_73 : WffList361 L361_65_73 wffSpineOp_65_73 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_272) wffList361_279) wffList361_325) wffList361_259) wffList361_243) wffList361_329) wffList361_273) wffList361_329
def L361_73_81 : List (Fin 361) := L361_226 ++ L361_327 ++ L361_302 ++ L361_300 ++ L361_244 ++ L361_390 ++ L361_273 ++ L361_274
theorem wffList361_73_81 : WffList361 L361_73_81 wffSpineOp_73_81 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_226) wffList361_327) wffList361_302) wffList361_300) wffList361_244) wffList361_390) wffList361_273) wffList361_274
def L361_81_89 : List (Fin 361) := L361_302 ++ L361_390 ++ L361_268 ++ L361_320 ++ L361_275 ++ L361_327 ++ L361_248 ++ L361_263
theorem wffList361_81_89 : WffList361 L361_81_89 wffSpineOp_81_89 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_302) wffList361_390) wffList361_268) wffList361_320) wffList361_275) wffList361_327) wffList361_248) wffList361_263
abbrev wffSpineOp361_89_93 (s : WffState) : WffState := wffOp_257 ((rpnVk 0) (wffOp_250 (wffOp_275 s)))
def L361_89_93 : List (Fin 361) := L361_275 ++ L361_250 ++ L361_304 ++ L361_257
theorem wffList361_89_93 : WffList361 L361_89_93 wffSpineOp361_89_93 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_275) wffList361_250) wffList361_304) wffList361_257
abbrev wffSpineOp361_103_106 (s : WffState) : WffState := rpnPar2 (wffOp_270 (wffOp_231 s))
def L361_103_106 : List (Fin 361) := L361_231 ++ L361_270 ++ L361_300
theorem wffList361_103_106 : WffList361 L361_103_106 wffSpineOp361_103_106 :=
  wffList361_append (wffList361_append (wffList361_231) wffList361_270) wffList361_300
def L361_106_114 : List (Fin 361) := L361_267 ++ L361_260 ++ L361_304 ++ L361_260 ++ L361_249 ++ L361_319 ++ L361_277 ++ L361_327
theorem wffList361_106_114 : WffList361 L361_106_114 wffSpineOp_106_114 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_267) wffList361_260) wffList361_304) wffList361_260) wffList361_249) wffList361_319) wffList361_277) wffList361_327
abbrev wffSpineOp361_114_122 (s : WffState) : WffState := wffOp_278 (wffOp_272 (wffOp_278 (wffOp_250 (wffOp_277 (wffOp_261 (rpnWim (wffOp_261 s)))))))
def L361_114_122 : List (Fin 361) := L361_261 ++ L361_390 ++ L361_261 ++ L361_277 ++ L361_250 ++ L361_278 ++ L361_272 ++ L361_278
theorem wffList361_114_122 : WffList361 L361_114_122 wffSpineOp361_114_122 :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_261) wffList361_390) wffList361_261) wffList361_277) wffList361_250) wffList361_278) wffList361_272) wffList361_278
abbrev wffSpineOp361_tail_gd (s : WffState) : WffState := rpnSelect (rpnDetCheck (rpnWim (wffOp_282 (rpnCparam2Ge1 (rpnSelect (wffOp_259 (wffOp361_276 s)))))))
def L361_tail_gd : List (Fin 361) := L361_276 ++ L361_259 ++ L361_305 ++ L361_79 ++ L361_282 ++ L361_390 ++ L361_97_101 ++ L361_305
theorem wffList361_tail_gd : WffList361 L361_tail_gd wffSpineOp361_tail_gd :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_276) wffList361_259) wffList361_305) wffList361_79) wffList361_282) wffList361_390) wffList361_97_101) wffList361_305

def rpnClauseGEN_ge1 (s : WffState) : WffState :=
  rpnSelect (rpnWal (rpnPar3 (rpnPar1 (rpnCparam3Ge1 s))))

def rpnClauseDET_ge1 (s : WffState) : WffState :=
  rpnSelect (rpnDetCheck (rpnWim (rpnPar1 (rpnPar3 (rpnCparam2Ge1 s)))))

def rpnZf361AllClausesOp (s : WffState) : WffState :=
  let s0 := rpnVk 0 s
  rpnClauseDET_ge1 (rpnClauseGEN_ge1 (rpnClauseINF (rpnClauseB6c (rpnClauseB6b
    (rpnClauseEXT (rpnClauseB1 (rpnClauseB8c (rpnClauseB8b (rpnClauseB8a
      (rpnClauseB4 (rpnClauseB7 (rpnClauseB6b (rpnZf393ClauseB6a (rpnClauseB8b
        (rpnClauseB3 (rpnClauseUNI (rpnClauseB2 (rpnClausePOW (rpnClauseREP s0)))))))))))))))))))

def rpnZf361AllClauses (top stk ac p1 p2 p3 : ℕ) : WffState :=
  rpnZf361AllClausesOp ⟨top, stk, ac, p1, p2, p3⟩

def L361_13_123 : List (Fin 361) := L361_13_21 ++ L361_21_29 ++ L361_29_37 ++ L361_37_45 ++ L361_45_55 ++ L361_55_65 ++ L361_65_73 ++ L361_73_81 ++ L361_81_89 ++ L361_89_93 ++ L361_103_106 ++ L361_106_114 ++ L361_114_122 ++ L361_tail_gd

theorem wffList361_13_123 : WffList361 L361_13_123 rpnZf361AllClausesOp :=
  wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_append (wffList361_13_21) wffList361_21_29) wffList361_29_37) wffList361_37_45) wffList361_45_55) wffList361_55_65) wffList361_65_73) wffList361_73_81) wffList361_81_89) wffList361_89_93) wffList361_103_106) wffList361_106_114) wffList361_114_122) wffList361_tail_gd

set_option maxHeartbeats 0 in
-- Equality between the 2,889-leaf flattened call tree and the decomposed header + spine list.
theorem tree361_flat_eq :
    tree361.flat.dropLast = header361 ++ L361_13_123 := by
  decide

@[simp]
theorem rpnClauseGEN_ge1_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClauseGEN_ge1 ⟨top, stk, ac, p1, p2, p3⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨zfAll p1 u.1, u.2, ac - 1, p1, p2, u.1⟩
      else ⟨top, stk, 0, p1, p2, p3⟩ := by
  cases ac with
  | zero =>
    simp [rpnClauseGEN_ge1, rpnCparam3Ge1, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk]
  | succ ac' =>
    simp [rpnClauseGEN_ge1, rpnCparam3Ge1, rpnPar1, rpnPar3, rpnWal, rpnSelect, rpnCons, rpnVk,
      zfAll]

@[simp]
theorem rpnClauseDET_ge1_eval (top stk ac p1 p2 p3 : ℕ) :
    rpnClauseDET_ge1 ⟨top, stk, ac, p1, p2, p3⟩ =
      if ac > 0 then
        let u := cantorUnpair stk
        ⟨if zfImp p3 p1 = u.1 then p1 else 0, u.2, ac - 1, p1, u.1, p3⟩
      else ⟨top, stk, 0, p1, p2, p3⟩ := by
  cases ac with
  | zero =>
    simp [rpnClauseDET_ge1, rpnCparam2Ge1, rpnPar3, rpnPar1, rpnWim, rpnDetCheck, rpnSelect,
      rpnCons, rpnVk]
  | succ ac' =>
    simp only [rpnClauseDET_ge1, rpnCparam2Ge1, rpnPar3, rpnPar1, rpnWim, rpnDetCheck, rpnSelect,
      rpnCons, rpnVk, zfImp, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
      cantorUnpair_cantorPair]
    by_cases h : cantorPair (cantorPair p3 p1) 2 = (cantorUnpair stk).1 <;> simp [h]

def zf361ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) : ℕ × ℕ :=
  let stk0 := cantorPair topwff wffstack
  match ac with
  | 0 => (0, stk0)
  | 1 => (axRep p1, stk0)
  | 2 => (axPow, stk0)
  | 3 => (axB2 p1, stk0)
  | 4 => (axUni, stk0)
  | 5 => (axB3 p1 p2, stk0)
  | 6 => (axB8b p1 p2 p3, stk0)
  | 7 => if p1 = p3 ∨ p2 = p3 then (0, stk0) else (axB6a p1 p2 p3, stk0)
  | 8 => (axB6b p1 p2 p3, stk0)
  | 9 => (axB7 p1 p2, stk0)
  | 10 => (axB4 p1 p2 p3, stk0)
  | 11 => (axB8a p1 p2 p3, stk0)
  | 12 => (axB8b p1 p2 p3, stk0)
  | 13 => (axB8c p1 p2 p3, stk0)
  | 14 => (axB1 p1 p2 p3, stk0)
  | 15 => (axExt, stk0)
  | 16 => (axB6b p1 p2 p3, stk0)
  | 17 => (axB6c p1 p2, stk0)
  | 18 => (axInf, stk0)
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
theorem rpnZf361AllClauses_eq_zf361ClauseDispatch (topwff wffstack ac p1 p2 p3 : ℕ) :
    let out := rpnZf361AllClauses topwff wffstack ac p1 p2 p3
    (out.topwff, out.wffstack) = zf361ClauseDispatch topwff wffstack ac p1 p2 p3 := by
  unfold rpnZf361AllClauses rpnZf361AllClausesOp zf361ClauseDispatch
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  all_goals (simp [rpnVk]; try (split_ifs <;> rfl))

def zf361MainNext (c : ZfMainCfg) : ZfMainCfg :=
  let pl1 := if c.prooflist = 0 then c.nextproof else c.prooflist - 1
  let np' := if c.prooflist = 0 then c.nextproof + 1 else c.nextproof
  let u1 := cantorUnpair pl1
  let u2 := cantorUnpair u1.2
  let u3 := cantorUnpair u2.2
  let u4 := cantorUnpair u3.2
  let res := zf361ClauseDispatch c.topwff c.wffstack u1.1 u2.1 u3.1 u4.1
  ⟨u4.2, np', res.1, res.2⟩

def zf361MainStep (c : ZfMainCfg) : Option ZfMainCfg :=
  let c' := zf361MainNext c
  if c'.topwff = 1 then none else some c'

def zf361MainNSteps : ℕ → ZfMainCfg → Option ZfMainCfg
  | 0, c => some c
  | n + 1, c => (zf361MainStep c).bind (zf361MainNSteps n)

def Zf361MainHalts : Prop :=
  ∃ n c, zf361MainNSteps n zfMainInit = some c ∧ zf361MainStep c = none

theorem header361_eval_aux (pl np top stk ac0 p1_0 p2_0 p3_0 : ℕ) :
    let prooflist₁ := if pl = 0 then np else pl - 1
    let nextproof' := if pl = 0 then np + 1 else np
    let u1 := cantorUnpair prooflist₁
    let u2 := cantorUnpair u1.2
    let u3 := cantorUnpair u2.2
    let u4 := cantorUnpair u3.2
    evalList361 header361 [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0, 0] =
      wffStateToRegs u4.2 nextproof' ⟨top, stk, u1.1, u2.1, u3.1, u4.1⟩ := by
  intro prooflist₁ nextproof' u1 u2 u3 u4
  have hhead : evalList361 [84, 114, 117] [pl, np, top, stk, ac0, p1_0, p2_0, p3_0, 0, 0, 0] =
      [prooflist₁, nextproof', top, stk, 0, 0, p2_0, p3_0, 0, 0, 0] := by
    by_cases hpl : pl = 0 <;>
      simp [evalList361, evalOp361, reg95Op, reg97Op, prooflist₁, nextproof', hpl]
  have hsplit : header361 = [84, 114, 117] ++ [106, 141, 127, 106, 141, 131, 106, 141, 71, 106, 141, 73] := rfl
  rw [hsplit, evalList361_append, hhead]
  simp [evalList361, evalOp361, regUnpairGen, unpairLoop_zero_zero, wffStateToRegs,
    u1, u2, u3, u4]

theorem header361_eval {regs : List ℕ} (hInv : RegsInv regs) :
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
    evalList361 header361 regs =
      wffStateToRegs prooflist' nextproof' ⟨regs.getD 2 0, regs.getD 3 0, ac, p1, p2, p3⟩ := by
  intro prooflist₁ nextproof' u1 ac u2 p1 u3 p2 u4 p3 prooflist'
  conv_lhs => rw [regs_eq_of_regsInv hInv]
  exact header361_eval_aux _ _ _ _ _ _ _ _

theorem spine_body_eval_361 (regs : List ℕ) (hInv : RegsInv regs) :
    ∃ s ≥ 1, ∃ regs' : List ℕ,
      zf361LogNSteps s ⟨[], regs⟩ = some ⟨List.replicate 2 1, regs'⟩ ∧
      RegsInv regs' ∧
      regsToMainCfg regs' = zf361MainNext (regsToMainCfg regs) := by
  obtain ⟨s, hsteps, _⟩ := BTree361.eval_rightmost tree361 tree361_rightmostOk [] rfl regs hInv.1
  rw [tree361_rightDepth, tree361_flat_eq] at hsteps
  have htrim2 : trimZeros ([] ++ List.replicate 2 (1 : Fin 2)) = List.replicate 2 1 := rfl
  rw [htrim2] at hsteps
  have hs_pos : 1 ≤ s := by
    cases s with
    | zero => simp [zf361LogNSteps, trimZeros, Zf393.dropLeadingZeros] at hsteps
    | succ s' => omega
  rw [evalList361_append, header361_eval hInv, wffList361_13_123] at hsteps
  refine ⟨s, hs_pos, _, hsteps, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  let pl1 := if regs.getD 0 0 = 0 then regs.getD 1 0 else regs.getD 0 0 - 1
  let ac := (cantorUnpair pl1).1
  let u2 := cantorUnpair (cantorUnpair pl1).2
  let p1 := u2.1
  let u3 := cantorUnpair u2.2
  let p2 := u3.1
  let p3 := (cantorUnpair u3.2).1
  have h := rpnZf361AllClauses_eq_zf361ClauseDispatch (regs.getD 2 0) (regs.getD 3 0) ac p1 p2 p3
  dsimp only [rpnZf361AllClauses] at h
  rw [Prod.mk.injEq] at h
  have hcfg : ∀ pl np st,
      regsToMainCfg (wffStateToRegs pl np st) = ⟨pl, np, st.topwff, st.wffstack⟩ :=
    fun _ _ _ => rfl
  rw [hcfg, h.1, h.2]
  rfl

/-! ### 5.4 Halt Check (`main().123` at `List.replicate 2 1`) & Constructive `ZFInconsistent` Equivalence -/

theorem walkReach361_main123 : walkReach361 360 (List.replicate 2 1) = some 88 := by decide
theorem walkReach361_main124 : walkReach361 360 (List.replicate 3 1) = some 89 := by decide

theorem evalStack361_main123 :
    evalStack361 (List.replicate 2 1) = .decnz 2 (List.replicate 3 1) [] := by
  have h := evalStack361_leaf0 walkReach361_main123 (by decide) rfl (by decide)
  rw [retStack_replicate_one] at h
  simpa [isLeafInc361, logLeafReg361, List.replicate_succ'] using h

theorem evalStack361_main124 :
    evalStack361 (List.replicate 3 1) =
      .decnz 2 (List.replicate 3 1 ++ [0] ++ [1]) (List.replicate 4 1) := by
  have h90 : walkReach361 360 (List.replicate 3 1 ++ [0]) = some 90 :=
    walkReach361_snoc walkReach361_main124 (by decide) rfl
  have h := evalStack361_leaf0 h90 (by decide) rfl (by decide)
  rw [← evalStack361_trimZeros (List.replicate 3 1 ++ [0]), trimZeros_append_zero,
    trimZeros_replicate_one, retStack_append_zero] at h
  simpa [isLeafInc361, logLeafReg361, List.replicate_succ'] using h

theorem evalStack361_main125 : evalStack361 (List.replicate 4 1) = .halt := by decide

theorem evalStack361_91_break :
    evalStack361 (List.replicate 3 1 ++ [0] ++ [1] ++ [1]) = .jump [] := by
  have h90 : walkReach361 360 (List.replicate 3 1 ++ [0]) = some 90 :=
    walkReach361_snoc walkReach361_main124 (by decide) rfl
  have h91 : walkReach361 360 (List.replicate 3 1 ++ [0] ++ [1]) = some 91 :=
    walkReach361_snoc h90 (by decide) rfl
  have hev := evalStack361_break1 (k := 1) (by decide) h91 (by decide) rfl
  have hpop : (popBreakRev 1 (List.replicate 3 (1 : Fin 2) ++ [0] ++ [1]).reverse).reverse = [] := by decide
  rw [hev, hpop]

theorem halt_check_eval_361 (regs : List ℕ) (hlen : regs.length = 11) :
    (regs.getD 2 0 = 1 →
      ∃ s ch, zf361LogNSteps s ⟨List.replicate 2 1, regs⟩ = some ch ∧ zf361LogStep ch = none) ∧
    (regs.getD 2 0 ≠ 1 →
      ∃ s ≥ 1, zf361LogNSteps s ⟨List.replicate 2 1, regs⟩ = some ⟨[], regs⟩) := by
  constructor
  · intro h1
    have hstep1 := zf361LogStep_of_decnz_succ evalStack361_main123 h1
    have hz : (regs.set 2 0).getD 2 0 = 0 := getD_set_self regs 2 0 (by omega)
    have hstep2 := zf361LogStep_of_decnz_zero evalStack361_main124 hz
    have hhalt : zf361LogStep ⟨List.replicate 4 1, regs.set 2 0⟩ = none := by
      unfold zf361LogStep; dsimp only; rw [evalStack361_main125]
    exact ⟨2, ⟨List.replicate 4 1, regs.set 2 0⟩,
      step_zf361LogNSteps hstep1 (zf361LogStep_one hstep2), hhalt⟩
  · intro hne1
    rcases hv : regs.getD 2 0 with _ | _ | v
    · exact ⟨1, le_refl 1, zf361LogStep_one (zf361LogStep_of_decnz_zero evalStack361_main123 hv)⟩
    · exact absurd hv hne1
    · have hstep1 := zf361LogStep_of_decnz_succ evalStack361_main123 hv
      have hv1 : (regs.set 2 (v + 1)).getD 2 0 = v + 1 := getD_set_self regs 2 (v + 1) (by omega)
      have hstep2 := zf361LogStep_of_decnz_succ evalStack361_main124 hv1
      rw [List.set_set] at hstep2
      have h90 : walkReach361 360 (List.replicate 3 1 ++ [0]) = some 90 :=
        walkReach361_snoc walkReach361_main124 (by decide) rfl
      have h91 : walkReach361 360 (List.replicate 3 1 ++ [0] ++ [1]) = some 91 :=
        walkReach361_snoc h90 (by decide) rfl
      have h92 : walkReach361 360 (List.replicate 3 1 ++ [0] ++ [1] ++ [0]) = some 92 :=
        walkReach361_snoc h91 (by decide) rfl
      obtain ⟨s₃, hs₃, hsteps3, _⟩ := subEval361_92 (List.replicate 3 1 ++ [0] ++ [1] ++ [0]) h92
        (regs.set 2 v) (by simp [hlen])
      rw [trimZeros_append_zero, trimZeros_append_one, retStack_append_zero] at hsteps3
      dsimp only at hsteps3
      rw [getD_set_self regs 2 v (by omega), List.set_set, set_eq_self_of_getD_eq hv] at hsteps3
      have hstep4 := zf361LogStep_of_jump (regs := regs) evalStack361_91_break
      exact ⟨s₃ + 3, by omega, step_zf361LogNSteps hstep1
        (step_zf361LogNSteps hstep2 (zf361LogNSteps_bind_eq hsteps3 (zf361LogStep_one hstep4)))⟩

theorem main_iter_sim_361 {regs : List ℕ} (hInv : RegsInv regs) :
    match zf361MainStep (regsToMainCfg regs) with
    | none =>
      ∃ s ch, zf361LogNSteps s ⟨[], regs⟩ = some ch ∧ zf361LogStep ch = none
    | some c' =>
      ∃ s ≥ 1, ∃ regs' : List ℕ,
        zf361LogNSteps s ⟨[], regs⟩ = some ⟨[], regs'⟩ ∧
        RegsInv regs' ∧
        regsToMainCfg regs' = c' := by
  obtain ⟨s₁, hs₁, regs', hsteps₁, hInv', hnext⟩ := spine_body_eval_361 regs hInv
  have htop_eq : (zf361MainNext (regsToMainCfg regs)).topwff = regs'.getD 2 0 := by
    rw [← hnext]; rfl
  have hhalt := halt_check_eval_361 regs' hInv'.1
  unfold zf361MainStep
  by_cases h1 : (zf361MainNext (regsToMainCfg regs)).topwff = 1
  · simp only [h1, ↓reduceIte]
    rw [htop_eq] at h1
    obtain ⟨s₂, ch, hsteps₂, hnone⟩ := hhalt.1 h1
    exact ⟨s₁ + s₂, ch, zf361LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩
  · simp only [h1, ↓reduceIte]
    rw [htop_eq] at h1
    obtain ⟨s₂, hs₂, hsteps₂⟩ := hhalt.2 h1
    exact ⟨s₁ + s₂, by omega, regs', zf361LogNSteps_bind_eq hsteps₁ hsteps₂, hInv', hnext⟩

theorem zf361MainNSteps_sim_361 :
    ∀ (n : ℕ) {regs : List ℕ} {c_end : ZfMainCfg},
      RegsInv regs →
      zf361MainNSteps n (regsToMainCfg regs) = some c_end →
      ∃ s regs_end,
        zf361LogNSteps s ⟨[], regs⟩ = some ⟨[], regs_end⟩ ∧
        RegsInv regs_end ∧
        regsToMainCfg regs_end = c_end := by
  intro n; induction n with
  | zero =>
    intro regs c_end hInv hn; injection hn with hn'; subst hn'
    exact ⟨0, regs, rfl, hInv, rfl⟩
  | succ n ih =>
    intro regs c_end hInv hn
    unfold zf361MainNSteps at hn
    have hiter := main_iter_sim_361 hInv
    rcases hs : zf361MainStep (regsToMainCfg regs) with _ | c₁
    · rw [hs] at hn; cases hn
    · rw [hs] at hiter; rw [hs, Option.bind_some] at hn
      obtain ⟨s₁, _, regs₁, hsteps₁, hInv₁, hc₁⟩ := hiter
      rw [← hc₁] at hn
      obtain ⟨s₂, regs_end, hsteps₂, hInv_end, hc_end⟩ := ih hInv₁ hn
      exact ⟨s₁ + s₂, regs_end, zf361LogNSteps_bind_eq hsteps₁ hsteps₂, hInv_end, hc_end⟩

theorem zf361MainHalts_of_zf361LogNSteps_halt :
    ∀ (N : ℕ) {regs : List ℕ} {ch : ZfLogCfg},
      RegsInv regs →
      zf361LogNSteps N ⟨[], regs⟩ = some ch →
      zf361LogStep ch = none →
      ∃ n cm, zf361MainNSteps n (regsToMainCfg regs) = some cm ∧ zf361MainStep cm = none := by
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro regs ch hInv hN hnone
    have hiter := main_iter_sim_361 hInv
    rcases hs : zf361MainStep (regsToMainCfg regs) with _ | c'
    · exact ⟨0, regsToMainCfg regs, rfl, hs⟩
    · rw [hs] at hiter
      obtain ⟨s, hs_pos, regs', hsteps, hInv', hc'⟩ := hiter
      have hle : s ≤ N := by
        by_contra hlt
        have hgt : 1 ≤ s - N := by omega
        have hsplit : s = N + (s - N) := by omega
        rw [hsplit, zf361LogNSteps_add, hN, Option.bind_some,
          zf361LogNSteps_of_halt hnone hgt] at hsteps
        cases hsteps
      have hsplit : N = s + (N - s) := by omega
      rw [hsplit, zf361LogNSteps_add, hsteps, Option.bind_some] at hN
      obtain ⟨n, cm, hn, hcm_none⟩ := ih (N - s) (by omega) hInv' hN hnone
      rw [hc'] at hn
      exact ⟨n + 1, cm, by simp [zf361MainNSteps, hs, hn], hcm_none⟩

theorem zf361RegHalts_iff_zf361MainHalts :
    Zf361RegHalts ↔ Zf361MainHalts := by
  rw [zf361RegHalts_iff_zf361LogHalts]
  have hInit_cfg : regsToMainCfg zfLogInit.regs = zfMainInit := rfl
  constructor
  · rintro ⟨N, ch, hN, hnone⟩
    obtain ⟨n, cm, hn, hcm_none⟩ := zf361MainHalts_of_zf361LogNSteps_halt N regsInv_init hN hnone
    rw [hInit_cfg] at hn
    exact ⟨n, cm, hn, hcm_none⟩
  · rintro ⟨n, cm, hn, hcm_none⟩
    rw [← hInit_cfg] at hn
    obtain ⟨s₁, regs_end, hsteps₁, hInv_end, hc_end⟩ := zf361MainNSteps_sim_361 n regsInv_init hn
    have hiter := main_iter_sim_361 hInv_end
    rw [hc_end, hcm_none] at hiter
    obtain ⟨s₂, ch, hsteps₂, hnone⟩ := hiter
    exact ⟨s₁ + s₂, ch, zf361LogNSteps_bind_eq hsteps₁ hsteps₂, hnone⟩

/-! ### 5.5 Soundness & Completeness of `Zf361MainHalts` for `ZFInconsistent` -/

theorem zf361MainNSteps_add (m n : ℕ) (c : ZfMainCfg) :
    zf361MainNSteps (m + n) c = (zf361MainNSteps m c).bind (zf361MainNSteps n) := by
  induction m generalizing c with
  | zero => simp [zf361MainNSteps]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [zf361MainNSteps]
    rcases zf361MainStep c with _ | c'
    · rfl
    · exact ih c'

theorem zf361MainNSteps_bind_eq {m n : ℕ} {c₁ c₂ c₃ : ZfMainCfg}
    (h1 : zf361MainNSteps m c₁ = some c₂) (h2 : zf361MainNSteps n c₂ = some c₃) :
    zf361MainNSteps (m + n) c₁ = some c₃ := by
  rw [zf361MainNSteps_add, h1, Option.bind_some, h2]

theorem zf361ClauseDispatch_preserves_provable {topwff wffstack : ℕ}
    (h : StackAllZfProvable topwff wffstack) (ac p1 p2 p3 : ℕ) :
    let res := zf361ClauseDispatch topwff wffstack ac p1 p2 p3
    StackAllZfProvable res.1 res.2 := by
  have hmoot : ZFProvable 0 := ZFProvable.moot
  have hpush0 : StackAllZfProvable 0 (cantorPair topwff wffstack) := h.push hmoot
  rcases ac with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ac
  · exact hpush0
  · exact h.push (ZFProvable.rep p1)
  · exact h.push ZFProvable.pow
  · exact h.push (ZFProvable.b2 p1)
  · exact h.push ZFProvable.uni
  · exact h.push (ZFProvable.b3 p1 p2)
  · exact h.push (ZFProvable.b8b p1 p2 p3)
  · dsimp only [zf361ClauseDispatch]
    split_ifs with h6a
    · exact hpush0
    · rcases not_or.mp h6a with ⟨hne1, hne2⟩
      exact h.push (ZFProvable.b6a p1 p2 p3 hne1 (Ne.symm hne2))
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
  · dsimp only [zf361ClauseDispatch]
    have hpop1 := hpush0.pop
    have hall : ZFProvable (zfAll p1 (cantorUnpair (cantorPair topwff wffstack)).1) :=
      ZFProvable.gen p1 hpop1.top
    intro n
    cases n with
    | zero => exact hall
    | succ n => exact hpop1 (n + 1)
  · dsimp only [zf361ClauseDispatch]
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

theorem zf361MainNext_preserves_provable {c : ZfMainCfg}
    (h : StackAllZfProvable c.topwff c.wffstack) :
    StackAllZfProvable (zf361MainNext c).topwff (zf361MainNext c).wffstack :=
  zf361ClauseDispatch_preserves_provable h _ _ _ _

theorem zf361MainNSteps_preserves_provable {n : ℕ} {c₁ c₂ : ZfMainCfg}
    (h : StackAllZfProvable c₁.topwff c₁.wffstack)
    (hsteps : zf361MainNSteps n c₁ = some c₂) :
    StackAllZfProvable c₂.topwff c₂.wffstack := by
  induction n generalizing c₁ with
  | zero => injection hsteps with h'; subst h'; exact h
  | succ n ih =>
    unfold zf361MainNSteps at hsteps
    rcases hs : zf361MainStep c₁ with _ | c'
    · rw [hs] at hsteps; cases hsteps
    · rw [hs, Option.bind_some] at hsteps
      unfold zf361MainStep at hs
      dsimp only at hs
      split_ifs at hs with h1
      injection hs with hs'; subst hs'
      exact ih (zf361MainNext_preserves_provable h) hsteps

theorem zfInconsistent_of_zf361MainHalts (hHalts : Zf361MainHalts) : ZFInconsistent := by
  obtain ⟨n, c, hn, hnone⟩ := hHalts
  have hprov := zf361MainNSteps_preserves_provable stackAllZfProvable_init hn
  have hnext := zf361MainNext_preserves_provable hprov
  unfold zf361MainStep at hnone
  dsimp only at hnone
  split_ifs at hnone with htop1
  have h1 : ZFProvable (zf361MainNext c).topwff := hnext.top
  rw [htop1] at h1
  exact h1

def execStep361 (s : ProofStep) (p : ℕ × ℕ) : ℕ × ℕ :=
  zf361ClauseDispatch p.1 p.2 s.1 s.2.1 s.2.2.1 s.2.2.2

def execList361 : List ProofStep → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | s :: rest, p => execList361 rest (execStep361 s p)

@[simp]
theorem execList361_append (L₁ L₂ : List ProofStep) (p : ℕ × ℕ) :
    execList361 (L₁ ++ L₂) p = execList361 L₂ (execList361 L₁ p) := by
  induction L₁ generalizing p with
  | nil => rfl
  | cons s rest ih => exact ih (execStep361 s p)

theorem exists_proofList361_of_zfProvable {φ : ℕ} (h : ZFProvable φ) :
    ∃ L : List ProofStep, L ≠ [] ∧
      ∀ top stk : ℕ, execList361 L (top, stk) = (φ, cantorPair top stk) := by
  induction h with
  | moot => exact ⟨[(0, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | @mp φ ψ hφ himp ihφ ihimp =>
    obtain ⟨L_imp, _, himp_eval⟩ := ihimp
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_imp ++ L_φ ++ [(20, ψ, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList361_append, execList361_append, himp_eval, hφ_eval]
    simp [execList361, execStep361, zf361ClauseDispatch]
  | @gen x φ hφ ihφ =>
    obtain ⟨L_φ, _, hφ_eval⟩ := ihφ
    refine ⟨L_φ ++ [(19, x, 0, 0)], by simp, fun top stk => ?_⟩
    rw [execList361_append, hφ_eval]
    simp [execList361, execStep361, zf361ClauseDispatch]
  | b1 φ ψ χ => exact ⟨[(14, φ, ψ, χ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b2 φ => exact ⟨[(3, φ, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b3 φ ψ => exact ⟨[(5, φ, ψ, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b4 x φ ψ => exact ⟨[(10, x, φ, ψ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6a x y z hxz hzy =>
    refine ⟨[(7, x, y, z)], List.cons_ne_nil _ _, fun top stk => ?_⟩
    have hcond : ¬ (x = z ∨ y = z) := not_or.mpr ⟨hxz, Ne.symm hzy⟩
    simp [execList361, execStep361, zf361ClauseDispatch, hcond]
  | b6b x y φ => exact ⟨[(8, x, y, φ)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b6c x φ => exact ⟨[(17, x, φ, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b7 x y => exact ⟨[(9, x, y, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8a x y z => exact ⟨[(11, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8b x y z => exact ⟨[(6, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | b8c x y z => exact ⟨[(13, x, y, z)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | ext => exact ⟨[(15, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | rep φ => exact ⟨[(1, φ, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | pow => exact ⟨[(2, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | uni => exact ⟨[(4, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩
  | inf => exact ⟨[(18, 0, 0, 0)], List.cons_ne_nil _ _, fun _ _ => rfl⟩

theorem zf361MainNext_packProofStep (s : ProofStep) (rest np top stk : ℕ) :
    zf361MainNext ⟨packProofStep s rest, np, top, stk⟩ =
      ⟨rest, np, (execStep361 s (top, stk)).1, (execStep361 s (top, stk)).2⟩ := by
  unfold zf361MainNext; simp [packProofStep, execStep361]

theorem zf361MainNext_zero_prooflist (P top stk : ℕ) :
    zf361MainNext ⟨0, P, top, stk⟩ = zf361MainNext ⟨P + 1, P + 1, top, stk⟩ := by
  unfold zf361MainNext; simp

theorem zf361MainNext_prooflist_lt {c : ZfMainCfg} (hpos : 0 < c.prooflist) :
    (zf361MainNext c).prooflist < c.prooflist ∧ (zf361MainNext c).nextproof = c.nextproof := by
  unfold zf361MainNext
  have hne : c.prooflist ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have h1 := cantorUnpair_snd_le (c.prooflist - 1)
  have h2 := cantorUnpair_snd_le (cantorUnpair (c.prooflist - 1)).2
  have h3 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2
  have h4 := cantorUnpair_snd_le (cantorUnpair (cantorUnpair (cantorUnpair (c.prooflist - 1)).2).2).2
  omega

private theorem step361_or_halts {n : ℕ} {c : ZfMainCfg}
    (hn : zf361MainNSteps n zfMainInit = some c) :
    Zf361MainHalts ∨ zf361MainNSteps (n + 1) zfMainInit = some (zf361MainNext c) := by
  by_cases h1 : (zf361MainNext c).topwff = 1
  · left; exact ⟨n, c, hn, by simp [zf361MainStep, h1]⟩
  · right
    have hstep : zf361MainStep c = some (zf361MainNext c) := by simp [zf361MainStep, h1]
    exact zf361MainNSteps_bind_eq hn (by simp [zf361MainNSteps, hstep])

private theorem drain361_prooflist_or_halts (pl : ℕ) :
    ∀ n np top stk,
      zf361MainNSteps n zfMainInit = some ⟨pl, np, top, stk⟩ →
      Zf361MainHalts ∨
        ∃ m top' stk', zf361MainNSteps m zfMainInit = some ⟨0, np, top', stk'⟩ := by
  induction pl using Nat.strong_induction_on with
  | h pl ih =>
    intro n np top stk hn
    rcases pl with _ | pl'
    · exact Or.inr ⟨n, top, stk, hn⟩
    · rcases step361_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · have hlt := zf361MainNext_prooflist_lt (c := ⟨pl' + 1, np, top, stk⟩) (Nat.succ_pos pl')
        rcases hlt with ⟨hpl_lt, hnp_eq⟩
        have hcfg : zf361MainNext ⟨pl' + 1, np, top, stk⟩ =
            ⟨(zf361MainNext ⟨pl' + 1, np, top, stk⟩).prooflist, np,
             (zf361MainNext ⟨pl' + 1, np, top, stk⟩).topwff,
             (zf361MainNext ⟨pl' + 1, np, top, stk⟩).wffstack⟩ := by
          cases h : zf361MainNext ⟨pl' + 1, np, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact ih _ hpl_lt (n + 1) np _ _ hnext

private theorem reaches361_nextproof_or_halts (N : ℕ) :
    Zf361MainHalts ∨
      ∃ n top stk, zf361MainNSteps n zfMainInit = some ⟨0, N, top, stk⟩ := by
  induction N with
  | zero => exact Or.inr ⟨0, 0, 0, rfl⟩
  | succ N ih =>
    rcases ih with hHalt | ⟨n, top, stk, hn⟩
    · exact Or.inl hHalt
    · rcases step361_or_halts hn with hHalt | hnext
      · exact Or.inl hHalt
      · rw [zf361MainNext_zero_prooflist] at hnext
        have hlt := zf361MainNext_prooflist_lt (c := ⟨N + 1, N + 1, top, stk⟩) (Nat.succ_pos N)
        have hcfg : zf361MainNext ⟨N + 1, N + 1, top, stk⟩ =
            ⟨(zf361MainNext ⟨N + 1, N + 1, top, stk⟩).prooflist, N + 1,
             (zf361MainNext ⟨N + 1, N + 1, top, stk⟩).topwff,
             (zf361MainNext ⟨N + 1, N + 1, top, stk⟩).wffstack⟩ := by
          cases h : zf361MainNext ⟨N + 1, N + 1, top, stk⟩; simp_all
        rw [hcfg] at hnext
        exact drain361_prooflist_or_halts _ (n + 1) (N + 1) _ _ hnext

private def packProofList : List ProofStep → ℕ
  | [] => 0
  | s :: rest => packProofStep s (packProofList rest)

private theorem exec361_prefix_or_halts (LInit : List ProofStep) (sLast : ProofStep) :
    ∀ n np top stk,
      zf361MainNSteps n zfMainInit =
        some ⟨packProofList (LInit ++ [sLast]), np, top, stk⟩ →
      Zf361MainHalts ∨
        zf361MainNSteps (n + LInit.length) zfMainInit =
          some ⟨packProofStep sLast 0, np,
            (execList361 LInit (top, stk)).1, (execList361 LInit (top, stk)).2⟩ := by
  induction LInit with
  | nil => intro n np top stk hn; exact Or.inr hn
  | cons s rest ih =>
    intro n np top stk hn
    simp only [List.cons_append, packProofList] at hn
    rcases step361_or_halts hn with hHalt | hnext
    · exact Or.inl hHalt
    · rw [zf361MainNext_packProofStep] at hnext
      rcases ih (n + 1) np (execStep361 s (top, stk)).1 (execStep361 s (top, stk)).2 hnext with
        hHalt | hdone
      · exact Or.inl hHalt
      · right
        have hlen : n + (s :: rest).length = n + 1 + rest.length := by simp; omega
        rw [hlen]; exact hdone

theorem zf361MainHalts_of_zfInconsistent (hInc : ZFInconsistent) : Zf361MainHalts := by
  obtain ⟨L, hne, hL⟩ := exists_proofList361_of_zfProvable hInc
  have hsplit : ∃ (LInit : List ProofStep) (sLast : ProofStep), L = LInit ++ [sLast] := by
    refine ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨LInit, sLast, hLeq⟩ := hsplit
  rcases LInit with _ | ⟨s0, rest⟩
  · have hP : packProofList [sLast] = packProofStep sLast 0 := rfl
    have hpos : 0 < packProofStep sLast 0 := (by unfold packProofStep; omega)
    set P := packProofStep sLast 0 - 1
    have hP1 : P + 1 = packProofStep sLast 0 := Nat.sub_add_cancel hpos
    rcases reaches361_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · refine ⟨n, ⟨0, P, top, stk⟩, hn, ?_⟩
      unfold zf361MainStep
      rw [zf361MainNext_zero_prooflist, hP1, zf361MainNext_packProofStep]
      have h1 : (execStep361 sLast (top, stk)).1 = 1 := by
        have := hL top stk; rw [hLeq] at this; simp only [List.nil_append, execList361] at this; exact congrArg Prod.fst this
      simp [h1]
  · have hpos : 0 < packProofList (s0 :: rest ++ [sLast]) := by
      simp only [List.cons_append, packProofList]; unfold packProofStep; omega
    set P := packProofList (s0 :: rest ++ [sLast]) - 1
    have hP1 : P + 1 = packProofList (s0 :: rest ++ [sLast]) := Nat.sub_add_cancel hpos
    rcases reaches361_nextproof_or_halts P with hHalt | ⟨n, top, stk, hn⟩
    · exact hHalt
    · rcases step361_or_halts hn with hHalt | hnext
      · exact hHalt
      · rw [zf361MainNext_zero_prooflist, hP1] at hnext
        simp only [List.cons_append, packProofList] at hnext
        rw [zf361MainNext_packProofStep] at hnext
        rcases exec361_prefix_or_halts rest sLast (n + 1) (P + 1)
            (execStep361 s0 (top, stk)).1 (execStep361 s0 (top, stk)).2 hnext with hHalt | hpre
        · exact hHalt
        · refine ⟨n + 1 + rest.length, _, hpre, ?_⟩
          unfold zf361MainStep
          rw [zf361MainNext_packProofStep]
          have h1 : (execStep361 sLast (execList361 rest (execStep361 s0 (top, stk)))).1 = 1 := by
            have := hL top stk
            rw [hLeq, List.cons_append, execList361, execList361_append] at this
            simp only [execList361] at this
            exact congrArg Prod.fst this
          simp [h1]

theorem zf361MainHalts_iff_zfInconsistent : Zf361MainHalts ↔ ZFInconsistent :=
  ⟨zfInconsistent_of_zf361MainHalts, zf361MainHalts_of_zfInconsistent⟩

theorem zf361RegHalts_iff_zfInconsistent : Zf361RegHalts ↔ ZFInconsistent :=
  zf361RegHalts_iff_zf361MainHalts.trans zf361MainHalts_iff_zfInconsistent

theorem zf361RegHalts_iff_zf393RegHalts : Zf361RegHalts ↔ Zf393RegHalts :=
  zf361RegHalts_iff_zfInconsistent.trans zf393RegHalts_iff_zfInconsistent.symm

theorem zf361_halts_from_root20_iff_zf393RegHalts {pre : List ℕ} [Fact (pre ≠ [])] :
    (eval (step zf361) ⟨360, ConjectureMachines.ZfRootEntry.rootTape pre 20⟩).Dom ↔
      Zf393RegHalts :=
  (zf361_halts_from_root20_iff_zf361RegHalts (pre := pre)).trans zf361RegHalts_iff_zf393RegHalts

end ConjectureMachines.Zf361
