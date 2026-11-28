/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry

/-!
# Intermediate 390-State ZF Machine (`Cryptids.Zf390`)

`zf390` is obtained from Wade's 393-state machine `zf393` by:
1. Unifying `main()` together with the 30 self-contained WFF/pair/push call-tree nodes (`218`
   associative binary-DAG nodes in total) and compressing them into a `213`-node SLP DAG preserving
   the exact `2,106`-leaf flattening with `max_z_walked = 8`.
2. Eliminating `4.dispatch.9` (`State 59` in `zf393`), redirecting `(4.dispatch.8, 0)` directly to
   `5.root`.

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf390`
started at `main().0` (`State 389`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts.
-/

@[expose] public section

namespace ConjectureMachines.Zf390

open Turing (Dir)
open StateTransition ConjectureMachines
open ConjectureMachines.Zf393
  (LB01 zf393Trans retStack popBreakRev popContinueRev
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

set_option maxRecDepth 200000
set_option linter.style.longLine false
set_option linter.style.emptyLine false

/-! ## 1. Definition of `zf390` and Single-Step Lemmas -/

def zf390Trans_0 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 6 then
    if q.val < 3 then
      if q.val < 1 then
        if a == 0 then some (1, .right, 1) else some (0, .left, 2)
      else
        if q.val < 2 then
          if a == 0 then some (0, .right, 2) else some (0, .right, 1)
        else
          if a == 0 then some (1, .left, 3) else some (0, .right, 4)
    else
      if q.val < 4 then
        if a == 0 then some (0, .left, 4) else some (0, .left, 67)
      else
        if q.val < 5 then
          if a == 0 then some (1, .left, 0) else some (0, .left, 1)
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

def zf390Trans_1 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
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

def zf390Trans_2 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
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

def zf390Trans_3 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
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

def zf390Trans_4 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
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
        if a == 0 then some (0, .left, 52) else some (1, .left, 63)
      else
        if q.val < 53 then
          if a == 0 then some (0, .left, 53) else some (1, .left, 63)
        else
          if a == 0 then some (0, .left, 54) else some (1, .left, 63)
  else
    if q.val < 57 then
      if q.val < 55 then
        if a == 0 then some (0, .left, 55) else some (1, .left, 63)
      else
        if q.val < 56 then
          if a == 0 then some (0, .left, 56) else some (1, .left, 63)
        else
          if a == 0 then some (0, .left, 57) else some (1, .left, 63)
    else
      if q.val < 58 then
        if a == 0 then some (0, .left, 58) else some (1, .left, 63)
      else
        if q.val < 59 then
          if a == 0 then some (0, .right, 59) else some (1, .left, 63)
        else
          if a == 0 then some (0, .right, 59) else some (1, .right, 389)

def zf390Trans_5 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 66 then
    if q.val < 63 then
      if q.val < 61 then
        if a == 0 then some (1, .left, 63) else some (0, .left, 60)
      else
        if q.val < 62 then
          if a == 0 then some (0, .left, 60) else some (0, .left, 61)
        else
          if a == 0 then some (0, .left, 61) else some (0, .left, 62)
    else
      if q.val < 64 then
        if a == 0 then some (0, .left, 51) else some (1, .left, 63)
      else
        if q.val < 65 then
          if a == 0 then some (0, .left, 64) else some (0, .left, 63)
        else
          if a == 0 then some (0, .left, 65) else some (0, .left, 64)
  else
    if q.val < 69 then
      if q.val < 67 then
        if a == 0 then some (0, .left, 66) else some (0, .left, 65)
      else
        if q.val < 68 then
          if a == 0 then some (0, .left, 67) else some (0, .left, 66)
        else
          if a == 0 then some (0, .right, 69) else some (0, .left, 61)
    else
      if q.val < 70 then
        if a == 0 then some (0, .right, 29) else some (1, .right, 70)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 71) else some (1, .right, 74)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 72)

def zf390Trans_6 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 78 then
    if q.val < 75 then
      if q.val < 73 then
        if a == 0 then some (0, .right, 73) else some (0, .left, 61)
      else
        if q.val < 74 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 30)
        else
          if a == 0 then some (0, .right, 75) else some (0, .left, 61)
    else
      if q.val < 76 then
        if a == 0 then some (0, .right, 30) else some (1, .right, 101)
      else
        if q.val < 77 then
          if a == 0 then some (0, .right, 68) else some (1, .right, 77)
        else
          if a == 0 then some (0, .right, 139) else some (1, .right, 153)
  else
    if q.val < 81 then
      if q.val < 79 then
        if a == 0 then some (0, .right, 68) else some (1, .right, 79)
      else
        if q.val < 80 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 155)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 81)
    else
      if q.val < 82 then
        if a == 0 then some (0, .right, 169) else some (1, .right, 158)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 83) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 84)

def zf390Trans_7 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 90 then
    if q.val < 87 then
      if q.val < 85 then
        if a == 0 then some (0, .right, 85) else some (1, .right, 86)
      else
        if q.val < 86 then
          if a == 0 then some (0, .right, 45) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 163) else some (0, .left, 62)
    else
      if q.val < 88 then
        if a == 0 then some (0, .right, 45) else some (1, .right, 88)
      else
        if q.val < 89 then
          if a == 0 then some (0, .right, 168) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 82) else some (1, .right, 169)
  else
    if q.val < 93 then
      if q.val < 91 then
        if a == 0 then some (0, .right, 82) else some (1, .right, 91)
      else
        if q.val < 92 then
          if a == 0 then some (0, .right, 135) else some (1, .right, 151)
        else
          if a == 0 then some (0, .right, 93) else some (1, .right, 94)
    else
      if q.val < 94 then
        if a == 0 then some (0, .right, 39) else some (0, .left, 61)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 130) else some (1, .right, 95)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 32)

def zf390Trans_8 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 102 then
    if q.val < 99 then
      if q.val < 97 then
        if a == 0 then some (0, .right, 47) else some (1, .right, 97)
      else
        if q.val < 98 then
          if a == 0 then some (0, .right, 98) else none
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 99)
    else
      if q.val < 100 then
        if a == 0 then some (0, .right, 100) else some (0, .left, 61)
      else
        if q.val < 101 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 167)
  else
    if q.val < 105 then
      if q.val < 103 then
        if a == 0 then some (0, .right, 170) else some (1, .right, 103)
      else
        if q.val < 104 then
          if a == 0 then some (0, .right, 49) else some (1, .right, 104)
        else
          if a == 0 then some (0, .right, 105) else some (0, .left, 65)
    else
      if q.val < 106 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 176)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 160) else some (1, .right, 107)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 108)

def zf390Trans_9 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 114 then
    if q.val < 111 then
      if q.val < 109 then
        if a == 0 then some (0, .right, 109) else some (0, .left, 65)
      else
        if q.val < 110 then
          if a == 0 then some (0, .right, 44) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 43) else some (0, .left, 65)
    else
      if q.val < 112 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 112)
      else
        if q.val < 113 then
          if a == 0 then some (0, .right, 110) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 157) else some (0, .left, 66)
  else
    if q.val < 117 then
      if q.val < 115 then
        if a == 0 then some (0, .right, 39) else some (1, .right, 111)
      else
        if q.val < 116 then
          if a == 0 then some (0, .right, 49) else some (1, .right, 111)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 117)
    else
      if q.val < 118 then
        if a == 0 then some (0, .right, 48) else some (1, .right, 118)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 110) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 175) else some (0, .left, 66)

def zf390Trans_10 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 126 then
    if q.val < 123 then
      if q.val < 121 then
        if a == 0 then some (0, .right, 44) else some (0, .left, 64)
      else
        if q.val < 122 then
          if a == 0 then some (0, .right, 50) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 48) else some (0, .left, 64)
    else
      if q.val < 124 then
        if a == 0 then some (0, .right, 124) else some (0, .left, 64)
      else
        if q.val < 125 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 126) else some (0, .left, 64)
  else
    if q.val < 129 then
      if q.val < 127 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 46)
      else
        if q.val < 128 then
          if a == 0 then some (0, .right, 128) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 44)
    else
      if q.val < 130 then
        if a == 0 then some (0, .right, 29) else some (0, .left, 63)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 31) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 132) else some (0, .left, 64)

def zf390Trans_11 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 138 then
    if q.val < 135 then
      if q.val < 133 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 40)
      else
        if q.val < 134 then
          if a == 0 then some (0, .right, 33) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 123)
    else
      if q.val < 136 then
        if a == 0 then some (0, .right, 33) else some (1, .right, 136)
      else
        if q.val < 137 then
          if a == 0 then some (0, .right, 137) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 48)
  else
    if q.val < 141 then
      if q.val < 139 then
        if a == 0 then some (0, .right, 33) else some (1, .right, 127)
      else
        if q.val < 140 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 35) else some (1, .right, 123)
    else
      if q.val < 142 then
        if a == 0 then some (0, .right, 35) else some (1, .right, 125)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 37) else some (0, .left, 63)

def zf390Trans_12 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 150 then
    if q.val < 147 then
      if q.val < 145 then
        if a == 0 then some (0, .right, 37) else some (1, .right, 123)
      else
        if q.val < 146 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 63)
    else
      if q.val < 148 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 148)
      else
        if q.val < 149 then
          if a == 0 then some (0, .right, 30) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 150)
  else
    if q.val < 153 then
      if q.val < 151 then
        if a == 0 then some (0, .right, 32) else some (0, .left, 64)
      else
        if q.val < 152 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 152)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 64)
    else
      if q.val < 154 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 154)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 36) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 156)

def zf390Trans_13 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 162 then
    if q.val < 159 then
      if q.val < 157 then
        if a == 0 then some (0, .right, 38) else some (0, .left, 64)
      else
        if q.val < 158 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 122)
    else
      if q.val < 160 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 121)
      else
        if q.val < 161 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 161)
        else
          if a == 0 then some (0, .right, 162) else some (0, .left, 64)
  else
    if q.val < 165 then
      if q.val < 163 then
        if a == 0 then some (0, .right, 48) else some (1, .right, 44)
      else
        if q.val < 164 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 165)
    else
      if q.val < 166 then
        if a == 0 then some (0, .right, 40) else some (0, .left, 64)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 122)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 121)

def zf390Trans_14 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 174 then
    if q.val < 171 then
      if q.val < 169 then
        if a == 0 then some (0, .right, 45) else some (0, .left, 63)
      else
        if q.val < 170 then
          if a == 0 then some (0, .right, 47) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 171)
    else
      if q.val < 172 then
        if a == 0 then some (0, .right, 172) else some (0, .left, 64)
      else
        if q.val < 173 then
          if a == 0 then some (0, .right, 50) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 174)
  else
    if q.val < 177 then
      if q.val < 175 then
        if a == 0 then some (0, .right, 42) else some (0, .left, 64)
      else
        if q.val < 176 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 122)
    else
      if q.val < 178 then
        if a == 0 then some (0, .right, 114) else some (1, .right, 164)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 151) else some (1, .right, 177)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 177)

def zf390Trans_15 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 186 then
    if q.val < 183 then
      if q.val < 181 then
        if a == 0 then some (0, .right, 179) else some (1, .right, 155)
      else
        if q.val < 182 then
          if a == 0 then some (0, .right, 178) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 102) else some (1, .right, 159)
    else
      if q.val < 184 then
        if a == 0 then some (0, .right, 182) else some (1, .right, 48)
      else
        if q.val < 185 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 184)
  else
    if q.val < 189 then
      if q.val < 187 then
        if a == 0 then some (0, .right, 182) else some (1, .right, 100)
      else
        if q.val < 188 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 134) else some (1, .right, 151)
    else
      if q.val < 190 then
        if a == 0 then some (0, .right, 182) else some (1, .right, 188)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 106) else some (1, .right, 166)
        else
          if a == 0 then some (0, .right, 101) else some (1, .right, 190)

def zf390Trans_16 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 198 then
    if q.val < 195 then
      if q.val < 193 then
        if a == 0 then some (0, .right, 191) else some (1, .right, 182)
      else
        if q.val < 194 then
          if a == 0 then some (0, .right, 100) else some (1, .right, 191)
        else
          if a == 0 then some (0, .right, 100) else some (1, .right, 193)
    else
      if q.val < 196 then
        if a == 0 then some (0, .right, 192) else some (1, .right, 194)
      else
        if q.val < 197 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 183) else some (1, .right, 196)
  else
    if q.val < 201 then
      if q.val < 199 then
        if a == 0 then some (0, .right, 192) else some (1, .right, 191)
      else
        if q.val < 200 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 193)
    else
      if q.val < 202 then
        if a == 0 then some (0, .right, 199) else some (1, .right, 200)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 201)
        else
          if a == 0 then some (0, .right, 197) else some (1, .right, 202)

def zf390Trans_17 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 210 then
    if q.val < 207 then
      if q.val < 205 then
        if a == 0 then some (0, .right, 183) else some (1, .right, 193)
      else
        if q.val < 206 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 204)
    else
      if q.val < 208 then
        if a == 0 then some (0, .right, 195) else some (1, .right, 206)
      else
        if q.val < 209 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 191)
  else
    if q.val < 213 then
      if q.val < 211 then
        if a == 0 then some (0, .right, 192) else some (1, .right, 209)
      else
        if q.val < 212 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 211)
    else
      if q.val < 214 then
        if a == 0 then some (0, .right, 187) else some (1, .right, 212)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 208) else some (1, .right, 213)
        else
          if a == 0 then some (0, .right, 203) else some (1, .right, 214)

def zf390Trans_18 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 222 then
    if q.val < 219 then
      if q.val < 217 then
        if a == 0 then some (0, .right, 187) else some (1, .right, 215)
      else
        if q.val < 218 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 216)
        else
          if a == 0 then some (0, .right, 181) else some (1, .right, 217)
    else
      if q.val < 220 then
        if a == 0 then some (0, .right, 177) else some (1, .right, 218)
      else
        if q.val < 221 then
          if a == 0 then some (0, .right, 147) else some (1, .right, 219)
        else
          if a == 0 then some (0, .right, 177) else some (1, .right, 220)
  else
    if q.val < 225 then
      if q.val < 223 then
        if a == 0 then some (0, .right, 143) else some (1, .right, 221)
      else
        if q.val < 224 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 222)
        else
          if a == 0 then some (0, .right, 133) else some (1, .right, 223)
    else
      if q.val < 226 then
        if a == 0 then some (0, .right, 129) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 182) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 184) else some (1, .right, 226)

def zf390Trans_19 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 234 then
    if q.val < 231 then
      if q.val < 229 then
        if a == 0 then some (0, .right, 184) else some (1, .right, 227)
      else
        if q.val < 230 then
          if a == 0 then some (0, .right, 200) else some (1, .right, 204)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 229)
    else
      if q.val < 232 then
        if a == 0 then some (0, .right, 230) else some (1, .right, 206)
      else
        if q.val < 233 then
          if a == 0 then some (0, .right, 197) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 228) else some (1, .right, 232)
  else
    if q.val < 237 then
      if q.val < 235 then
        if a == 0 then some (0, .right, 225) else some (1, .right, 233)
      else
        if q.val < 236 then
          if a == 0 then some (0, .right, 92) else some (1, .right, 234)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 233)
    else
      if q.val < 238 then
        if a == 0 then some (0, .right, 212) else some (1, .right, 200)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 167) else some (1, .right, 80)

def zf390Trans_20 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 246 then
    if q.val < 243 then
      if q.val < 241 then
        if a == 0 then some (0, .right, 239) else some (1, .right, 146)
      else
        if q.val < 242 then
          if a == 0 then some (0, .right, 238) else some (1, .right, 240)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 241)
    else
      if q.val < 244 then
        if a == 0 then some (0, .right, 242) else some (1, .right, 187)
      else
        if q.val < 245 then
          if a == 0 then some (0, .right, 243) else some (1, .right, 184)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 244)
  else
    if q.val < 249 then
      if q.val < 247 then
        if a == 0 then some (0, .right, 184) else some (1, .right, 186)
      else
        if q.val < 248 then
          if a == 0 then some (0, .right, 210) else some (1, .right, 227)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 195)
    else
      if q.val < 250 then
        if a == 0 then some (0, .right, 241) else some (1, .right, 189)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 237) else some (1, .right, 250)

def zf390Trans_21 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 258 then
    if q.val < 255 then
      if q.val < 253 then
        if a == 0 then some (0, .right, 251) else some (1, .right, 204)
      else
        if q.val < 254 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 252)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 200)
    else
      if q.val < 256 then
        if a == 0 then some (0, .right, 253) else some (1, .right, 254)
      else
        if q.val < 257 then
          if a == 0 then some (0, .right, 247) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 246) else some (1, .right, 256)
  else
    if q.val < 261 then
      if q.val < 259 then
        if a == 0 then some (0, .right, 245) else some (1, .right, 257)
      else
        if q.val < 260 then
          if a == 0 then some (0, .right, 230) else some (1, .right, 258)
        else
          if a == 0 then some (0, .right, 237) else some (1, .right, 259)
    else
      if q.val < 262 then
        if a == 0 then some (0, .right, 247) else some (1, .right, 231)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 184) else some (1, .right, 261)
        else
          if a == 0 then some (0, .right, 246) else some (1, .right, 262)

def zf390Trans_22 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 270 then
    if q.val < 267 then
      if q.val < 265 then
        if a == 0 then some (0, .right, 243) else some (1, .right, 263)
      else
        if q.val < 266 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 264)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 204)
    else
      if q.val < 268 then
        if a == 0 then some (0, .right, 140) else some (1, .right, 153)
      else
        if q.val < 269 then
          if a == 0 then some (0, .right, 182) else some (1, .right, 267)
        else
          if a == 0 then some (0, .right, 266) else some (1, .right, 268)
  else
    if q.val < 273 then
      if q.val < 271 then
        if a == 0 then some (0, .right, 251) else some (1, .right, 269)
      else
        if q.val < 272 then
          if a == 0 then some (0, .right, 265) else some (1, .right, 270)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 242)
    else
      if q.val < 274 then
        if a == 0 then some (0, .right, 189) else some (1, .right, 268)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 273) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 144) else some (1, .right, 155)

def zf390Trans_23 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 282 then
    if q.val < 279 then
      if q.val < 277 then
        if a == 0 then some (0, .right, 182) else some (1, .right, 275)
      else
        if q.val < 278 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 276)
        else
          if a == 0 then some (0, .right, 274) else some (1, .right, 277)
    else
      if q.val < 280 then
        if a == 0 then some (0, .right, 272) else some (1, .right, 278)
      else
        if q.val < 281 then
          if a == 0 then some (0, .right, 268) else some (1, .right, 276)
        else
          if a == 0 then some (0, .right, 210) else some (1, .right, 272)
  else
    if q.val < 285 then
      if q.val < 283 then
        if a == 0 then some (0, .right, 280) else some (1, .right, 281)
      else
        if q.val < 284 then
          if a == 0 then some (0, .right, 274) else some (1, .right, 276)
        else
          if a == 0 then some (0, .right, 282) else some (1, .right, 283)
    else
      if q.val < 286 then
        if a == 0 then some (0, .right, 210) else some (1, .right, 284)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 279) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 271) else some (1, .right, 286)

def zf390Trans_24 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 294 then
    if q.val < 291 then
      if q.val < 289 then
        if a == 0 then some (0, .right, 195) else some (1, .right, 200)
      else
        if q.val < 290 then
          if a == 0 then some (0, .right, 274) else some (1, .right, 288)
        else
          if a == 0 then some (0, .right, 210) else some (1, .right, 276)
    else
      if q.val < 292 then
        if a == 0 then some (0, .right, 273) else some (1, .right, 290)
      else
        if q.val < 293 then
          if a == 0 then some (0, .right, 273) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 145) else some (1, .right, 155)
  else
    if q.val < 297 then
      if q.val < 295 then
        if a == 0 then some (0, .right, 293) else some (1, .right, 89)
      else
        if q.val < 296 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 280)
        else
          if a == 0 then some (0, .right, 195) else some (1, .right, 195)
    else
      if q.val < 298 then
        if a == 0 then some (0, .right, 296) else some (1, .right, 268)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 277) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 297) else some (1, .right, 298)

def zf390Trans_25 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 306 then
    if q.val < 303 then
      if q.val < 301 then
        if a == 0 then some (0, .right, 295) else some (1, .right, 299)
      else
        if q.val < 302 then
          if a == 0 then some (0, .right, 300) else some (1, .right, 288)
        else
          if a == 0 then some (0, .right, 301) else some (1, .right, 249)
    else
      if q.val < 304 then
        if a == 0 then some (0, .right, 294) else some (1, .right, 302)
      else
        if q.val < 305 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 303)
        else
          if a == 0 then some (0, .right, 274) else some (1, .right, 206)
  else
    if q.val < 309 then
      if q.val < 307 then
        if a == 0 then some (0, .right, 304) else some (1, .right, 305)
      else
        if q.val < 308 then
          if a == 0 then some (0, .right, 306) else some (1, .right, 295)
        else
          if a == 0 then some (0, .right, 279) else some (1, .right, 198)
    else
      if q.val < 310 then
        if a == 0 then some (0, .right, 298) else some (1, .right, 308)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 280) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 310) else some (1, .right, 286)

def zf390Trans_26 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 318 then
    if q.val < 315 then
      if q.val < 313 then
        if a == 0 then some (0, .right, 309) else some (1, .right, 311)
      else
        if q.val < 314 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 312)
        else
          if a == 0 then some (0, .right, 189) else some (1, .right, 290)
    else
      if q.val < 316 then
        if a == 0 then some (0, .right, 313) else some (1, .right, 314)
      else
        if q.val < 317 then
          if a == 0 then some (0, .right, 273) else some (1, .right, 315)
        else
          if a == 0 then some (0, .right, 268) else some (1, .right, 281)
  else
    if q.val < 321 then
      if q.val < 319 then
        if a == 0 then some (0, .right, 273) else some (1, .right, 200)
      else
        if q.val < 320 then
          if a == 0 then some (0, .right, 280) else some (1, .right, 200)
        else
          if a == 0 then some (0, .right, 318) else some (1, .right, 319)
    else
      if q.val < 322 then
        if a == 0 then some (0, .right, 317) else some (1, .right, 320)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 316) else some (1, .right, 321)
        else
          if a == 0 then some (0, .right, 277) else some (1, .right, 200)

def zf390Trans_27 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 330 then
    if q.val < 327 then
      if q.val < 325 then
        if a == 0 then some (0, .right, 272) else some (1, .right, 186)
      else
        if q.val < 326 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 226)
        else
          if a == 0 then some (0, .right, 324) else some (1, .right, 325)
    else
      if q.val < 328 then
        if a == 0 then some (0, .right, 323) else some (1, .right, 326)
      else
        if q.val < 329 then
          if a == 0 then some (0, .right, 212) else some (1, .right, 325)
        else
          if a == 0 then some (0, .right, 237) else some (1, .right, 328)
  else
    if q.val < 333 then
      if q.val < 331 then
        if a == 0 then some (0, .right, 327) else some (1, .right, 329)
      else
        if q.val < 332 then
          if a == 0 then some (0, .right, 322) else some (1, .right, 330)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 331)
    else
      if q.val < 334 then
        if a == 0 then some (0, .right, 230) else some (1, .right, 195)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 200) else some (1, .right, 333)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 201)

def zf390Trans_28 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 342 then
    if q.val < 339 then
      if q.val < 337 then
        if a == 0 then some (0, .right, 241) else some (1, .right, 78)
      else
        if q.val < 338 then
          if a == 0 then some (0, .right, 335) else some (1, .right, 336)
        else
          if a == 0 then some (0, .right, 334) else some (1, .right, 337)
    else
      if q.val < 340 then
        if a == 0 then some (0, .right, 332) else some (1, .right, 338)
      else
        if q.val < 341 then
          if a == 0 then some (0, .right, 307) else some (1, .right, 339)
        else
          if a == 0 then some (0, .right, 142) else some (1, .right, 340)
  else
    if q.val < 345 then
      if q.val < 343 then
        if a == 0 then some (0, .right, 294) else some (1, .right, 341)
      else
        if q.val < 344 then
          if a == 0 then some (0, .right, 151) else some (1, .right, 342)
        else
          if a == 0 then some (0, .right, 138) else some (1, .right, 343)
    else
      if q.val < 346 then
        if a == 0 then some (0, .right, 230) else some (1, .right, 344)
      else
        if q.val < 347 then
          if a == 0 then some (0, .right, 288) else some (1, .right, 345)
        else
          if a == 0 then some (0, .right, 276) else some (1, .right, 254)

def zf390Trans_29 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 354 then
    if q.val < 351 then
      if q.val < 349 then
        if a == 0 then some (0, .right, 153) else some (1, .right, 90)
      else
        if q.val < 350 then
          if a == 0 then some (0, .right, 141) else some (1, .right, 348)
        else
          if a == 0 then some (0, .right, 175) else some (1, .right, 349)
    else
      if q.val < 352 then
        if a == 0 then some (0, .right, 347) else some (1, .right, 350)
      else
        if q.val < 353 then
          if a == 0 then some (0, .right, 76) else some (1, .right, 351)
        else
          if a == 0 then some (0, .right, 352) else some (1, .right, 336)
  else
    if q.val < 357 then
      if q.val < 355 then
        if a == 0 then some (0, .right, 298) else some (1, .right, 302)
      else
        if q.val < 356 then
          if a == 0 then some (0, .right, 353) else some (1, .right, 354)
        else
          if a == 0 then some (0, .right, 183) else some (1, .right, 182)
    else
      if q.val < 358 then
        if a == 0 then some (0, .right, 182) else some (1, .right, 182)
      else
        if q.val < 359 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 212)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 358)

def zf390Trans_30 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 366 then
    if q.val < 363 then
      if q.val < 361 then
        if a == 0 then some (0, .right, 357) else some (1, .right, 359)
      else
        if q.val < 362 then
          if a == 0 then some (0, .right, 187) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 356) else some (1, .right, 198)
    else
      if q.val < 364 then
        if a == 0 then some (0, .right, 361) else some (1, .right, 362)
      else
        if q.val < 365 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 363)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 362)
  else
    if q.val < 369 then
      if q.val < 367 then
        if a == 0 then some (0, .right, 364) else some (1, .right, 365)
      else
        if q.val < 368 then
          if a == 0 then some (0, .right, 334) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 361) else some (1, .right, 367)
    else
      if q.val < 370 then
        if a == 0 then some (0, .right, 366) else some (1, .right, 368)
      else
        if q.val < 371 then
          if a == 0 then some (0, .right, 360) else some (1, .right, 369)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 231)

def zf390Trans_31 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 378 then
    if q.val < 375 then
      if q.val < 373 then
        if a == 0 then some (0, .right, 371) else some (1, .right, 241)
      else
        if q.val < 374 then
          if a == 0 then some (0, .right, 370) else some (1, .right, 372)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 373)
    else
      if q.val < 376 then
        if a == 0 then some (0, .right, 356) else some (1, .right, 374)
      else
        if q.val < 377 then
          if a == 0 then some (0, .right, 242) else some (1, .right, 375)
        else
          if a == 0 then some (0, .right, 268) else some (1, .right, 376)
  else
    if q.val < 381 then
      if q.val < 379 then
        if a == 0 then some (0, .right, 377) else some (1, .right, 96)
      else
        if q.val < 380 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 378)
        else
          if a == 0 then some (0, .right, 273) else some (1, .right, 379)
    else
      if q.val < 382 then
        if a == 0 then some (0, .right, 355) else some (1, .right, 380)
      else
        if q.val < 383 then
          if a == 0 then some (0, .right, 346) else some (1, .right, 381)
        else
          if a == 0 then some (0, .right, 292) else some (1, .right, 382)

def zf390Trans_32 (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 387 then
    if q.val < 385 then
      if a == 0 then some (0, .right, 291) else some (1, .right, 383)
    else
      if q.val < 386 then
        if a == 0 then some (0, .right, 289) else some (1, .right, 384)
      else
        if a == 0 then some (0, .right, 287) else some (1, .right, 385)
  else
    if q.val < 388 then
      if a == 0 then some (0, .right, 260) else some (1, .right, 386)
    else
      if q.val < 389 then
        if a == 0 then some (0, .right, 236) else some (1, .right, 387)
      else
        if a == 0 then some (0, .right, 235) else some (1, .right, 388)

def zf390Trans (q : Fin 390) (a : Fin 2) : Option (Fin 2 × Dir × Fin 390) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 24 then
          if q.val < 12 then
            zf390Trans_0 q a
          else
            zf390Trans_1 q a
        else
          if q.val < 36 then
            zf390Trans_2 q a
          else
            zf390Trans_3 q a
      else
        if q.val < 72 then
          if q.val < 60 then
            zf390Trans_4 q a
          else
            zf390Trans_5 q a
        else
          if q.val < 84 then
            zf390Trans_6 q a
          else
            zf390Trans_7 q a
    else
      if q.val < 144 then
        if q.val < 120 then
          if q.val < 108 then
            zf390Trans_8 q a
          else
            zf390Trans_9 q a
        else
          if q.val < 132 then
            zf390Trans_10 q a
          else
            zf390Trans_11 q a
      else
        if q.val < 168 then
          if q.val < 156 then
            zf390Trans_12 q a
          else
            zf390Trans_13 q a
        else
          if q.val < 180 then
            zf390Trans_14 q a
          else
            zf390Trans_15 q a
  else
    if q.val < 288 then
      if q.val < 240 then
        if q.val < 216 then
          if q.val < 204 then
            zf390Trans_16 q a
          else
            zf390Trans_17 q a
        else
          if q.val < 228 then
            zf390Trans_18 q a
          else
            zf390Trans_19 q a
      else
        if q.val < 264 then
          if q.val < 252 then
            zf390Trans_20 q a
          else
            zf390Trans_21 q a
        else
          if q.val < 276 then
            zf390Trans_22 q a
          else
            zf390Trans_23 q a
    else
      if q.val < 336 then
        if q.val < 312 then
          if q.val < 300 then
            zf390Trans_24 q a
          else
            zf390Trans_25 q a
        else
          if q.val < 324 then
            zf390Trans_26 q a
          else
            zf390Trans_27 q a
      else
        if q.val < 360 then
          if q.val < 348 then
            zf390Trans_28 q a
          else
            zf390Trans_29 q a
        else
          if q.val < 372 then
            zf390Trans_30 q a
          else
            if q.val < 384 then
              zf390Trans_31 q a
            else
              zf390Trans_32 q a


/-- Intermediate 390-state ZF machine (`213`-node unified `A_set` DAG + 8-state `4.dispatch`). -/
def zf390 : Machine 390 2 := ⟨zf390Trans⟩

theorem step_mkL_left390 {q q' : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf390 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf390, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right390 {q q' : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf390 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf390, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right390 {q q' : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf390 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf390, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left390 {q q' : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf390 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf390, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none390 {q : Fin 390} {a : Fin 2}
    (h : zf390Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf390 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf390, h, Tape.mk']

theorem nSteps_mkL_left_scan390 {q : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left390 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan390 {q : Fin 390} {a b : Fin 2}
    (h : zf390Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right390 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]

/-! ## 2. Canonical Root Configuration & 9-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg390 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 390 2 :=
  ⟨389, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf390ScanState : ℕ → Fin 390
  | 0 => 63
  | 1 => 51
  | 2 => 52
  | 3 => 53
  | 4 => 54
  | 5 => 55
  | 6 => 56
  | 7 => 57
  | 8 => 58
  | _ => 63

/-- Boolean check that scanning `rev` from `zf390ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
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

theorem zf390Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf390 rev.length ⟨zf390ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf390ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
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
        have htr0 : zf390Trans (zf390ScanState z) 0 = some (0, .left, zf390ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf390 ⟨zf390ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf390ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left390 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf390Trans (zf390ScanState z) 1 = some (1, .left, zf390ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf390 ⟨zf390ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf390ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left390 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf390Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf390 (2 * (8 - z) + 1) ⟨zf390ScanState z, Tape.mkL default R⟩ =
      some ⟨59, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right390 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf390Trans (zf390ScanState z) 0 = some (0, .left, zf390ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf390 ⟨zf390ScanState z, Tape.mkL default R⟩ =
        some ⟨zf390ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left390 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf390 ⟨59, Tape.mk' default (R.cons 0)⟩ =
        some ⟨59, Tape.mk' default R⟩ := by
      rw [step_mk'_right390 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_390 (R : ListBlank (Fin 2)) :
    step zf390 ⟨59, Tape.mk' default (R.cons 1)⟩ =
      some ⟨389, Tape.mk' LB01 R⟩ :=
  step_mk'_right390 (by rfl) default R

theorem scan_reaches_main0_390 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf390 s ⟨zf390ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨389, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf390Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf390Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_390 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState390 : ℕ → Fin 390
  | 0 => 60
  | 1 => 61
  | _ => 62

def continueState390 : ℕ → Fin 390
  | 0 => 63
  | 1 => 64
  | 2 => 65
  | 3 => 66
  | _ => 67

def isLeafState390 (q : Fin 390) : Bool :=
  29 ≤ q.val && q.val ≤ 50

def isLeafInc390 (q : Fin 390) : Bool :=
  q.val % 2 == 0

def leafReg390 (q : Fin 390) : Fin 11 :=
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

inductive WalkRes390 where
  | halt (q : Fin 390) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 390) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 390) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape390 (q : Fin 390) (walked : List (Fin 2)) : List (Fin 2) → WalkRes390
  | [] => .outOfFuel
  | b :: rem =>
    match zf390Trans q b with
    | none => .halt q walked (b :: rem)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rem else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState390 q' then .regLeaf q' (walked ++ [w]) rem
        else walkTape390 q' (walked ++ [w]) rem
      else .outOfFuel

/-! ## 3. Ported Generic-Prefix Register-Machine Gadgets (`break`, `continue`, `sel`, `inc`, `decnz`) -/

section GenericPrefix390

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]

theorem continueState_step0 (k : Fin 4) :
    zf390Trans (continueState390 (k.val + 1)) 0 = some (0, .left, continueState390 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 4) :
    zf390Trans (continueState390 (k.val + 1)) 1 = some (0, .left, continueState390 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk4 : k ≤ 4) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf390 s ⟨continueState390 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨63, Tape.mkL (ListBlank.append w'.reverse L)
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
      have hk'3 : k' < 4 := by omega
      rcases fin2_cases b with rfl | rfl
      · have htr0 := continueState_step0 ⟨k', hk'3⟩
        have hstep : step zf390
            ⟨continueState390 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState390 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left390 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk4 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf390
            ⟨continueState390 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState390 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left390 htr1 _ _
        obtain ⟨s, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h1; omega) (R.cons 0)
        have hw'_eq : (rawContinueRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le k' xs
        have hsub : (1 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩


omit hpre in
theorem continue_k_reaches_main0 (k : ℕ) (hk4 : k ≤ 4) (slot : ℕ) (P : List (Fin 2))
    (h1 : k ≤ P.count 1) (hsl : P.length ≤ slot)
    (hok : scanZerosOk8 0 (P.reverse ++ [1]) = true) (regs : List ℕ) :
    let ip' := (popContinueRev k P.reverse).reverse
    ∃ s, 1 ≤ s ∧
      nSteps zf390 s ⟨continueState390 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg390 pre slot ip' regs) := by
  intro ip'
  have h1_rev : k ≤ P.reverse.count 1 := by rwa [List.count_reverse]
  obtain ⟨s₁, hs₁⟩ := continue_scan_to_64 k hk4 P.reverse h1_rev LB01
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
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_390 0 (by decide) raw.reverse hok_raw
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

theorem break_scan_to_64 (k : ℕ) (hk2 : k ≤ 2) (rev : List (Fin 2))
    (h0 : k + 1 ≤ rev.count 0) (L R : ListBlank (Fin 2)) :
    let w' := (popBreakRev k rev).reverse
    ∃ s, 1 ≤ s ∧ nSteps zf390 s ⟨breakState390 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨63, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf390 ⟨60, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨63, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left390 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'1 : k' ≤ 1 := by omega
        have htr0 : zf390Trans (breakState390 (k' + 1)) 0 = some (0, .left, breakState390 k') := by
          match k' with | 0 | 1 => rfl | _ + 2 => omega
        have hstep : step zf390
            ⟨breakState390 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState390 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left390 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf390Trans (breakState390 k) 1 = some (0, .left, breakState390 k) := by
        match k with | 0 | 1 | 2 => rfl | _ + 3 => omega
      have hstep : step zf390 ⟨breakState390 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState390 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left390 htr1 _ _
      obtain ⟨s, hs1, hs⟩ := ih k hk2 (by simpa using h0) (R.cons 0)
      have hw'_eq : (popBreakRev k xs).reverse = w' := rfl
      have hlen_le : w'.length ≤ xs.length := by
        rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k xs
      have hsub : (1 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
      rw [hw'_eq, append_replicate_cons, ← hsub] at hs
      exact ⟨s + 1, by omega, step_nSteps hstep hs⟩


omit hpre in
theorem break_k_reaches_main0 (k : ℕ) (hk2 : k ≤ 2) (slot : ℕ) (P : List (Fin 2))
    (hsl : P.length ≤ slot) (hok : scanZerosOk8 0 (P.reverse ++ [1]) = true) (regs : List ℕ) :
    let ip' := (popBreakRev k P.reverse).reverse
    ∃ s, 1 ≤ s ∧
      nSteps zf390 s ⟨breakState390 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg390 pre (breakSlot k slot P) ip' regs) := by
  intro ip'
  by_cases hlt : k + 1 ≤ P.count 0
  · have hlt_rev : k + 1 ≤ P.reverse.count 0 := by rwa [List.count_reverse]
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := break_scan_to_64 k hk2 P.reverse hlt_rev LB01
      (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre) (regsTape regs))
    have hhead := popBreakRev_head_one k P.reverse hlt_rev
    have hip'_rev : ip'.reverse = 1 :: ip'.reverse.tail := by simpa [ip'] using hhead
    have hok' : scanZerosOk8 0 (ip'.reverse.tail ++ [1]) = true := by
      have hfull : scanZerosOk8 0 (ip'.reverse ++ [1]) = true := by
        simpa [ip'] using scanZerosOk8_popBreakRev k P.reverse hok
      rw [hip'_rev] at hfull
      exact scanZerosOk8_tail hfull
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_390 0 (by decide) ip'.reverse.tail.reverse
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
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := break_scan_to_64 k hk2 full_rev hfull0 default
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
    have hbounce := zf390Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_390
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
    nSteps zf390 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf390
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have h2 : step zf390
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan390 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf390
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hz2 : step zf390
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan390 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf390
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨60, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf390
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have h2 : step zf390
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan390 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨61, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf390
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hz2 : step zf390
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan390 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf390
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨61, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf390
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan390 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf390
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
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
  have hs1 : step zf390
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan390 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf390 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf390 (u₀ + 2)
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
      have ha1 := step_mk'_right390 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan390 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right390 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf390 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left390 (by rfl) _ _
  have he0 : step zf390 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left390 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan390 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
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
  have hf0 : step zf390 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right390 (by rfl) _ _
  have he1 : step zf390 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left390 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf393SelRight pre m regs))⟩ =
      some ⟨389, Tape.mk' LB01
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
  have hb0 : step zf390 ⟨60, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨63, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left390 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_390 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf393SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf390
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan390 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf390
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf390 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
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
  have hs1 : step zf390
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan390 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf390 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf390 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right390 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan390 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right390 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf390
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left390 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (@rootCfg390 pre (breakSlot 0 slot walked) (retStack walked)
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right390 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf390 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right390 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan390 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right390 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf390 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right390 (by rfl) L default
    have h2 : step zf390 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left390 (by rfl), default_cons_zero]
    have h3 : step zf390 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left390 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf390
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right390 (by rfl) _ _
    have h2 : step zf390
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right390 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan390 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf390 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left390 (by rfl) _ _
    have h4 : step zf390 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left390 (by rfl) _ _
    have h5 : step zf390
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right390 (by rfl) _ _
    have h6 : step zf390
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right390 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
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
  have hs1 : step zf390
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right390 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan390 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf390
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf390
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right390 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right390 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf390 s_sh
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
  have hscan_v := nSteps_mk'_right_scan390 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf390
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left390 (by rfl) _ _
  have hd1 : step zf390
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left390 (by rfl) _ _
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
    have hg0 : step zf390 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left390 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan390 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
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
    have hg1 : step zf390
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right390 (by rfl) _ _
    have hh1 : step zf390
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right390 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf390 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg390 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg390 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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

def regIncStage3_390 : Fin 11 → Fin 390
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
def regDecnzStage3_390 : Fin 11 → Fin 390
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

theorem isLeafState_iff (q : Fin 390) :
    (29 ≤ q.val ∧ q.val ≤ 50) ↔
      (∃ r : Fin 11, q = regIncStage3_390 r) ∨ (∃ r : Fin 11, q = regDecnzStage3_390 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 10) :
    zf390Trans (regIncStage3_390 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_390 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 10) :
    zf390Trans (regDecnzStage3_390 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_390 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 11) :
    zf390Trans (regIncStage3_390 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 11) :
    zf390Trans (regDecnzStage3_390 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf390 j ⟨regIncStage3_390 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_390 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf390Trans (regIncStage3_390 r) 1 =
        some (1, .right, regIncStage3_390 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right390 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf390 j ⟨regDecnzStage3_390 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_390 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf390Trans (regDecnzStage3_390 r) 1 =
        some (1, .right, regDecnzStage3_390 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right390 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf390 ↔ Zf393RegHalts`
-/

theorem leafReg390_inc_spec (q : Fin 390) (hl : isLeafState390 q = true) (hi : isLeafInc390 q = true) :
    q = regIncStage3_390 (leafReg390 q) := by
  revert q hl hi; decide

theorem leafReg390_decnz_spec (q : Fin 390) (hl : isLeafState390 q = true) (hi : isLeafInc390 q = false) :
    q = regDecnzStage3_390 (leafReg390 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 390) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 390 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape390_sound (q : Fin 390) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape390 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf390 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf390 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf390 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf390 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape390]
    rcases htr : zf390Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none390 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left390 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf390 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right390 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState390 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape390 q' (walked ++ [w]) rem' with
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

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 389`):
runs all `(11 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 11 - r.val`) followed by
`1.inc`, landing at `@rootCfg390 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape390 389 [] walked = .regLeaf (regIncStage3_390 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf390 s
        ⟨389, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg390 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf390 sw
        ⟨389, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_390 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape390_sound 389 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf390 s
        ⟨389, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (@rootCfg390 pre (breakSlot 0 slot walked) (retStack walked)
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
      have hs10 : step zf390
          ⟨regIncStage3_390 10, Tape.mk'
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
        have h := step_mk'_right390 (q := regIncStage3_390 10) (q' := 13) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf390Trans (regIncStage3_390 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf390
          ⟨regIncStage3_390 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right390 htr0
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

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 389`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape390 389 [] walked = .regLeaf (regDecnzStage3_390 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf390 s
        ⟨389, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg390 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg390 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf390 sw
        ⟨389, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_390 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape390_sound 389 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf390 s
        ⟨389, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg390 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg390 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
      have hs10 : step zf390
          ⟨regDecnzStage3_390 10, Tape.mk'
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
        have h := step_mk'_right390 (q := regDecnzStage3_390 10) (q' := 5) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf390Trans (regDecnzStage3_390 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf390
          ⟨regDecnzStage3_390 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right390 htr0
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




/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 54`), `zf390RegStep`, and `slot 20 -> 54` -/

def staysInDag390 : Fin 390 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf390Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState390 q') && staysInDag390 q' xs
    | _ => false

theorem staysInDag390_prefix (q : Fin 390) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag390 q w = true) :
    staysInDag390 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag390] at hw ⊢
      rcases htr : zf390Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape390_staysInDag (q : Fin 390) (walked p rest : List (Fin 2))
    (hp : staysInDag390 q p = true) :
    ∃ q', walkTape390 q walked (p ++ rest) = walkTape390 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag390] at hp
    rcases htr : zf390Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape390, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape390_zeros_tail (q : Fin 390) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape390 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape390]
    rcases zf390Trans q 0 with _ | ⟨w, d, q'⟩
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
          by_cases hleaf : isLeafState390 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape390_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag390 389 ip.dropLast = true) :
    match walkTape390 389 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape390_zeros_tail 389 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape390 389 [] (ip ++ List.replicate n 0) =
        walkTape390 389 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape390_staysInDag 389 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape390]
    rcases zf390Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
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
          by_cases hleaf : isLeafState390 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape390_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed390 : WalkRes390 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (11 - (leafReg390 q).val) + 3
  | .outOfFuel => 1000

def trailZeros : List (Fin 2) → ℕ
  | [] => 0
  | b :: xs => if b == 0 then trailZeros xs + 1 else 0

theorem scanZerosOk8_cons_rev (z : ℕ) (xs : List (Fin 2))
    (hok : scanZerosOk8 0 (xs ++ [1]) = true)
    (hz : ∀ k, k ≤ trailZeros xs → k + z ≤ 8) :
    scanZerosOk8 z (xs ++ [1]) = true := by
  induction xs generalizing z with
  | nil => simp [scanZerosOk8]
  | cons a rest ih =>
    rcases fin2_cases a with rfl | rfl
    · have htz : trailZeros (0 :: rest) = trailZeros rest + 1 := rfl
      have hz8 : ¬ (8 ≤ z) := by have := hz 1 (by rw [htz]; omega); omega
      simp only [List.cons_append, scanZerosOk8, Fin.isValue, BEq.rfl, ↓reduceIte, hz8]
      exact ih (z + 1) (scanZerosOk8_tail hok) (fun k hk => by
        have := hz (k + 1) (by rw [htz]; omega); omega)
    · exact hok

theorem scanZerosOk8_snoc_bit (walked : List (Fin 2)) (w : Fin 2)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (htz : (if w = 0 then trailZeros walked.reverse + 1 else 0) ≤ 8) :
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

def dagSafe390 : ℕ → Fin 390 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf390Trans q b with
      | none => depth + 1 ≤ 54
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 54 &&
        ((60 ≤ q'.val && q'.val ≤ 62) || (63 ≤ q'.val && q'.val ≤ 67 && q'.val - 63 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState390 q' then
          depth + 1 + (11 - (leafReg390 q').val) + 3 ≤ 54
        else
          dagSafe390 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

set_option maxHeartbeats 0 in
-- Exhaustive static DAG safety check across all paths from main().0.
theorem dagSafe390_root : dagSafe390 65 389 0 0 0 = true := by
  decide

theorem dagSafe390_sound (fuel : ℕ) (q : Fin 390) (walked rest : List (Fin 2))
    (hsafe : dagSafe390 fuel q walked.length (trailZeros walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape390 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 54 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape390 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape390 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 54 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag390 q suf = true) ∧
      ((60 ≤ q'.val ∧ q'.val ≤ 62) ∨ (63 ≤ q'.val ∧ q'.val ≤ 67 ∧ q'.val - 63 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape390 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape390 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState390 q' = true ∧
      w_l.length + (11 - (leafReg390 q').val) + 3 ≤ 54 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag390 q suf.dropLast = true ∧
        walkTape390 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape390 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape390 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe390] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe390, Bool.and_eq_true] at hsafe
      have hb : (match zf390Trans q b with
        | none => walked.length + 1 ≤ 54
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 54 &&
          ((60 ≤ q'.val && q'.val ≤ 62) || (63 ≤ q'.val && q'.val ≤ 67 && q'.val - 63 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState390 q' then
            walked.length + 1 + (11 - (leafReg390 q').val) + 3 ≤ 54
          else
            dagSafe390 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape390]
      rcases htr : zf390Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape390, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape390, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape390, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape390, htr]⟩
        | right =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨hwb, hnz, hrest⟩ := hb
          subst hwb
          simp only [BEq.rfl, ↓reduceIte]
          have hok' : scanZerosOk8 0 ((walked ++ [w]).reverse ++ [1]) = true :=
            scanZerosOk8_snoc_bit walked w hok hnz
          have hlen' : (walked ++ [w]).length = walked.length + 1 := by simp
          have htz' : trailZeros (walked ++ [w]).reverse =
              if w = 0 then trailZeros walked.reverse + 1 else 0 := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            rcases fin2_cases w with rfl | rfl <;> rfl
          have hcnt' : (walked ++ [w]).count 1 =
              if w = 1 then walked.count 1 + 1 else walked.count 1 := by
            rw [List.count_append]
            rcases fin2_cases w with rfl | rfl
            · exact Nat.add_zero _
            · rfl
          by_cases hleaf : isLeafState390 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape390, htr, hleaf]⟩,
              fun ext => by simp [walkTape390, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape390, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape390 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape390, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape390_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape390, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag390, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape390, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape390, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape390] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag390, htr, hleaf, hsuf_st], by
                  simp [walkTape390, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape390, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape390, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf390RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape390 389 [] (c.ip ++ List.replicate 65 0) with
  | .halt _ _ _ => none
  | .outOfFuel => none
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => some ⟨(popBreakRev 0 w.reverse).reverse, c.regs⟩
    | 61 => some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    | 62 => some ⟨(popBreakRev 2 w.reverse).reverse, c.regs⟩
    | 63 => some ⟨(popContinueRev 0 w.reverse).reverse, c.regs⟩
    | 64 => some ⟨(popContinueRev 1 w.reverse).reverse, c.regs⟩
    | 65 => some ⟨(popContinueRev 2 w.reverse).reverse, c.regs⟩
    | 66 => some ⟨(popContinueRev 3 w.reverse).reverse, c.regs⟩
    | 67 => some ⟨(popContinueRev 4 w.reverse).reverse, c.regs⟩
    | _ => none
  | .regLeaf q' w _ =>
    let r := (leafReg390 q').val
    let v := c.regs.getD r 0
    if isLeafInc390 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf390RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf390RegStep c).bind (zf390RegNSteps n)

def Zf390RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf390RegNSteps n c₀ = some c ∧ zf390RegStep c = none

def Zf390RegHalts : Prop :=
  Zf390RegHaltsFrom zf393RegInit

theorem zf390RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf390RegNSteps n c₀ = some c) (h2 : zf390RegStep c = some c') :
    zf390RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf390RegNSteps, h2]
  | succ m ih =>
    simp only [zf390RegNSteps] at h1 ⊢
    rcases hst : zf390RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf390RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf390RegNSteps (m + n) c₀ = (zf390RegNSteps m c₀).bind (zf390RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf390RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf390RegNSteps]
    rcases zf390RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot390 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape390 389 [] (c.ip ++ List.replicate 65 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => breakSlot 0 slot w
    | 61 => breakSlot 1 slot w
    | 62 => breakSlot 2 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg390 q').val
    let v := c.regs.getD r 0
    if isLeafInc390 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk390 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed390 (walkTape390 389 [] (ip ++ List.replicate 65 0)) ≤ slot

theorem stepSlotOk390_of_ge_54 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 54) (hsl : 54 ≤ slot) :
    stepSlotOk390 ip slot = true := by
  have hs := dagSafe390_sound 65 389 [] (ip ++ List.replicate 65 0) dagSafe390_root rfl (by simp)
  unfold stepSlotOk390
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape390 389 [] (ip ++ List.replicate 65 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed390]; omega
  · rw [hwalk] at hs; simp only [walkNeed390]; omega
  · rw [hwalk] at hs; simp only [walkNeed390]; omega
  · rw [hwalk] at hs; exact False.elim hs

/-- Forward 1-step simulation for `zf390` whenever `stepSlotOk390 c.ip slot = true`. -/
theorem tm_simulates_zf390RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 11) (hdag_in : staysInDag390 389 c.ip.dropLast = true)
    (hok_sl : stepSlotOk390 c.ip slot = true) :
    match zf390RegStep c with
    | none =>
      ∃ s ch, nSteps zf390 s (@rootCfg390 pre slot c.ip c.regs) = some ch ∧ step zf390 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 11 ∧ c'.ip.length ≤ 54 ∧
        staysInDag390 389 c'.ip.dropLast = true ∧ slot ≤ nextSlot390 c slot ∧
        nSteps zf390 s (@rootCfg390 pre slot c.ip c.regs) =
          some (@rootCfg390 pre (nextSlot390 c slot) c'.ip c'.regs) := by
  have hs := dagSafe390_sound 65 389 [] (c.ip ++ List.replicate 65 0) dagSafe390_root rfl (by simp)
  unfold stepSlotOk390 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf390RegStep nextSlot390
  rcases hwalk : walkTape390 389 [] (c.ip ++ List.replicate 65 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · -- halt
    rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed390] at hneed_sl
    have hmatch : ∃ r_s, walkTape390 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .halt q_h w_h r_s := by
      by_cases hpad : slot - c.ip.length ≤ 65
      · have hsplit : c.ip ++ List.replicate 65 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (65 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 65 0) ++ List.replicate (slot - c.ip.length - 65) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hws := walkTape390_sound 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg390 pre slot c.ip c.regs =
        treeWalkCfg 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg390, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · -- jumpLeft
    rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_lepad, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed390] at hneed_sl
    have hmatch : ∃ r_s, walkTape390 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .jumpLeft q' w_j r_s := by
      by_cases hpad : slot - c.ip.length ≤ 65
      · have hsplit : c.ip ++ List.replicate 65 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (65 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 65 0) ++ List.replicate (slot - c.ip.length - 65) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape390_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape390_sound 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg390 pre slot c.ip c.regs =
        treeWalkCfg 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg390, treeWalkCfg, ListBlank.append_assoc]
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
    rcases hq_cases with ⟨h60, h62⟩ | ⟨h63, h67, hcnt1⟩
    · -- break 0..2 (states 60..62)
      have hmatch_q : q'.val = 60 ∨ q'.val = 61 ∨ q'.val = 62 :=
        if h0 : q'.val = 60 then Or.inl h0
        else if h1 : q'.val = 61 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 62 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = breakState390 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag390_prefix 389 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState390 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag390_prefix 389 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState390 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 (popBreakRev_dropLast_prefix 2 w_j) (staysInDag390_prefix 389 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 2 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · -- continue 0..4 (states 63..67)
      have hmatch_q : q'.val = 63 ∨ q'.val = 64 ∨ q'.val = 65 ∨ q'.val = 66 ∨ q'.val = 67 :=
        if h0 : q'.val = 63 then Or.inl h0
        else if h1 : q'.val = 64 then Or.inr (Or.inl h1)
        else if h2 : q'.val = 65 then Or.inr (Or.inr (Or.inl h2))
        else if h3 : q'.val = 66 then Or.inr (Or.inr (Or.inr (Or.inl h3)))
        else if h4 : q'.val = 67 then Or.inr (Or.inr (Or.inr (Or.inr h4)))
        else False.elim (by omega)
      rcases hmatch_q with hq | hq | hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState390 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState390 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState390 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState390 3 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 3 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 3 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 ((List.dropLast_prefix _).trans (popContinueRev_prefix 3 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState390 4 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 4 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 4 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag390_prefix 389 ((List.dropLast_prefix _).trans (popContinueRev_prefix 4 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · -- regLeaf
    rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, hw_need, hw_lepad, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed390] at hneed_sl
    have hmatch : ∃ r_s, walkTape390 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .regLeaf q' w_l r_s := by
      by_cases hpad : slot - c.ip.length ≤ 65
      · have hsplit : c.ip ++ List.replicate 65 0 =
            (c.ip ++ List.replicate (slot - c.ip.length) 0) ++
              List.replicate (65 - (slot - c.ip.length)) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        exact hpfx _ _ hsplit (by simp; omega)
      · have hsplit : c.ip ++ List.replicate (slot - c.ip.length) 0 =
            (c.ip ++ List.replicate 65 0) ++ List.replicate (slot - c.ip.length - 65) 0 := by
          rw [List.append_assoc, ← List.replicate_add]; congr 2; omega
        rw [hsplit]; exact ⟨_, hext _⟩
    obtain ⟨r_s, hr_s⟩ := hmatch
    have hzt := walkTape390_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape390_sound 389 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg390 pre slot c.ip c.regs =
        ⟨389, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg390; rw [hcat]
    have hlt_r : (leafReg390 q').val < c.regs.length := hregs.symm ▸ (leafReg390 q').isLt
    have hgetD : c.regs.getD (leafReg390 q').val 0 = c.regs[(leafReg390 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg390 q').val hlt_r]
    have hw_l_le : w_l.length ≤ 54 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hw_need)
    have hip0_len : (retStack w_l).length ≤ 54 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
    have hdag0 : staysInDag390 389 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag390_prefix 389 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc390 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg390_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg390 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg390_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg390 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg390 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 54 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; exact hw_l_le)
        have hdag1 : staysInDag390 389 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag390_prefix 389 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

/-- Concrete checked step-with-slot simulator for bootstrapping `slot = 20 -> 54` in 53 steps. -/
def simStepWithSlot390 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk390 st.1.ip st.2 then
    match zf390RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot390 st.1 st.2)
  else none

def simNWithSlot390 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot390 st).bind (simNWithSlot390 n)

def ip53 : List (Fin 2) := [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1]
def regs53 : List ℕ := [0, 0, 4, 0, 0, 0, 0, 0, 1, 1, 0]
def cfg53 : Zf393RegCfg := ⟨ip53, regs53⟩

set_option maxHeartbeats 0 in
-- Concrete 53-step register simulation verifying slot growth from 20 to 54.
theorem sim53_reaches_54 :
    simNWithSlot390 53 (zf393RegInit, 20) = some (cfg53, 54) := by
  decide

theorem simNWithSlot390_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 54)
    (hdag : staysInDag390 389 c₀.ip.dropLast = true)
    (hsim : simNWithSlot390 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf390RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 11 ∧ c₁.ip.length ≤ 54 ∧
    staysInDag390 389 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf390 s (@rootCfg390 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg390 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot390, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot390, simStepWithSlot390] at hsim
    by_cases hok : stepSlotOk390 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf390RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf390RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot390 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf390RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot54_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 54)
    (hdag0 : staysInDag390 389 c₀.ip.dropLast = true) (hsl0 : 54 ≤ sl₀) :
    (eval (step zf390) (@rootCfg390 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf390RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf390RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 54 ≤ sl ∧
        c.regs.length = 11 ∧ c.ip.length ≤ 54 ∧ staysInDag390 389 c.ip.dropLast = true ∧
        zf390RegNSteps n c₀ = some c ∧
        nSteps zf390 s (@rootCfg390 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg390 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ m ih =>
        rcases ih with h | ⟨sl, s, c, hms, hsl, hregs, hip, hdag, hnm, htm⟩
        · exact Or.inl h
        · have hok := stepSlotOk390_of_ge_54 c.ip sl hip hsl
          have hstep := tm_simulates_zf390RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf390RegStep c with _ | c'
          · exact Or.inl ⟨m, c, hnm, hst⟩
          · rw [hst] at hstep
            obtain ⟨ds, hds, hregs', hip', hdag', hsl', hds_tm⟩ := hstep
            exact Or.inr ⟨nextSlot390 c sl, s + ds, c', by omega, le_trans hsl hsl',
              hregs', hip', hdag', zf390RegNSteps_snoc m c₀ c c' hnm hst,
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
    have hreach : ∀ k : ℕ, ∀ ck, zf390RegNSteps k c₀ = some ck →
        ∃ sl s, 54 ≤ sl ∧ ck.regs.length = 11 ∧ ck.ip.length ≤ 54 ∧
          staysInDag390 389 ck.ip.dropLast = true ∧
          nSteps zf390 s (@rootCfg390 pre sl₀ c₀.ip c₀.regs) =
            some (@rootCfg390 pre sl ck.ip ck.regs) := by
      intro k
      induction k with
      | zero =>
        intro ck h0; obtain rfl := Option.some.inj h0
        exact ⟨sl₀, 0, hsl0, hregs0, hip0, hdag0, rfl⟩
      | succ m ih =>
        intro ck hmk
        have hstep_dec : ∃ cm, zf390RegNSteps m c₀ = some cm ∧ zf390RegStep cm = some ck := by
          rw [show m + 1 = m + 1 from rfl, zf390RegNSteps_add] at hmk
          rcases hm : zf390RegNSteps m c₀ with _ | cm
          · rw [hm] at hmk; cases hmk
          · rw [hm, Option.bind_some] at hmk
            simp only [zf390RegNSteps] at hmk
            rcases hst : zf390RegStep cm with _ | c'
            · rw [hst] at hmk; cases hmk
            · rw [hst, Option.bind_some] at hmk
              exact ⟨cm, rfl, by rw [hst, Option.some.inj hmk]⟩
        obtain ⟨cm, hm, hst⟩ := hstep_dec
        obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := ih cm hm
        have hok := stepSlotOk390_of_ge_54 cm.ip sl hip hsl
        have hsim := tm_simulates_zf390RegStep_of_slot (pre := pre) hregs hdag hok
        rw [hst] at hsim
        obtain ⟨ds, _, hregs', hip', hdag', hsl', hds_tm⟩ := hsim
        exact ⟨nextSlot390 cm sl, s + ds, le_trans hsl hsl', hregs', hip', hdag',
          nSteps_bind_eq htm hds_tm⟩
    obtain ⟨sl, s, hsl, hregs, hip, hdag, htm⟩ := hreach n cf hnf
    have hok := stepSlotOk390_of_ge_54 cf.ip sl hip hsl
    have hsim := tm_simulates_zf390RegStep_of_slot (pre := pre) hregs hdag hok
    rw [hnone] at hsim
    obtain ⟨ds, ch, hds_tm, hch_none⟩ := hsim
    exact ⟨ch, s + ds, nSteps_bind_eq htm hds_tm, hch_none⟩

theorem zf390RegHalts_iff_from_cfg53 : Zf390RegHalts ↔ Zf390RegHaltsFrom cfg53 := by
  have : Fact (([0] : List ℕ) ≠ []) := ⟨by decide⟩
  have hstepN : zf390RegNSteps 53 zf393RegInit = some cfg53 :=
    (simNWithSlot390_sound (pre := [0]) 53 zf393RegInit cfg53 20 54 rfl (by decide) rfl
      sim53_reaches_54).1
  constructor
  · rintro ⟨n, c, hn, hnone⟩
    by_cases hlt : n < 53
    · have hN' : 53 = n + ((52 - n) + 1) := by omega
      rw [hN', zf390RegNSteps_add, hn, Option.bind_some] at hstepN
      simp only [zf390RegNSteps, hnone, Option.bind_none, reduceCtorEq] at hstepN
    · have hn' : n = 53 + (n - 53) := by omega
      rw [hn', zf390RegNSteps_add, hstepN, Option.bind_some] at hn
      exact ⟨n - 53, c, hn, hnone⟩
  · rintro ⟨n, c, hn, hnone⟩
    refine ⟨53 + n, c, ?_, hnone⟩
    rw [zf390RegNSteps_add, hstepN, Option.bind_some, hn]

theorem zf390_halts_from_root20_iff_zf390RegHalts :
    (eval (step zf390) (@rootCfg390 pre 20 [] (List.replicate 11 0))).Dom ↔ Zf390RegHalts := by
  obtain ⟨_, hregsN, hipN, hdagN, s₁, hs₁⟩ :=
    simNWithSlot390_sound (pre := pre) 53 zf393RegInit cfg53 20 54 rfl (by decide) rfl
      sim53_reaches_54
  dsimp only [zf393RegInit] at hs₁
  rw [nSteps_eval_dom hs₁, halts_from_slot54_iff hregsN hipN hdagN (le_refl 54),
    ← zf390RegHalts_iff_from_cfg53]

end GenericPrefix390

/-! ## 5. Structural `BTree` Flattening Equivalence (`Zf390RegHalts ↔ Zf393RegHalts`) -/

/-- Injection of non-`A_set` `zf393` states into `zf390`. -/

def iota390_0 (q : Fin 393) : Fin 390 :=
  if q.val < 16 then
    if q.val < 8 then
      if q.val < 4 then
        if q.val < 2 then
          if q.val < 1 then
            0
          else
            1
        else
          if q.val < 3 then
            2
          else
            3
      else
        if q.val < 6 then
          if q.val < 5 then
            4
          else
            5
        else
          if q.val < 7 then
            6
          else
            7
    else
      if q.val < 12 then
        if q.val < 10 then
          if q.val < 9 then
            8
          else
            9
        else
          if q.val < 11 then
            10
          else
            11
      else
        if q.val < 14 then
          if q.val < 13 then
            12
          else
            13
        else
          if q.val < 15 then
            14
          else
            15
  else
    if q.val < 24 then
      if q.val < 20 then
        if q.val < 18 then
          if q.val < 17 then
            16
          else
            17
        else
          if q.val < 19 then
            18
          else
            19
      else
        if q.val < 22 then
          if q.val < 21 then
            20
          else
            21
        else
          if q.val < 23 then
            22
          else
            23
    else
      if q.val < 28 then
        if q.val < 26 then
          if q.val < 25 then
            24
          else
            25
        else
          if q.val < 27 then
            26
          else
            27
      else
        if q.val < 30 then
          if q.val < 29 then
            28
          else
            29
        else
          if q.val < 31 then
            30
          else
            31

def iota390_1 (q : Fin 393) : Fin 390 :=
  if q.val < 48 then
    if q.val < 40 then
      if q.val < 36 then
        if q.val < 34 then
          if q.val < 33 then
            32
          else
            33
        else
          if q.val < 35 then
            34
          else
            35
      else
        if q.val < 38 then
          if q.val < 37 then
            36
          else
            37
        else
          if q.val < 39 then
            38
          else
            39
    else
      if q.val < 44 then
        if q.val < 42 then
          if q.val < 41 then
            40
          else
            41
        else
          if q.val < 43 then
            42
          else
            43
      else
        if q.val < 46 then
          if q.val < 45 then
            44
          else
            45
        else
          if q.val < 47 then
            46
          else
            47
  else
    if q.val < 56 then
      if q.val < 52 then
        if q.val < 50 then
          if q.val < 49 then
            48
          else
            49
        else
          if q.val < 51 then
            50
          else
            51
      else
        if q.val < 54 then
          if q.val < 53 then
            52
          else
            53
        else
          if q.val < 55 then
            54
          else
            55
    else
      if q.val < 60 then
        if q.val < 58 then
          if q.val < 57 then
            56
          else
            57
        else
          if q.val < 59 then
            389
          else
            389
      else
        if q.val < 62 then
          if q.val < 61 then
            59
          else
            60
        else
          if q.val < 63 then
            61
          else
            62

def iota390_2 (q : Fin 393) : Fin 390 :=
  if q.val < 80 then
    if q.val < 72 then
      if q.val < 68 then
        if q.val < 66 then
          if q.val < 65 then
            63
          else
            64
        else
          if q.val < 67 then
            65
          else
            66
      else
        if q.val < 70 then
          if q.val < 69 then
            67
          else
            389
        else
          if q.val < 71 then
            389
          else
            68
    else
      if q.val < 76 then
        if q.val < 74 then
          if q.val < 73 then
            69
          else
            70
        else
          if q.val < 75 then
            71
          else
            72
      else
        if q.val < 78 then
          if q.val < 77 then
            73
          else
            74
        else
          if q.val < 79 then
            75
          else
            76
  else
    if q.val < 88 then
      if q.val < 84 then
        if q.val < 82 then
          if q.val < 81 then
            77
          else
            78
        else
          if q.val < 83 then
            79
          else
            80
      else
        if q.val < 86 then
          if q.val < 85 then
            81
          else
            82
        else
          if q.val < 87 then
            83
          else
            84
    else
      if q.val < 92 then
        if q.val < 90 then
          if q.val < 89 then
            85
          else
            86
        else
          if q.val < 91 then
            87
          else
            88
      else
        if q.val < 94 then
          if q.val < 93 then
            89
          else
            90
        else
          if q.val < 95 then
            91
          else
            92

def iota390_3 (q : Fin 393) : Fin 390 :=
  if q.val < 112 then
    if q.val < 104 then
      if q.val < 100 then
        if q.val < 98 then
          if q.val < 97 then
            93
          else
            94
        else
          if q.val < 99 then
            95
          else
            389
      else
        if q.val < 102 then
          if q.val < 101 then
            389
          else
            389
        else
          if q.val < 103 then
            389
          else
            389
    else
      if q.val < 108 then
        if q.val < 106 then
          if q.val < 105 then
            389
          else
            389
        else
          if q.val < 107 then
            389
          else
            389
      else
        if q.val < 110 then
          if q.val < 109 then
            389
          else
            389
        else
          if q.val < 111 then
            389
          else
            389
  else
    if q.val < 120 then
      if q.val < 116 then
        if q.val < 114 then
          if q.val < 113 then
            389
          else
            389
        else
          if q.val < 115 then
            389
          else
            389
      else
        if q.val < 118 then
          if q.val < 117 then
            389
          else
            389
        else
          if q.val < 119 then
            389
          else
            389
    else
      if q.val < 124 then
        if q.val < 122 then
          if q.val < 121 then
            389
          else
            389
        else
          if q.val < 123 then
            389
          else
            389
      else
        if q.val < 126 then
          if q.val < 125 then
            389
          else
            389
        else
          if q.val < 127 then
            389
          else
            389

def iota390_4 (q : Fin 393) : Fin 390 :=
  if q.val < 144 then
    if q.val < 136 then
      if q.val < 132 then
        if q.val < 130 then
          if q.val < 129 then
            389
          else
            389
        else
          if q.val < 131 then
            389
          else
            389
      else
        if q.val < 134 then
          if q.val < 133 then
            389
          else
            389
        else
          if q.val < 135 then
            389
          else
            389
    else
      if q.val < 140 then
        if q.val < 138 then
          if q.val < 137 then
            389
          else
            389
        else
          if q.val < 139 then
            389
          else
            389
      else
        if q.val < 142 then
          if q.val < 141 then
            389
          else
            389
        else
          if q.val < 143 then
            389
          else
            389
  else
    if q.val < 152 then
      if q.val < 148 then
        if q.val < 146 then
          if q.val < 145 then
            389
          else
            389
        else
          if q.val < 147 then
            389
          else
            389
      else
        if q.val < 150 then
          if q.val < 149 then
            389
          else
            389
        else
          if q.val < 151 then
            389
          else
            389
    else
      if q.val < 156 then
        if q.val < 154 then
          if q.val < 153 then
            389
          else
            389
        else
          if q.val < 155 then
            389
          else
            389
      else
        if q.val < 158 then
          if q.val < 157 then
            389
          else
            389
        else
          if q.val < 159 then
            389
          else
            389

def iota390_5 (q : Fin 393) : Fin 390 :=
  if q.val < 176 then
    if q.val < 168 then
      if q.val < 164 then
        if q.val < 162 then
          if q.val < 161 then
            389
          else
            389
        else
          if q.val < 163 then
            389
          else
            389
      else
        if q.val < 166 then
          if q.val < 165 then
            389
          else
            389
        else
          if q.val < 167 then
            389
          else
            389
    else
      if q.val < 172 then
        if q.val < 170 then
          if q.val < 169 then
            389
          else
            389
        else
          if q.val < 171 then
            389
          else
            389
      else
        if q.val < 174 then
          if q.val < 173 then
            389
          else
            389
        else
          if q.val < 175 then
            389
          else
            389
  else
    if q.val < 184 then
      if q.val < 180 then
        if q.val < 178 then
          if q.val < 177 then
            389
          else
            389
        else
          if q.val < 179 then
            389
          else
            389
      else
        if q.val < 182 then
          if q.val < 181 then
            389
          else
            389
        else
          if q.val < 183 then
            389
          else
            389
    else
      if q.val < 188 then
        if q.val < 186 then
          if q.val < 185 then
            389
          else
            389
        else
          if q.val < 187 then
            389
          else
            389
      else
        if q.val < 190 then
          if q.val < 189 then
            389
          else
            389
        else
          if q.val < 191 then
            389
          else
            389

def iota390_6 (q : Fin 393) : Fin 390 :=
  if q.val < 208 then
    if q.val < 200 then
      if q.val < 196 then
        if q.val < 194 then
          if q.val < 193 then
            389
          else
            389
        else
          if q.val < 195 then
            389
          else
            389
      else
        if q.val < 198 then
          if q.val < 197 then
            389
          else
            389
        else
          if q.val < 199 then
            389
          else
            389
    else
      if q.val < 204 then
        if q.val < 202 then
          if q.val < 201 then
            389
          else
            389
        else
          if q.val < 203 then
            389
          else
            389
      else
        if q.val < 206 then
          if q.val < 205 then
            389
          else
            389
        else
          if q.val < 207 then
            389
          else
            389
  else
    if q.val < 216 then
      if q.val < 212 then
        if q.val < 210 then
          if q.val < 209 then
            389
          else
            389
        else
          if q.val < 211 then
            389
          else
            389
      else
        if q.val < 214 then
          if q.val < 213 then
            389
          else
            389
        else
          if q.val < 215 then
            389
          else
            389
    else
      if q.val < 220 then
        if q.val < 218 then
          if q.val < 217 then
            389
          else
            389
        else
          if q.val < 219 then
            389
          else
            389
      else
        if q.val < 222 then
          if q.val < 221 then
            389
          else
            389
        else
          if q.val < 223 then
            96
          else
            97

def iota390_7 (q : Fin 393) : Fin 390 :=
  if q.val < 240 then
    if q.val < 232 then
      if q.val < 228 then
        if q.val < 226 then
          if q.val < 225 then
            98
          else
            99
        else
          if q.val < 227 then
            389
          else
            389
      else
        if q.val < 230 then
          if q.val < 229 then
            389
          else
            389
        else
          if q.val < 231 then
            389
          else
            389
    else
      if q.val < 236 then
        if q.val < 234 then
          if q.val < 233 then
            389
          else
            389
        else
          if q.val < 235 then
            389
          else
            389
      else
        if q.val < 238 then
          if q.val < 237 then
            389
          else
            389
        else
          if q.val < 239 then
            389
          else
            389
  else
    if q.val < 248 then
      if q.val < 244 then
        if q.val < 242 then
          if q.val < 241 then
            389
          else
            389
        else
          if q.val < 243 then
            389
          else
            389
      else
        if q.val < 246 then
          if q.val < 245 then
            389
          else
            389
        else
          if q.val < 247 then
            389
          else
            389
    else
      if q.val < 252 then
        if q.val < 250 then
          if q.val < 249 then
            389
          else
            389
        else
          if q.val < 251 then
            389
          else
            389
      else
        if q.val < 254 then
          if q.val < 253 then
            389
          else
            389
        else
          if q.val < 255 then
            389
          else
            389

def iota390_8 (q : Fin 393) : Fin 390 :=
  if q.val < 272 then
    if q.val < 264 then
      if q.val < 260 then
        if q.val < 258 then
          if q.val < 257 then
            389
          else
            389
        else
          if q.val < 259 then
            389
          else
            389
      else
        if q.val < 262 then
          if q.val < 261 then
            389
          else
            389
        else
          if q.val < 263 then
            389
          else
            389
    else
      if q.val < 268 then
        if q.val < 266 then
          if q.val < 265 then
            389
          else
            389
        else
          if q.val < 267 then
            389
          else
            389
      else
        if q.val < 270 then
          if q.val < 269 then
            389
          else
            389
        else
          if q.val < 271 then
            389
          else
            389
  else
    if q.val < 280 then
      if q.val < 276 then
        if q.val < 274 then
          if q.val < 273 then
            389
          else
            389
        else
          if q.val < 275 then
            389
          else
            389
      else
        if q.val < 278 then
          if q.val < 277 then
            389
          else
            389
        else
          if q.val < 279 then
            389
          else
            389
    else
      if q.val < 284 then
        if q.val < 282 then
          if q.val < 281 then
            389
          else
            389
        else
          if q.val < 283 then
            389
          else
            389
      else
        if q.val < 286 then
          if q.val < 285 then
            389
          else
            389
        else
          if q.val < 287 then
            389
          else
            389

def iota390_9 (q : Fin 393) : Fin 390 :=
  if q.val < 304 then
    if q.val < 296 then
      if q.val < 292 then
        if q.val < 290 then
          if q.val < 289 then
            100
          else
            101
        else
          if q.val < 291 then
            102
          else
            103
      else
        if q.val < 294 then
          if q.val < 293 then
            104
          else
            105
        else
          if q.val < 295 then
            106
          else
            107
    else
      if q.val < 300 then
        if q.val < 298 then
          if q.val < 297 then
            108
          else
            109
        else
          if q.val < 299 then
            389
          else
            389
      else
        if q.val < 302 then
          if q.val < 301 then
            389
          else
            389
        else
          if q.val < 303 then
            389
          else
            389
  else
    if q.val < 312 then
      if q.val < 308 then
        if q.val < 306 then
          if q.val < 305 then
            389
          else
            389
        else
          if q.val < 307 then
            389
          else
            389
      else
        if q.val < 310 then
          if q.val < 309 then
            389
          else
            110
        else
          if q.val < 311 then
            111
          else
            112
    else
      if q.val < 316 then
        if q.val < 314 then
          if q.val < 313 then
            113
          else
            114
        else
          if q.val < 315 then
            115
          else
            116
      else
        if q.val < 318 then
          if q.val < 317 then
            117
          else
            118
        else
          if q.val < 319 then
            119
          else
            389

def iota390_10 (q : Fin 393) : Fin 390 :=
  if q.val < 336 then
    if q.val < 328 then
      if q.val < 324 then
        if q.val < 322 then
          if q.val < 321 then
            389
          else
            389
        else
          if q.val < 323 then
            389
          else
            389
      else
        if q.val < 326 then
          if q.val < 325 then
            389
          else
            389
        else
          if q.val < 327 then
            389
          else
            389
    else
      if q.val < 332 then
        if q.val < 330 then
          if q.val < 329 then
            389
          else
            389
        else
          if q.val < 331 then
            389
          else
            389
      else
        if q.val < 334 then
          if q.val < 333 then
            389
          else
            120
        else
          if q.val < 335 then
            121
          else
            122
  else
    if q.val < 344 then
      if q.val < 340 then
        if q.val < 338 then
          if q.val < 337 then
            123
          else
            124
        else
          if q.val < 339 then
            125
          else
            126
      else
        if q.val < 342 then
          if q.val < 341 then
            127
          else
            128
        else
          if q.val < 343 then
            129
          else
            130
    else
      if q.val < 348 then
        if q.val < 346 then
          if q.val < 345 then
            131
          else
            132
        else
          if q.val < 347 then
            133
          else
            134
      else
        if q.val < 350 then
          if q.val < 349 then
            135
          else
            136
        else
          if q.val < 351 then
            137
          else
            138

def iota390_11 (q : Fin 393) : Fin 390 :=
  if q.val < 368 then
    if q.val < 360 then
      if q.val < 356 then
        if q.val < 354 then
          if q.val < 353 then
            139
          else
            140
        else
          if q.val < 355 then
            141
          else
            142
      else
        if q.val < 358 then
          if q.val < 357 then
            143
          else
            144
        else
          if q.val < 359 then
            145
          else
            146
    else
      if q.val < 364 then
        if q.val < 362 then
          if q.val < 361 then
            147
          else
            148
        else
          if q.val < 363 then
            149
          else
            150
      else
        if q.val < 366 then
          if q.val < 365 then
            151
          else
            152
        else
          if q.val < 367 then
            153
          else
            154
  else
    if q.val < 376 then
      if q.val < 372 then
        if q.val < 370 then
          if q.val < 369 then
            155
          else
            156
        else
          if q.val < 371 then
            157
          else
            158
      else
        if q.val < 374 then
          if q.val < 373 then
            159
          else
            160
        else
          if q.val < 375 then
            161
          else
            162
    else
      if q.val < 380 then
        if q.val < 378 then
          if q.val < 377 then
            163
          else
            164
        else
          if q.val < 379 then
            165
          else
            166
      else
        if q.val < 382 then
          if q.val < 381 then
            167
          else
            168
        else
          if q.val < 383 then
            169
          else
            170

def iota390_12 (q : Fin 393) : Fin 390 :=
  if q.val < 388 then
    if q.val < 386 then
      if q.val < 385 then
        171
      else
        172
    else
      if q.val < 387 then
        173
      else
        174
  else
    if q.val < 390 then
      if q.val < 389 then
        175
      else
        176
    else
      if q.val < 391 then
        389
      else
        if q.val < 392 then
          389
        else
          389

def iota390 (q : Fin 393) : Fin 390 :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 32 then
        iota390_0 q
      else
        if q.val < 64 then
          iota390_1 q
        else
          iota390_2 q
    else
      if q.val < 128 then
        iota390_3 q
      else
        if q.val < 160 then
          iota390_4 q
        else
          iota390_5 q
  else
    if q.val < 288 then
      if q.val < 224 then
        iota390_6 q
      else
        if q.val < 256 then
          iota390_7 q
        else
          iota390_8 q
    else
      if q.val < 352 then
        if q.val < 320 then
          iota390_9 q
        else
          iota390_10 q
      else
        if q.val < 384 then
          iota390_11 q
        else
          iota390_12 q

def dag393Children_0 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 16 then
    if q.val < 8 then
      if q.val < 4 then
        if q.val < 2 then
          if q.val < 1 then
            none
          else
            none
        else
          if q.val < 3 then
            none
          else
            none
      else
        if q.val < 6 then
          if q.val < 5 then
            none
          else
            none
        else
          if q.val < 7 then
            none
          else
            none
    else
      if q.val < 12 then
        if q.val < 10 then
          if q.val < 9 then
            none
          else
            none
        else
          if q.val < 11 then
            none
          else
            none
      else
        if q.val < 14 then
          if q.val < 13 then
            none
          else
            none
        else
          if q.val < 15 then
            none
          else
            none
  else
    if q.val < 24 then
      if q.val < 20 then
        if q.val < 18 then
          if q.val < 17 then
            none
          else
            none
        else
          if q.val < 19 then
            none
          else
            none
      else
        if q.val < 22 then
          if q.val < 21 then
            none
          else
            none
        else
          if q.val < 23 then
            none
          else
            none
    else
      if q.val < 28 then
        if q.val < 26 then
          if q.val < 25 then
            none
          else
            none
        else
          if q.val < 27 then
            none
          else
            none
      else
        if q.val < 30 then
          if q.val < 29 then
            none
          else
            none
        else
          if q.val < 31 then
            none
          else
            none

def dag393Children_1 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 48 then
    if q.val < 40 then
      if q.val < 36 then
        if q.val < 34 then
          if q.val < 33 then
            none
          else
            none
        else
          if q.val < 35 then
            none
          else
            none
      else
        if q.val < 38 then
          if q.val < 37 then
            none
          else
            none
        else
          if q.val < 39 then
            none
          else
            none
    else
      if q.val < 44 then
        if q.val < 42 then
          if q.val < 41 then
            none
          else
            none
        else
          if q.val < 43 then
            none
          else
            none
      else
        if q.val < 46 then
          if q.val < 45 then
            none
          else
            none
        else
          if q.val < 47 then
            none
          else
            none
  else
    if q.val < 56 then
      if q.val < 52 then
        if q.val < 50 then
          if q.val < 49 then
            none
          else
            none
        else
          if q.val < 51 then
            none
          else
            none
      else
        if q.val < 54 then
          if q.val < 53 then
            none
          else
            none
        else
          if q.val < 55 then
            none
          else
            none
    else
      if q.val < 60 then
        if q.val < 58 then
          if q.val < 57 then
            none
          else
            none
        else
          if q.val < 59 then
            none
          else
            none
      else
        if q.val < 62 then
          if q.val < 61 then
            none
          else
            none
        else
          if q.val < 63 then
            none
          else
            none

def dag393Children_2 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 80 then
    if q.val < 72 then
      if q.val < 68 then
        if q.val < 66 then
          if q.val < 65 then
            none
          else
            none
        else
          if q.val < 67 then
            none
          else
            none
      else
        if q.val < 70 then
          if q.val < 69 then
            none
          else
            some (289, 70)
        else
          if q.val < 71 then
            some (294, 379)
          else
            none
    else
      if q.val < 76 then
        if q.val < 74 then
          if q.val < 73 then
            none
          else
            none
        else
          if q.val < 75 then
            none
          else
            none
      else
        if q.val < 78 then
          if q.val < 77 then
            none
          else
            none
        else
          if q.val < 79 then
            none
          else
            none
  else
    if q.val < 88 then
      if q.val < 84 then
        if q.val < 82 then
          if q.val < 81 then
            none
          else
            none
        else
          if q.val < 83 then
            none
          else
            none
      else
        if q.val < 86 then
          if q.val < 85 then
            none
          else
            none
        else
          if q.val < 87 then
            none
          else
            none
    else
      if q.val < 92 then
        if q.val < 90 then
          if q.val < 89 then
            none
          else
            none
        else
          if q.val < 91 then
            none
          else
            none
      else
        if q.val < 94 then
          if q.val < 93 then
            none
          else
            none
        else
          if q.val < 95 then
            none
          else
            none

def dag393Children_3 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 112 then
    if q.val < 104 then
      if q.val < 100 then
        if q.val < 98 then
          if q.val < 97 then
            none
          else
            none
        else
          if q.val < 99 then
            none
          else
            some (95, 100)
      else
        if q.val < 102 then
          if q.val < 101 then
            some (342, 101)
          else
            some (346, 102)
        else
          if q.val < 103 then
            some (352, 103)
          else
            some (356, 104)
    else
      if q.val < 108 then
        if q.val < 106 then
          if q.val < 105 then
            some (269, 105)
          else
            some (360, 106)
        else
          if q.val < 107 then
            some (269, 107)
          else
            some (364, 108)
      else
        if q.val < 110 then
          if q.val < 109 then
            some (269, 109)
          else
            some (366, 110)
        else
          if q.val < 111 then
            some (269, 111)
          else
            some (368, 112)
  else
    if q.val < 120 then
      if q.val < 116 then
        if q.val < 114 then
          if q.val < 113 then
            some (304, 113)
          else
            some (321, 114)
        else
          if q.val < 115 then
            some (277, 115)
          else
            some (265, 116)
      else
        if q.val < 118 then
          if q.val < 117 then
            some (320, 117)
          else
            some (257, 118)
        else
          if q.val < 119 then
            some (270, 119)
          else
            some (325, 120)
    else
      if q.val < 124 then
        if q.val < 122 then
          if q.val < 121 then
            some (319, 121)
          else
            some (249, 122)
        else
          if q.val < 123 then
            some (238, 123)
          else
            some (390, 124)
      else
        if q.val < 126 then
          if q.val < 125 then
            some (238, 125)
          else
            some (248, 126)
        else
          if q.val < 127 then
            some (323, 127)
          else
            some (270, 128)

def dag393Children_4 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 144 then
    if q.val < 136 then
      if q.val < 132 then
        if q.val < 130 then
          if q.val < 129 then
            some (245, 129)
          else
            some (321, 130)
        else
          if q.val < 131 then
            some (320, 131)
          else
            some (247, 132)
      else
        if q.val < 134 then
          if q.val < 133 then
            some (272, 133)
          else
            some (241, 134)
        else
          if q.val < 135 then
            some (392, 135)
          else
            some (298, 136)
    else
      if q.val < 140 then
        if q.val < 138 then
          if q.val < 137 then
            some (274, 137)
          else
            some (245, 138)
        else
          if q.val < 139 then
            some (285, 139)
          else
            some (247, 140)
      else
        if q.val < 142 then
          if q.val < 141 then
            some (278, 141)
          else
            some (241, 142)
        else
          if q.val < 143 then
            some (298, 143)
          else
            some (392, 144)
  else
    if q.val < 152 then
      if q.val < 148 then
        if q.val < 146 then
          if q.val < 145 then
            some (300, 145)
          else
            some (226, 146)
        else
          if q.val < 147 then
            some (300, 147)
          else
            some (329, 148)
      else
        if q.val < 150 then
          if q.val < 149 then
            some (271, 149)
          else
            some (254, 150)
        else
          if q.val < 151 then
            some (302, 151)
          else
            some (254, 152)
    else
      if q.val < 156 then
        if q.val < 154 then
          if q.val < 153 then
            some (271, 153)
          else
            some (323, 154)
        else
          if q.val < 155 then
            some (351, 155)
          else
            some (364, 156)
      else
        if q.val < 158 then
          if q.val < 157 then
            some (255, 157)
          else
            some (355, 158)
        else
          if q.val < 159 then
            some (366, 159)
          else
            some (255, 160)

def dag393Children_5 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 176 then
    if q.val < 168 then
      if q.val < 164 then
        if q.val < 162 then
          if q.val < 161 then
            some (231, 161)
          else
            some (329, 162)
        else
          if q.val < 163 then
            some (331, 163)
          else
            some (253, 164)
      else
        if q.val < 166 then
          if q.val < 165 then
            some (272, 165)
          else
            some (279, 166)
        else
          if q.val < 167 then
            some (325, 167)
          else
            some (259, 168)
    else
      if q.val < 172 then
        if q.val < 170 then
          if q.val < 169 then
            some (243, 169)
          else
            some (329, 170)
        else
          if q.val < 171 then
            some (273, 171)
          else
            some (329, 172)
      else
        if q.val < 174 then
          if q.val < 173 then
            some (226, 173)
          else
            some (327, 174)
        else
          if q.val < 175 then
            some (302, 175)
          else
            some (300, 176)
  else
    if q.val < 184 then
      if q.val < 180 then
        if q.val < 178 then
          if q.val < 177 then
            some (244, 177)
          else
            some (390, 178)
        else
          if q.val < 179 then
            some (273, 179)
          else
            some (274, 180)
      else
        if q.val < 182 then
          if q.val < 181 then
            some (302, 181)
          else
            some (390, 182)
        else
          if q.val < 183 then
            some (268, 183)
          else
            some (320, 184)
    else
      if q.val < 188 then
        if q.val < 186 then
          if q.val < 185 then
            some (275, 185)
          else
            some (327, 186)
        else
          if q.val < 187 then
            some (248, 187)
          else
            some (263, 188)
      else
        if q.val < 190 then
          if q.val < 189 then
            some (275, 189)
          else
            some (250, 190)
        else
          if q.val < 191 then
            some (304, 191)
          else
            some (257, 192)

def dag393Children_6 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 208 then
    if q.val < 200 then
      if q.val < 196 then
        if q.val < 194 then
          if q.val < 193 then
            some (276, 193)
          else
            some (79, 194)
        else
          if q.val < 195 then
            some (282, 195)
          else
            some (390, 196)
      else
        if q.val < 198 then
          if q.val < 197 then
            some (388, 197)
          else
            some (354, 198)
        else
          if q.val < 199 then
            some (366, 199)
          else
            some (93, 200)
    else
      if q.val < 204 then
        if q.val < 202 then
          if q.val < 201 then
            some (276, 201)
          else
            some (259, 202)
        else
          if q.val < 203 then
            some (231, 203)
          else
            some (270, 204)
      else
        if q.val < 206 then
          if q.val < 205 then
            some (300, 205)
          else
            some (267, 206)
        else
          if q.val < 207 then
            some (260, 207)
          else
            some (304, 208)
  else
    if q.val < 216 then
      if q.val < 212 then
        if q.val < 210 then
          if q.val < 209 then
            some (260, 209)
          else
            some (249, 210)
        else
          if q.val < 211 then
            some (319, 211)
          else
            some (277, 212)
      else
        if q.val < 214 then
          if q.val < 213 then
            some (327, 213)
          else
            some (261, 214)
        else
          if q.val < 215 then
            some (390, 215)
          else
            some (261, 216)
    else
      if q.val < 220 then
        if q.val < 218 then
          if q.val < 217 then
            some (277, 217)
          else
            some (250, 218)
        else
          if q.val < 219 then
            some (278, 219)
          else
            some (272, 220)
      else
        if q.val < 222 then
          if q.val < 221 then
            some (278, 221)
          else
            some (305, 222)
        else
          if q.val < 223 then
            none
          else
            none

def dag393Children_7 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 240 then
    if q.val < 232 then
      if q.val < 228 then
        if q.val < 226 then
          if q.val < 225 then
            none
          else
            none
        else
          if q.val < 227 then
            some (243, 227)
          else
            some (327, 228)
      else
        if q.val < 230 then
          if q.val < 229 then
            some (273, 229)
          else
            some (244, 230)
        else
          if q.val < 231 then
            some (329, 282)
          else
            some (253, 232)
    else
      if q.val < 236 then
        if q.val < 234 then
          if q.val < 233 then
            some (325, 233)
          else
            some (325, 234)
        else
          if q.val < 235 then
            some (300, 235)
          else
            some (259, 236)
      else
        if q.val < 238 then
          if q.val < 237 then
            some (271, 237)
          else
            some (283, 279)
        else
          if q.val < 239 then
            some (321, 239)
          else
            some (264, 240)
  else
    if q.val < 248 then
      if q.val < 244 then
        if q.val < 242 then
          if q.val < 241 then
            some (265, 278)
          else
            some (248, 242)
        else
          if q.val < 243 then
            some (270, 283)
          else
            some (246, 286)
      else
        if q.val < 246 then
          if q.val < 245 then
            some (327, 246)
          else
            some (267, 285)
        else
          if q.val < 247 then
            some (268, 279)
          else
            some (327, 264)
    else
      if q.val < 252 then
        if q.val < 250 then
          if q.val < 249 then
            some (263, 390)
          else
            some (320, 263)
        else
          if q.val < 251 then
            some (327, 251)
          else
            some (390, 252)
      else
        if q.val < 254 then
          if q.val < 253 then
            some (323, 325)
          else
            some (283, 273)
        else
          if q.val < 255 then
            some (279, 327)
          else
            some (358, 256)

def dag393Children_8 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 272 then
    if q.val < 264 then
      if q.val < 260 then
        if q.val < 258 then
          if q.val < 257 then
            some (368, 92)
          else
            some (319, 258)
        else
          if q.val < 259 then
            some (329, 390)
          else
            some (284, 325)
      else
        if q.val < 262 then
          if q.val < 261 then
            some (304, 280)
          else
            some (319, 262)
        else
          if q.val < 263 then
            some (304, 329)
          else
            some (320, 280)
    else
      if q.val < 268 then
        if q.val < 266 then
          if q.val < 265 then
            some (321, 287)
          else
            some (319, 266)
        else
          if q.val < 267 then
            some (298, 325)
          else
            some (281, 319)
      else
        if q.val < 270 then
          if q.val < 269 then
            some (390, 281)
          else
            some (313, 377)
        else
          if q.val < 271 then
            some (325, 331)
          else
            some (325, 390)
  else
    if q.val < 280 then
      if q.val < 276 then
        if q.val < 274 then
          if q.val < 273 then
            some (390, 325)
          else
            some (300, 302)
        else
          if q.val < 275 then
            some (390, 298)
          else
            some (320, 304)
      else
        if q.val < 278 then
          if q.val < 277 then
            some (305, 81)
          else
            some (319, 320)
        else
          if q.val < 279 then
            some (323, 331)
          else
            some (298, 300)
    else
      if q.val < 284 then
        if q.val < 282 then
          if q.val < 281 then
            some (319, 327)
          else
            some (390, 305)
        else
          if q.val < 283 then
            some (302, 298)
          else
            some (305, 298)
      else
        if q.val < 286 then
          if q.val < 285 then
            some (298, 302)
          else
            some (320, 321)
        else
          if q.val < 287 then
            some (329, 284)
          else
            some (304, 327)

def dag393Children_9 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 304 then
    if q.val < 296 then
      if q.val < 292 then
        if q.val < 290 then
          if q.val < 289 then
            none
          else
            none
        else
          if q.val < 291 then
            none
          else
            none
      else
        if q.val < 294 then
          if q.val < 293 then
            none
          else
            none
        else
          if q.val < 295 then
            none
          else
            none
    else
      if q.val < 300 then
        if q.val < 298 then
          if q.val < 297 then
            none
          else
            none
        else
          if q.val < 299 then
            some (304, 299)
          else
            some (347, 364)
      else
        if q.val < 302 then
          if q.val < 301 then
            some (304, 301)
          else
            some (353, 366)
        else
          if q.val < 303 then
            some (304, 303)
          else
            some (357, 368)
  else
    if q.val < 312 then
      if q.val < 308 then
        if q.val < 306 then
          if q.val < 305 then
            some (290, 372)
          else
            some (386, 306)
        else
          if q.val < 307 then
            some (315, 307)
          else
            some (380, 308)
      else
        if q.val < 310 then
          if q.val < 309 then
            some (83, 359)
          else
            none
        else
          if q.val < 311 then
            none
          else
            none
    else
      if q.val < 316 then
        if q.val < 314 then
          if q.val < 313 then
            none
          else
            none
        else
          if q.val < 315 then
            none
          else
            none
      else
        if q.val < 318 then
          if q.val < 317 then
            none
          else
            none
        else
          if q.val < 319 then
            none
          else
            some (304, 48)

def dag393Children_10 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 336 then
    if q.val < 328 then
      if q.val < 324 then
        if q.val < 322 then
          if q.val < 321 then
            some (304, 288)
          else
            some (319, 288)
        else
          if q.val < 323 then
            some (320, 288)
          else
            some (392, 324)
      else
        if q.val < 326 then
          if q.val < 325 then
            some (390, 392)
          else
            some (69, 326)
        else
          if q.val < 327 then
            some (322, 69)
          else
            some (69, 328)
    else
      if q.val < 332 then
        if q.val < 330 then
          if q.val < 329 then
            some (319, 69)
          else
            some (69, 330)
        else
          if q.val < 331 then
            some (304, 69)
          else
            some (392, 332)
      else
        if q.val < 334 then
          if q.val < 333 then
            some (325, 392)
          else
            none
        else
          if q.val < 335 then
            none
          else
            none
  else
    if q.val < 344 then
      if q.val < 340 then
        if q.val < 338 then
          if q.val < 337 then
            none
          else
            none
        else
          if q.val < 339 then
            none
          else
            none
      else
        if q.val < 342 then
          if q.val < 341 then
            none
          else
            none
        else
          if q.val < 343 then
            none
          else
            none
    else
      if q.val < 348 then
        if q.val < 346 then
          if q.val < 345 then
            none
          else
            none
        else
          if q.val < 347 then
            none
          else
            none
      else
        if q.val < 350 then
          if q.val < 349 then
            none
          else
            none
        else
          if q.val < 351 then
            none
          else
            none

def dag393Children_11 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 368 then
    if q.val < 360 then
      if q.val < 356 then
        if q.val < 354 then
          if q.val < 353 then
            none
          else
            none
        else
          if q.val < 355 then
            none
          else
            none
      else
        if q.val < 358 then
          if q.val < 357 then
            none
          else
            none
        else
          if q.val < 359 then
            none
          else
            none
    else
      if q.val < 364 then
        if q.val < 362 then
          if q.val < 361 then
            none
          else
            none
        else
          if q.val < 363 then
            none
          else
            none
      else
        if q.val < 366 then
          if q.val < 365 then
            none
          else
            none
        else
          if q.val < 367 then
            none
          else
            none
  else
    if q.val < 376 then
      if q.val < 372 then
        if q.val < 370 then
          if q.val < 369 then
            none
          else
            none
        else
          if q.val < 371 then
            none
          else
            none
      else
        if q.val < 374 then
          if q.val < 373 then
            none
          else
            none
        else
          if q.val < 375 then
            none
          else
            none
    else
      if q.val < 380 then
        if q.val < 378 then
          if q.val < 377 then
            none
          else
            none
        else
          if q.val < 379 then
            none
          else
            none
      else
        if q.val < 382 then
          if q.val < 381 then
            none
          else
            none
        else
          if q.val < 383 then
            none
          else
            none

def dag393Children_12 (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 388 then
    if q.val < 386 then
      if q.val < 385 then
        none
      else
        none
    else
      if q.val < 387 then
        none
      else
        none
  else
    if q.val < 390 then
      if q.val < 389 then
        none
      else
        none
    else
      if q.val < 391 then
        some (69, 391)
      else
        if q.val < 392 then
          some (320, 69)
        else
          some (321, 69)

def dag393Children (q : Fin 393) : Option (Fin 393 × Fin 393) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 32 then
        dag393Children_0 q
      else
        if q.val < 64 then
          dag393Children_1 q
        else
          dag393Children_2 q
    else
      if q.val < 128 then
        dag393Children_3 q
      else
        if q.val < 160 then
          dag393Children_4 q
        else
          dag393Children_5 q
  else
    if q.val < 288 then
      if q.val < 224 then
        dag393Children_6 q
      else
        if q.val < 256 then
          dag393Children_7 q
        else
          dag393Children_8 q
    else
      if q.val < 352 then
        if q.val < 320 then
          dag393Children_9 q
        else
          dag393Children_10 q
      else
        if q.val < 384 then
          dag393Children_11 q
        else
          dag393Children_12 q

def dag390Children_0 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 16 then
    if q.val < 8 then
      if q.val < 4 then
        if q.val < 2 then
          if q.val < 1 then
            none
          else
            none
        else
          if q.val < 3 then
            none
          else
            none
      else
        if q.val < 6 then
          if q.val < 5 then
            none
          else
            none
        else
          if q.val < 7 then
            none
          else
            none
    else
      if q.val < 12 then
        if q.val < 10 then
          if q.val < 9 then
            none
          else
            none
        else
          if q.val < 11 then
            none
          else
            none
      else
        if q.val < 14 then
          if q.val < 13 then
            none
          else
            none
        else
          if q.val < 15 then
            none
          else
            none
  else
    if q.val < 24 then
      if q.val < 20 then
        if q.val < 18 then
          if q.val < 17 then
            none
          else
            none
        else
          if q.val < 19 then
            none
          else
            none
      else
        if q.val < 22 then
          if q.val < 21 then
            none
          else
            none
        else
          if q.val < 23 then
            none
          else
            none
    else
      if q.val < 28 then
        if q.val < 26 then
          if q.val < 25 then
            none
          else
            none
        else
          if q.val < 27 then
            none
          else
            none
      else
        if q.val < 30 then
          if q.val < 29 then
            none
          else
            none
        else
          if q.val < 31 then
            none
          else
            none

def dag390Children_1 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 48 then
    if q.val < 40 then
      if q.val < 36 then
        if q.val < 34 then
          if q.val < 33 then
            none
          else
            none
        else
          if q.val < 35 then
            none
          else
            none
      else
        if q.val < 38 then
          if q.val < 37 then
            none
          else
            none
        else
          if q.val < 39 then
            none
          else
            none
    else
      if q.val < 44 then
        if q.val < 42 then
          if q.val < 41 then
            none
          else
            none
        else
          if q.val < 43 then
            none
          else
            none
      else
        if q.val < 46 then
          if q.val < 45 then
            none
          else
            none
        else
          if q.val < 47 then
            none
          else
            none
  else
    if q.val < 56 then
      if q.val < 52 then
        if q.val < 50 then
          if q.val < 49 then
            none
          else
            none
        else
          if q.val < 51 then
            none
          else
            none
      else
        if q.val < 54 then
          if q.val < 53 then
            none
          else
            none
        else
          if q.val < 55 then
            none
          else
            none
    else
      if q.val < 60 then
        if q.val < 58 then
          if q.val < 57 then
            none
          else
            none
        else
          if q.val < 59 then
            none
          else
            none
      else
        if q.val < 62 then
          if q.val < 61 then
            none
          else
            none
        else
          if q.val < 63 then
            none
          else
            none

def dag390Children_2 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 80 then
    if q.val < 72 then
      if q.val < 68 then
        if q.val < 66 then
          if q.val < 65 then
            none
          else
            none
        else
          if q.val < 67 then
            none
          else
            none
      else
        if q.val < 70 then
          if q.val < 69 then
            none
          else
            none
        else
          if q.val < 71 then
            none
          else
            none
    else
      if q.val < 76 then
        if q.val < 74 then
          if q.val < 73 then
            none
          else
            none
        else
          if q.val < 75 then
            none
          else
            none
      else
        if q.val < 78 then
          if q.val < 77 then
            none
          else
            none
        else
          if q.val < 79 then
            none
          else
            none
  else
    if q.val < 88 then
      if q.val < 84 then
        if q.val < 82 then
          if q.val < 81 then
            none
          else
            none
        else
          if q.val < 83 then
            none
          else
            none
      else
        if q.val < 86 then
          if q.val < 85 then
            none
          else
            none
        else
          if q.val < 87 then
            none
          else
            none
    else
      if q.val < 92 then
        if q.val < 90 then
          if q.val < 89 then
            none
          else
            none
        else
          if q.val < 91 then
            none
          else
            none
      else
        if q.val < 94 then
          if q.val < 93 then
            none
          else
            none
        else
          if q.val < 95 then
            none
          else
            none

def dag390Children_3 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 112 then
    if q.val < 104 then
      if q.val < 100 then
        if q.val < 98 then
          if q.val < 97 then
            none
          else
            none
        else
          if q.val < 99 then
            none
          else
            none
      else
        if q.val < 102 then
          if q.val < 101 then
            none
          else
            none
        else
          if q.val < 103 then
            none
          else
            none
    else
      if q.val < 108 then
        if q.val < 106 then
          if q.val < 105 then
            none
          else
            none
        else
          if q.val < 107 then
            none
          else
            none
      else
        if q.val < 110 then
          if q.val < 109 then
            none
          else
            none
        else
          if q.val < 111 then
            none
          else
            none
  else
    if q.val < 120 then
      if q.val < 116 then
        if q.val < 114 then
          if q.val < 113 then
            none
          else
            none
        else
          if q.val < 115 then
            none
          else
            none
      else
        if q.val < 118 then
          if q.val < 117 then
            none
          else
            none
        else
          if q.val < 119 then
            none
          else
            none
    else
      if q.val < 124 then
        if q.val < 122 then
          if q.val < 121 then
            none
          else
            none
        else
          if q.val < 123 then
            none
          else
            none
      else
        if q.val < 126 then
          if q.val < 125 then
            none
          else
            none
        else
          if q.val < 127 then
            none
          else
            none

def dag390Children_4 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 144 then
    if q.val < 136 then
      if q.val < 132 then
        if q.val < 130 then
          if q.val < 129 then
            none
          else
            none
        else
          if q.val < 131 then
            none
          else
            none
      else
        if q.val < 134 then
          if q.val < 133 then
            none
          else
            none
        else
          if q.val < 135 then
            none
          else
            none
    else
      if q.val < 140 then
        if q.val < 138 then
          if q.val < 137 then
            none
          else
            none
        else
          if q.val < 139 then
            none
          else
            none
      else
        if q.val < 142 then
          if q.val < 141 then
            none
          else
            none
        else
          if q.val < 143 then
            none
          else
            none
  else
    if q.val < 152 then
      if q.val < 148 then
        if q.val < 146 then
          if q.val < 145 then
            none
          else
            none
        else
          if q.val < 147 then
            none
          else
            none
      else
        if q.val < 150 then
          if q.val < 149 then
            none
          else
            none
        else
          if q.val < 151 then
            none
          else
            none
    else
      if q.val < 156 then
        if q.val < 154 then
          if q.val < 153 then
            none
          else
            none
        else
          if q.val < 155 then
            none
          else
            none
      else
        if q.val < 158 then
          if q.val < 157 then
            none
          else
            none
        else
          if q.val < 159 then
            none
          else
            none

def dag390Children_5 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 176 then
    if q.val < 168 then
      if q.val < 164 then
        if q.val < 162 then
          if q.val < 161 then
            none
          else
            none
        else
          if q.val < 163 then
            none
          else
            none
      else
        if q.val < 166 then
          if q.val < 165 then
            none
          else
            none
        else
          if q.val < 167 then
            none
          else
            none
    else
      if q.val < 172 then
        if q.val < 170 then
          if q.val < 169 then
            none
          else
            none
        else
          if q.val < 171 then
            none
          else
            none
      else
        if q.val < 174 then
          if q.val < 173 then
            none
          else
            none
        else
          if q.val < 175 then
            none
          else
            none
  else
    if q.val < 184 then
      if q.val < 180 then
        if q.val < 178 then
          if q.val < 177 then
            none
          else
            some (114, 164)
        else
          if q.val < 179 then
            some (151, 177)
          else
            some (153, 177)
      else
        if q.val < 182 then
          if q.val < 181 then
            some (179, 155)
          else
            some (178, 180)
        else
          if q.val < 183 then
            some (102, 159)
          else
            some (182, 48)
    else
      if q.val < 188 then
        if q.val < 186 then
          if q.val < 185 then
            some (183, 100)
          else
            some (182, 184)
        else
          if q.val < 187 then
            some (182, 100)
          else
            some (183, 186)
      else
        if q.val < 190 then
          if q.val < 189 then
            some (134, 151)
          else
            some (182, 188)
        else
          if q.val < 191 then
            some (106, 166)
          else
            some (101, 190)

def dag390Children_6 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 208 then
    if q.val < 200 then
      if q.val < 196 then
        if q.val < 194 then
          if q.val < 193 then
            some (191, 182)
          else
            some (100, 191)
        else
          if q.val < 195 then
            some (100, 193)
          else
            some (192, 194)
      else
        if q.val < 198 then
          if q.val < 197 then
            some (189, 195)
          else
            some (183, 196)
        else
          if q.val < 199 then
            some (192, 191)
          else
            some (183, 198)
    else
      if q.val < 204 then
        if q.val < 202 then
          if q.val < 201 then
            some (192, 193)
          else
            some (199, 200)
        else
          if q.val < 203 then
            some (186, 201)
          else
            some (197, 202)
      else
        if q.val < 206 then
          if q.val < 205 then
            some (183, 193)
          else
            some (204, 195)
        else
          if q.val < 207 then
            some (205, 204)
          else
            some (195, 206)
  else
    if q.val < 216 then
      if q.val < 212 then
        if q.val < 210 then
          if q.val < 209 then
            some (207, 195)
          else
            some (48, 191)
        else
          if q.val < 211 then
            some (192, 209)
          else
            some (183, 210)
      else
        if q.val < 214 then
          if q.val < 213 then
            some (186, 211)
          else
            some (187, 212)
        else
          if q.val < 215 then
            some (208, 213)
          else
            some (203, 214)
    else
      if q.val < 220 then
        if q.val < 218 then
          if q.val < 217 then
            some (187, 215)
          else
            some (185, 216)
        else
          if q.val < 219 then
            some (181, 217)
          else
            some (177, 218)
      else
        if q.val < 222 then
          if q.val < 221 then
            some (147, 219)
          else
            some (177, 220)
        else
          if q.val < 223 then
            some (143, 221)
          else
            some (139, 222)

def dag390Children_7 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 240 then
    if q.val < 232 then
      if q.val < 228 then
        if q.val < 226 then
          if q.val < 225 then
            some (133, 223)
          else
            some (129, 224)
        else
          if q.val < 227 then
            some (182, 210)
          else
            some (184, 226)
      else
        if q.val < 230 then
          if q.val < 229 then
            some (184, 227)
          else
            some (200, 204)
        else
          if q.val < 231 then
            some (204, 229)
          else
            some (230, 206)
    else
      if q.val < 236 then
        if q.val < 234 then
          if q.val < 233 then
            some (197, 231)
          else
            some (228, 232)
        else
          if q.val < 235 then
            some (225, 233)
          else
            some (92, 234)
      else
        if q.val < 238 then
          if q.val < 237 then
            some (200, 233)
          else
            some (212, 200)
        else
          if q.val < 239 then
            some (173, 116)
          else
            some (167, 80)
  else
    if q.val < 248 then
      if q.val < 244 then
        if q.val < 242 then
          if q.val < 241 then
            some (239, 146)
          else
            some (238, 240)
        else
          if q.val < 243 then
            some (200, 241)
          else
            some (242, 187)
      else
        if q.val < 246 then
          if q.val < 245 then
            some (243, 184)
          else
            some (207, 244)
        else
          if q.val < 247 then
            some (184, 186)
          else
            some (210, 227)
    else
      if q.val < 252 then
        if q.val < 250 then
          if q.val < 249 then
            some (200, 195)
          else
            some (241, 189)
        else
          if q.val < 251 then
            some (207, 249)
          else
            some (237, 250)
      else
        if q.val < 254 then
          if q.val < 253 then
            some (251, 204)
          else
            some (248, 252)
        else
          if q.val < 255 then
            some (189, 200)
          else
            some (253, 254)

def dag390Children_8 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 272 then
    if q.val < 264 then
      if q.val < 260 then
        if q.val < 258 then
          if q.val < 257 then
            some (247, 255)
          else
            some (246, 256)
        else
          if q.val < 259 then
            some (245, 257)
          else
            some (230, 258)
      else
        if q.val < 262 then
          if q.val < 261 then
            some (237, 259)
          else
            some (247, 231)
        else
          if q.val < 263 then
            some (184, 261)
          else
            some (246, 262)
    else
      if q.val < 268 then
        if q.val < 266 then
          if q.val < 265 then
            some (243, 263)
          else
            some (189, 264)
        else
          if q.val < 267 then
            some (189, 204)
          else
            some (140, 153)
      else
        if q.val < 270 then
          if q.val < 269 then
            some (182, 267)
          else
            some (266, 268)
        else
          if q.val < 271 then
            some (251, 269)
          else
            some (265, 270)
  else
    if q.val < 280 then
      if q.val < 276 then
        if q.val < 274 then
          if q.val < 273 then
            some (200, 242)
          else
            some (189, 268)
        else
          if q.val < 275 then
            some (273, 198)
          else
            some (144, 155)
      else
        if q.val < 278 then
          if q.val < 277 then
            some (182, 275)
          else
            some (189, 276)
        else
          if q.val < 279 then
            some (274, 277)
          else
            some (272, 278)
    else
      if q.val < 284 then
        if q.val < 282 then
          if q.val < 281 then
            some (268, 276)
          else
            some (210, 272)
        else
          if q.val < 283 then
            some (280, 281)
          else
            some (274, 276)
      else
        if q.val < 286 then
          if q.val < 285 then
            some (282, 283)
          else
            some (210, 284)
        else
          if q.val < 287 then
            some (279, 285)
          else
            some (271, 286)

def dag390Children_9 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 304 then
    if q.val < 296 then
      if q.val < 292 then
        if q.val < 290 then
          if q.val < 289 then
            some (195, 200)
          else
            some (274, 288)
        else
          if q.val < 291 then
            some (210, 276)
          else
            some (273, 290)
      else
        if q.val < 294 then
          if q.val < 293 then
            some (273, 210)
          else
            some (145, 155)
        else
          if q.val < 295 then
            some (293, 89)
          else
            some (249, 280)
    else
      if q.val < 300 then
        if q.val < 298 then
          if q.val < 297 then
            some (195, 195)
          else
            some (296, 268)
        else
          if q.val < 299 then
            some (277, 195)
          else
            some (297, 298)
      else
        if q.val < 302 then
          if q.val < 301 then
            some (295, 299)
          else
            some (300, 288)
        else
          if q.val < 303 then
            some (301, 249)
          else
            some (294, 302)
  else
    if q.val < 312 then
      if q.val < 308 then
        if q.val < 306 then
          if q.val < 305 then
            some (153, 303)
          else
            some (274, 206)
        else
          if q.val < 307 then
            some (304, 305)
          else
            some (306, 295)
      else
        if q.val < 310 then
          if q.val < 309 then
            some (279, 198)
          else
            some (298, 308)
        else
          if q.val < 311 then
            some (280, 198)
          else
            some (310, 286)
    else
      if q.val < 316 then
        if q.val < 314 then
          if q.val < 313 then
            some (309, 311)
          else
            some (195, 312)
        else
          if q.val < 315 then
            some (189, 290)
          else
            some (313, 314)
      else
        if q.val < 318 then
          if q.val < 317 then
            some (273, 315)
          else
            some (268, 281)
        else
          if q.val < 319 then
            some (273, 200)
          else
            some (280, 200)

def dag390Children_10 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 336 then
    if q.val < 328 then
      if q.val < 324 then
        if q.val < 322 then
          if q.val < 321 then
            some (318, 319)
          else
            some (317, 320)
        else
          if q.val < 323 then
            some (316, 321)
          else
            some (277, 200)
      else
        if q.val < 326 then
          if q.val < 325 then
            some (272, 186)
          else
            some (186, 226)
        else
          if q.val < 327 then
            some (324, 325)
          else
            some (323, 326)
    else
      if q.val < 332 then
        if q.val < 330 then
          if q.val < 329 then
            some (212, 325)
          else
            some (237, 328)
        else
          if q.val < 331 then
            some (327, 329)
          else
            some (322, 330)
      else
        if q.val < 334 then
          if q.val < 333 then
            some (248, 331)
          else
            some (230, 195)
        else
          if q.val < 335 then
            some (200, 333)
          else
            some (182, 201)
  else
    if q.val < 344 then
      if q.val < 340 then
        if q.val < 338 then
          if q.val < 337 then
            some (241, 78)
          else
            some (335, 336)
        else
          if q.val < 339 then
            some (334, 337)
          else
            some (332, 338)
      else
        if q.val < 342 then
          if q.val < 341 then
            some (307, 339)
          else
            some (142, 340)
        else
          if q.val < 343 then
            some (294, 341)
          else
            some (151, 342)
    else
      if q.val < 348 then
        if q.val < 346 then
          if q.val < 345 then
            some (138, 343)
          else
            some (230, 344)
        else
          if q.val < 347 then
            some (288, 345)
          else
            some (276, 254)
      else
        if q.val < 350 then
          if q.val < 349 then
            some (153, 90)
          else
            some (141, 348)
        else
          if q.val < 351 then
            some (175, 349)
          else
            some (347, 350)

def dag390Children_11 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 368 then
    if q.val < 360 then
      if q.val < 356 then
        if q.val < 354 then
          if q.val < 353 then
            some (76, 351)
          else
            some (352, 336)
        else
          if q.val < 355 then
            some (298, 302)
          else
            some (353, 354)
      else
        if q.val < 358 then
          if q.val < 357 then
            some (183, 182)
          else
            some (182, 182)
        else
          if q.val < 359 then
            some (186, 212)
          else
            some (211, 358)
    else
      if q.val < 364 then
        if q.val < 362 then
          if q.val < 361 then
            some (357, 359)
          else
            some (187, 210)
        else
          if q.val < 363 then
            some (356, 198)
          else
            some (361, 362)
      else
        if q.val < 366 then
          if q.val < 365 then
            some (183, 363)
          else
            some (200, 362)
        else
          if q.val < 367 then
            some (364, 365)
          else
            some (334, 231)
  else
    if q.val < 376 then
      if q.val < 372 then
        if q.val < 370 then
          if q.val < 369 then
            some (361, 367)
          else
            some (366, 368)
        else
          if q.val < 371 then
            some (360, 369)
          else
            some (248, 231)
      else
        if q.val < 374 then
          if q.val < 373 then
            some (371, 241)
          else
            some (370, 372)
        else
          if q.val < 375 then
            some (211, 373)
          else
            some (356, 374)
    else
      if q.val < 380 then
        if q.val < 378 then
          if q.val < 377 then
            some (242, 375)
          else
            some (268, 376)
        else
          if q.val < 379 then
            some (377, 96)
          else
            some (207, 378)
      else
        if q.val < 382 then
          if q.val < 381 then
            some (273, 379)
          else
            some (355, 380)
        else
          if q.val < 383 then
            some (346, 381)
          else
            some (292, 382)

def dag390Children_12 (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 387 then
    if q.val < 385 then
      some (291, 383)
    else
      if q.val < 386 then
        some (289, 384)
      else
        some (287, 385)
  else
    if q.val < 388 then
      some (260, 386)
    else
      if q.val < 389 then
        some (236, 387)
      else
        some (235, 388)

def dag390Children (q : Fin 390) : Option (Fin 390 × Fin 390) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 32 then
        dag390Children_0 q
      else
        if q.val < 64 then
          dag390Children_1 q
        else
          dag390Children_2 q
    else
      if q.val < 128 then
        dag390Children_3 q
      else
        if q.val < 160 then
          dag390Children_4 q
        else
          dag390Children_5 q
  else
    if q.val < 288 then
      if q.val < 224 then
        dag390Children_6 q
      else
        if q.val < 256 then
          dag390Children_7 q
        else
          dag390Children_8 q
    else
      if q.val < 352 then
        if q.val < 320 then
          dag390Children_9 q
        else
          dag390Children_10 q
      else
        if q.val < 384 then
          dag390Children_11 q
        else
          dag390Children_12 q


/-- Binary call-tree abstraction for associative DAG flattening. -/
inductive BTree (α : Type) where
  | leaf (a : α) : BTree α
  | node (l r : BTree α) : BTree α

def BTree.size {α : Type} : BTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.size + r.size

theorem BTree.size_pos {α : Type} (t : BTree α) : 0 < t.size := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node l r ihl _ => simp only [BTree.size]; omega

def BTree.leftDepth {α : Type} : BTree α → ℕ
  | .leaf _ => 0
  | .node l _ => l.leftDepth + 1

def BTree.maxLeftDepth {α : Type} : BTree α → ℕ
  | .leaf _ => 0
  | .node l r => max (l.leftDepth + 1) (max l.maxLeftDepth r.maxLeftDepth)

theorem BTree.leftDepth_le_maxLeftDepth {α : Type} (t : BTree α) :
    t.leftDepth ≤ t.maxLeftDepth := by
  cases t with
  | leaf _ => exact le_refl 0
  | node l r => simp only [BTree.leftDepth, BTree.maxLeftDepth]; exact Nat.le_max_left _ _

def BTree.pathAt {α : Type} : BTree α → ℕ → List (Fin 2)
  | .leaf _, _ => []
  | .node l r, k =>
    if k < l.size then 0 :: l.pathAt k
    else 1 :: r.pathAt (k - l.size)

def BTree.leafAt {α : Type} : BTree α → ℕ → α
  | .leaf a, _ => a
  | .node l r, k =>
    if k < l.size then l.leafAt k
    else r.leafAt (k - l.size)

def BTree.flatAcc {α : Type} : BTree α → List α → List α
  | .leaf a, acc => a :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

def BTree.flat {α : Type} (t : BTree α) : List α :=
  t.flatAcc []

theorem BTree.flatAcc_eq {α : Type} (t : BTree α) (acc : List α) :
    t.flatAcc acc = t.flat ++ acc := by
  induction t generalizing acc with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [BTree.flat, BTree.flatAcc]
    rw [ihl (r.flatAcc acc), ihr acc, ihl (r.flatAcc []), ihr [], List.append_nil,
      List.append_assoc]

theorem BTree.flat_node {α : Type} (l r : BTree α) :
    (BTree.node l r).flat = l.flat ++ r.flat := by
  unfold BTree.flat
  simp only [BTree.flatAcc]
  rw [BTree.flatAcc_eq l (r.flatAcc [])]
  rfl

theorem BTree.flat_length {α : Type} (t : BTree α) :
    t.flat.length = t.size := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    rw [BTree.flat_node, List.length_append, ihl, ihr]; rfl

theorem BTree.flat_getElem {α : Type} (t : BTree α) (k : ℕ) (hk : k < t.size) :
    t.flat[k]'(by rw [BTree.flat_length]; exact hk) = t.leafAt k := by
  induction t generalizing k with
  | leaf a =>
    have hk0 : k = 0 := by simp [BTree.size] at hk; omega
    subst hk0; rfl
  | node l r ihl ihr =>
    simp only [BTree.leafAt]
    have hnd := BTree.flat_node l r
    have hfl : l.flat.length = l.size := BTree.flat_length l
    by_cases hkl : k < l.size
    · simp only [hkl, ↓reduceIte]
      have hkl' : k < l.flat.length := by omega
      have hge : (BTree.node l r).flat[k]'(by rw [BTree.flat_length]; exact hk) = l.flat[k]'hkl' := by
        simp [hnd, List.getElem_append_left hkl']
      rw [hge, ihl k hkl]
    · simp only [hkl, ↓reduceIte]
      have hkr : k - l.size < r.size := by simp [BTree.size] at hk; omega
      have hkl' : l.flat.length ≤ k := by omega
      have hge : (BTree.node l r).flat[k]'(by rw [BTree.flat_length]; exact hk) =
          r.flat[k - l.flat.length]'(by rw [hfl, BTree.flat_length]; exact hkr) := by
        simp [hnd, List.getElem_append_right hkl']
      rw [hge]
      have hsub : k - l.flat.length = k - l.size := by omega
      simp only [hsub, ihr (k - l.size) hkr]

theorem BTree.pathAt_zero {α : Type} (t : BTree α) :
    t.pathAt 0 = List.replicate t.leftDepth 0 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl _ =>
    have hpos : 0 < l.size := l.size_pos
    simp only [BTree.pathAt, hpos, ↓reduceIte, BTree.leftDepth, List.replicate_succ, ihl]

theorem BTree.pathAt_last_count0 {α : Type} (t : BTree α) :
    (t.pathAt (t.size - 1)).count 0 = 0 := by
  induction t with
  | leaf _ => rfl
  | node l r _ ihr =>
    have hrpos := r.size_pos
    have hge : ¬ (l.size + r.size - 1 < l.size) := by omega
    have hsub : l.size + r.size - 1 - l.size = r.size - 1 := by omega
    simp only [BTree.size, BTree.pathAt, hge, ↓reduceIte, hsub,
      List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0), ihr]

theorem BTree.pathAt_lt_last_count0 {α : Type} (t : BTree α) (k : ℕ) (hk : k + 1 < t.size) :
    1 ≤ (t.pathAt k).count 0 := by
  induction t generalizing k with
  | leaf _ => simp [BTree.size] at hk
  | node l r _ ihr =>
    simp only [BTree.pathAt]
    by_cases hkl : k < l.size
    · simp only [hkl, ↓reduceIte, List.count_cons_self]; omega
    · simp only [hkl, ↓reduceIte, List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact ihr (k - l.size) (by simp [BTree.size] at hk; omega)

theorem BTree.pathAt_allZero_len {α : Type} (t : BTree α) (k : ℕ)
    (h1 : (t.pathAt k).count 1 = 0) :
    (t.pathAt k).length ≤ t.leftDepth := by
  induction t generalizing k with
  | leaf _ => exact le_refl 0
  | node l r ihl _ =>
    simp only [BTree.pathAt] at h1 ⊢
    by_cases hkl : k < l.size
    · simp only [hkl, ↓reduceIte, List.count_cons_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1
      simp only [hkl, ↓reduceIte, List.length_cons, BTree.leftDepth]
      have := ihl k h1; omega
    · simp only [hkl, ↓reduceIte, List.count_cons_self] at h1
      omega

theorem trailZeros_snoc_zero (xs : List (Fin 2)) :
    trailZeros (xs ++ [0]) = if xs.count 1 = 0 then xs.length + 1 else trailZeros xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.cons_append, trailZeros, Fin.isValue, BEq.rfl, ↓reduceIte,
        List.count_cons_of_ne (by decide : (0 : Fin 2) ≠ 1), List.length_cons, ih]
      split_ifs <;> omega
    · have h10 : ((1 : Fin 2) == 0) = false := rfl
      simp only [List.cons_append, trailZeros, h10, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_self]
      have hne : ¬ (rest.count 1 + 1 = 0) := by omega
      simp only [hne, ↓reduceIte]

theorem trailZeros_snoc_one (xs : List (Fin 2)) :
    trailZeros (xs ++ [1]) = trailZeros xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.cons_append, trailZeros, Fin.isValue, BEq.rfl, ↓reduceIte, ih]
    · rfl

theorem popContinueRev_zero_len_diff (rev : List (Fin 2)) :
    rev.length - (popContinueRev 0 rev).length = trailZeros rev := by
  induction rev with
  | nil => rfl
  | cons b rest ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.length_cons, popContinueRev, Fin.isValue, BEq.rfl, ↓reduceIte, trailZeros]
      have hle := popContinueRev_length_le 0 rest
      omega
    · have h10 : ((1 : Fin 2) == 0) = false := rfl
      simp only [popContinueRev, h10, Bool.false_eq_true, ↓reduceIte, trailZeros, Nat.sub_self]

theorem BTree.trailZeros_pathAt_le {α : Type} (t : BTree α) (k : ℕ) :
    trailZeros (t.pathAt k).reverse ≤ t.maxLeftDepth := by
  induction t generalizing k with
  | leaf _ => exact le_refl 0
  | node l r ihl ihr =>
    simp only [BTree.pathAt, BTree.maxLeftDepth]
    by_cases hkl : k < l.size
    · simp only [hkl, ↓reduceIte, List.reverse_cons, trailZeros_snoc_zero]
      by_cases h1 : (l.pathAt k).reverse.count 1 = 0
      · simp only [h1, ↓reduceIte, List.length_reverse]
        rw [List.count_reverse] at h1
        have hlen := l.pathAt_allZero_len k h1
        exact Nat.le_trans (Nat.add_le_add_right hlen 1) (Nat.le_max_left _ _)
      · simp only [h1, ↓reduceIte]
        exact Nat.le_trans (ihl k) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · simp only [hkl, ↓reduceIte, List.reverse_cons, trailZeros_snoc_one]
      exact Nat.le_trans (ihr (k - l.size)) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Pop-break decomposition on `p ++ sub` (reversed: `sub.reverse ++ p.reverse`). -/
theorem popBreakRev_append_gt (k : ℕ) (subRev pRev : List (Fin 2)) (h : k + 1 ≤ subRev.count 0) :
    popBreakRev k (subRev ++ pRev) = popBreakRev k subRev ++ pRev :=
  popBreakRev_append_of_le k subRev pRev h

theorem popBreakRev_append_eq (k : ℕ) (subRev pRev : List (Fin 2)) (h : subRev.count 0 = k) :
    popBreakRev k (subRev ++ pRev) = popBreakRev 0 pRev := by
  induction subRev generalizing k with
  | nil =>
    simp only [List.count_nil] at h; subst h; rfl
  | cons b xs ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.count_cons_self] at h
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.cons_append, popBreakRev]
        exact ih k' (by omega)
    · simp only [List.count_cons_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
      simp only [List.cons_append, popBreakRev]
      exact ih k h

theorem popContinueRev_append_gt (k : ℕ) (subRev pRev : List (Fin 2)) (h : k + 1 ≤ subRev.count 1) :
    popContinueRev k (subRev ++ pRev) = popContinueRev k subRev ++ pRev := by
  induction subRev generalizing k with
  | nil => simp at h
  | cons b xs ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.count_cons_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
      simp only [List.cons_append, popContinueRev]
      exact ih k h
    · simp only [List.count_cons_self] at h
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [List.cons_append, popContinueRev]
        exact ih k' (by omega)

theorem popContinueRev_append_eq (k : ℕ) (subRev pRev : List (Fin 2)) (h : subRev.count 1 = k) :
    popContinueRev k (subRev ++ pRev) = popContinueRev 0 pRev := by
  induction subRev generalizing k with
  | nil => simp only [List.count_nil] at h; subst h; rfl
  | cons b xs ih =>
    rcases fin2_cases b with rfl | rfl
    · simp only [List.count_cons_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
      simp only [List.cons_append, popContinueRev]
      exact ih k h
    · simp only [List.count_cons_self] at h
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.cons_append, popContinueRev]
        exact ih k' (by omega)

theorem retStack_cons_of_pos (b : Fin 2) (p : List (Fin 2)) (h0 : 1 ≤ p.count 0) :
    retStack (b :: p) = b :: retStack p := by
  unfold retStack
  rw [List.reverse_cons, popBreakRev_append_gt 0 p.reverse [b] (by rw [List.count_reverse]; exact h0),
    List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem retStack_cons_zero_of_zero (p : List (Fin 2)) (h0 : p.count 0 = 0) :
    retStack (0 :: p) = [1] := by
  unfold retStack
  rw [List.reverse_cons, popBreakRev_append_eq 0 p.reverse [0] (by rw [List.count_reverse]; exact h0)]
  rfl

theorem BTree.pathAt_retStack {α : Type} (t : BTree α) (k : ℕ) (hk : k + 1 < t.size) :
    ∃ m, m ≤ t.maxLeftDepth ∧ retStack (t.pathAt k) ++ List.replicate m 0 = t.pathAt (k + 1) := by
  induction t generalizing k with
  | leaf _ => simp [BTree.size] at hk
  | node l r ihl ihr =>
    by_cases hkl1 : k + 1 < l.size
    · have hkl : k < l.size := by omega
      simp only [BTree.pathAt, hkl, hkl1, ↓reduceIte]
      rw [retStack_cons_of_pos 0 (l.pathAt k) (l.pathAt_lt_last_count0 k hkl1)]
      obtain ⟨m, hm, heq⟩ := ihl k hkl1
      refine ⟨m, Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)), ?_⟩
      simp only [List.cons_append, heq]
    · by_cases heql : k + 1 = l.size
      · have hkl : k < l.size := by omega
        have hk_eq : k = l.size - 1 := by omega
        have hnot : ¬ (k + 1 < l.size) := by omega
        have hsub : k + 1 - l.size = 0 := by omega
        simp only [BTree.pathAt, hkl, hnot, ↓reduceIte, hsub, BTree.pathAt_zero]
        rw [retStack_cons_zero_of_zero (l.pathAt k) (by rw [hk_eq]; exact l.pathAt_last_count0)]
        refine ⟨r.leftDepth,
          Nat.le_trans r.leftDepth_le_maxLeftDepth
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), rfl⟩
      · have hnot1 : ¬ (k < l.size) := by omega
        have hnot2 : ¬ (k + 1 < l.size) := by omega
        have hkr1 : (k - l.size) + 1 < r.size := by simp [BTree.size] at hk; omega
        have hsub : k + 1 - l.size = (k - l.size) + 1 := by omega
        simp only [BTree.pathAt, hnot1, hnot2, ↓reduceIte, hsub]
        rw [retStack_cons_of_pos 1 (r.pathAt (k - l.size)) (r.pathAt_lt_last_count0 (k - l.size) hkr1)]
        obtain ⟨m, hm, heq⟩ := ihr (k - l.size) hkr1
        refine ⟨m, Nat.le_trans hm (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), ?_⟩
        simp only [List.cons_append, heq]

/-- Expand `dag393Children` / `dag390Children` into finite binary trees (sentinel `.leaf 0` on fuel 0). -/
def buildTree393 : ℕ → Fin 393 → BTree (Fin 393)
  | 0, _ => .leaf 0
  | fuel + 1, q =>
    match dag393Children q with
    | none => .leaf q
    | some (l, r) => .node (buildTree393 fuel l) (buildTree393 fuel r)

def buildTree390 : ℕ → Fin 390 → BTree (Fin 390)
  | 0, _ => .leaf 0
  | fuel + 1, q =>
    match dag390Children q with
    | none => .leaf q
    | some (l, r) => .node (buildTree390 fuel l) (buildTree390 fuel r)

def tree393 : BTree (Fin 393) := buildTree393 150 99
def tree390 : BTree (Fin 390) := buildTree390 45 389

def checkDagNode393 (q : Fin 393) : Bool :=
  match dag393Children q with
  | none => true
  | some (l, r) =>
    (!isLeafState q) &&
    (zf393Trans q 0 == some (0, .right, l)) &&
    (zf393Trans q 1 == some (1, .right, r))

def checkDagNode390 (q : Fin 390) : Bool :=
  match dag390Children q with
  | none => true
  | some (l, r) =>
    (!isLeafState390 q) &&
    (zf390Trans q 0 == some (0, .right, l)) &&
    (zf390Trans q 1 == some (1, .right, r))

def allBelow393 (p : Fin 393 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 393 then p ⟨n, h⟩ else true) && allBelow393 p n

theorem of_allBelow393 {p : Fin 393 → Bool} (h : allBelow393 p 393 = true) (q : Fin 393) :
    p q = true := by
  have aux : ∀ m, allBelow393 p m = true → ∀ j : Fin 393, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow393, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 393 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 393 h q q.isLt

def allBelow390 (p : Fin 390 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 390 then p ⟨n, h⟩ else true) && allBelow390 p n

theorem of_allBelow390 {p : Fin 390 → Bool} (h : allBelow390 p 390 = true) (q : Fin 390) :
    p q = true := by
  have aux : ∀ m, allBelow390 p m = true → ∀ j : Fin 390, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow390, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 390 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 390 h q q.isLt

theorem dag393_all_ok : allBelow393 checkDagNode393 393 = true := by rfl
theorem dag390_all_ok : allBelow390 checkDagNode390 390 = true := by rfl

theorem walkTape_of_buildTree393 (fuel : ℕ) (q : Fin 393) (k : ℕ)
    (hk : k < (buildTree393 fuel q).size)
    (hne0 : (buildTree393 fuel q).leafAt k ≠ 0) (walked rest : List (Fin 2)) :
    (if isLeafState q then .regLeaf q walked ((buildTree393 fuel q).pathAt k ++ rest)
     else walkTape q walked ((buildTree393 fuel q).pathAt k ++ rest)) =
    (if isLeafState ((buildTree393 fuel q).leafAt k) then
       .regLeaf ((buildTree393 fuel q).leafAt k) (walked ++ (buildTree393 fuel q).pathAt k) rest
     else walkTape ((buildTree393 fuel q).leafAt k) (walked ++ (buildTree393 fuel q).pathAt k) rest) := by
  induction fuel generalizing q k walked with
  | zero =>
    simp [buildTree393, BTree.leafAt] at hne0
  | succ fuel ih =>
    rcases hch : dag393Children q with _ | ⟨l, r⟩
    · simp only [buildTree393, hch, BTree.pathAt, BTree.leafAt, List.nil_append, List.append_nil]
    · simp only [buildTree393, hch] at hk hne0 ⊢
      have hd := of_allBelow393 dag393_all_ok q
      simp only [checkDagNode393, hch, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
      obtain ⟨⟨hnl, htr0⟩, htr1⟩ := hd
      simp only [hnl, Bool.false_eq_true, ↓reduceIte, BTree.pathAt, BTree.leafAt] at hne0 ⊢
      by_cases hkl : k < (buildTree393 fuel l).size
      · simp only [hkl, ↓reduceIte] at hne0 ⊢
        simp only [List.cons_append, walkTape, htr0, BEq.rfl, ↓reduceIte]
        have hih := ih l k hkl hne0 (walked ++ [0])
        simpa only [List.append_assoc, List.singleton_append] using hih
      · simp only [hkl, ↓reduceIte] at hne0 ⊢
        have hkr : k - (buildTree393 fuel l).size < (buildTree393 fuel r).size := by
          simp [BTree.size] at hk; omega
        simp only [List.cons_append, walkTape, htr1, BEq.rfl, ↓reduceIte]
        have hih := ih r (k - (buildTree393 fuel l).size) hkr hne0 (walked ++ [1])
        simpa only [List.append_assoc, List.singleton_append] using hih

theorem walkTape390_of_buildTree390 (fuel : ℕ) (q : Fin 390) (k : ℕ)
    (hk : k < (buildTree390 fuel q).size)
    (hne0 : (buildTree390 fuel q).leafAt k ≠ 0) (walked rest : List (Fin 2)) :
    (if isLeafState390 q then .regLeaf q walked ((buildTree390 fuel q).pathAt k ++ rest)
     else walkTape390 q walked ((buildTree390 fuel q).pathAt k ++ rest)) =
    (if isLeafState390 ((buildTree390 fuel q).leafAt k) then
       .regLeaf ((buildTree390 fuel q).leafAt k) (walked ++ (buildTree390 fuel q).pathAt k) rest
     else walkTape390 ((buildTree390 fuel q).leafAt k) (walked ++ (buildTree390 fuel q).pathAt k) rest) := by
  induction fuel generalizing q k walked with
  | zero =>
    simp [buildTree390, BTree.leafAt] at hne0
  | succ fuel ih =>
    rcases hch : dag390Children q with _ | ⟨l, r⟩
    · simp only [buildTree390, hch, BTree.pathAt, BTree.leafAt, List.nil_append, List.append_nil]
    · simp only [buildTree390, hch] at hk hne0 ⊢
      have hd := of_allBelow390 dag390_all_ok q
      simp only [checkDagNode390, hch, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
      obtain ⟨⟨hnl, htr0⟩, htr1⟩ := hd
      simp only [hnl, Bool.false_eq_true, ↓reduceIte, BTree.pathAt, BTree.leafAt] at hne0 ⊢
      by_cases hkl : k < (buildTree390 fuel l).size
      · simp only [hkl, ↓reduceIte] at hne0 ⊢
        simp only [List.cons_append, walkTape390, htr0, BEq.rfl, ↓reduceIte]
        have hih := ih l k hkl hne0 (walked ++ [0])
        simpa only [List.append_assoc, List.singleton_append] using hih
      · simp only [hkl, ↓reduceIte] at hne0 ⊢
        have hkr : k - (buildTree390 fuel l).size < (buildTree390 fuel r).size := by
          simp [BTree.size] at hk; omega
        simp only [List.cons_append, walkTape390, htr1, BEq.rfl, ↓reduceIte]
        have hih := ih r (k - (buildTree390 fuel l).size) hkr hne0 (walked ++ [1])
        simpa only [List.append_assoc, List.singleton_append] using hih

/-- Check `q` is a matching inc-leaf terminal (`State 48`). -/
def leafTermOk (q : Fin 393) : Bool :=
  isLeafState390 (iota390 q) && (isLeafInc q == isLeafInc390 (iota390 q)) &&
  (leafReg q == leafReg390 (iota390 q)) && isLeafInc q

/-- Check 0-only path from terminal state `q` terminates in `zfuel` steps and matches `zf390`. -/
def termZeroOk : ℕ → Fin 393 → ℕ → ℕ → Bool
  | 0, q, _, _ => if isLeafState q then leafTermOk q else false
  | zfuel + 1, q, zeros, ones =>
    if isLeafState q then leafTermOk q
    else (!isLeafState390 (iota390 q)) &&
      match zf393Trans q 0, zf390Trans (iota390 q) 0 with
      | none, none => true
      | some (w, .left, q'), some (w1, .left, q1') =>
        w == 0 && w1 == 0 && q1' == iota390 q' &&
        ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ zeros) ||
         (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ ones))
      | some (w, .right, q'), some (w1, .right, q1') =>
        w == 0 && w1 == 0 && q1' == iota390 q' &&
        if isLeafState q' then
          isLeafState390 q1' && (isLeafInc q' == isLeafInc390 q1') &&
          (leafReg q' == leafReg390 q1') && (isLeafInc q' || (1 ≤ zeros + 1))
        else
          (!isLeafState390 q1') && termZeroOk zfuel q' (zeros + 1) ones
      | _, _ => false

/-- Check that a terminal state `q` of `zf393` matches `zf390` via `iota390`, has 0-only depth ≤ 3
at every reachable node, terminates in `fuel` steps, and satisfies the `decnz`/`break`/`continue` bounds. -/
def termMatchOk : ℕ → Fin 393 → ℕ → ℕ → Bool
  | 0, q, _, _ => if isLeafState q then leafTermOk q else false
  | fuel + 1, q, zeros, ones =>
    if isLeafState q then leafTermOk q
    else (!isLeafState390 (iota390 q)) &&
      let chk (b : Fin 2) : Bool :=
        match zf393Trans q b, zf390Trans (iota390 q) b with
        | none, none => true
        | some (w, .left, q'), some (w1, .left, q1') =>
          w == 0 && w1 == 0 && q1' == iota390 q' &&
          ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ zeros) ||
           (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ ones))
        | some (w, .right, q'), some (w1, .right, q1') =>
          w == b && w1 == b && q1' == iota390 q' &&
          let nz := if w == 0 then zeros + 1 else zeros
          let no := if w == 1 then ones + 1 else ones
          if isLeafState q' then
            isLeafState390 q1' && (isLeafInc q' == isLeafInc390 q1') &&
            (leafReg q' == leafReg390 q1') && (isLeafInc q' || (1 ≤ nz))
          else
            (!isLeafState390 q1') && termMatchOk fuel q' nz no
        | _, _ => false
      termZeroOk 3 q zeros ones && chk 0 && chk 1

/-- Check membership among the 36 external terminal states of `A_set`. -/
def isValidOp3 (q : Fin 393) : Bool :=
  match q.val with
  | 48 => true
  | 79 => true
  | 81 => true
  | 83 => true
  | 92 => true
  | 93 => true
  | 95 => true
  | 222 => true
  | 288 => true
  | 289 => true
  | 290 => true
  | 294 => true
  | 313 => true
  | 315 => true
  | 342 => true
  | 346 => true
  | 347 => true
  | 351 => true
  | 352 => true
  | 353 => true
  | 354 => true
  | 355 => true
  | 356 => true
  | 357 => true
  | 358 => true
  | 359 => true
  | 360 => true
  | 364 => true
  | 366 => true
  | 368 => true
  | 372 => true
  | 377 => true
  | 379 => true
  | 380 => true
  | 386 => true
  | 388 => true
  | _ => false

def checkOp3 (q : Fin 393) : Bool :=
  !isValidOp3 q || ((q != 0) && (iota390 q != 0) && termMatchOk 15 q 0 0 && termZeroOk 3 q 0 0)

set_option maxHeartbeats 0 in
-- Kernel verification of all 36 external terminal sub-DAGs (357 non-terminals short-circuit).
theorem checkOp3_all : allBelow393 checkOp3 393 = true := by rfl

theorem validOp3_spec {q : Fin 393} (hv : isValidOp3 q = true) :
    q ≠ 0 ∧ iota390 q ≠ 0 ∧ termMatchOk 15 q 0 0 = true ∧ termZeroOk 3 q 0 0 = true := by
  have h := of_allBelow393 checkOp3_all q
  simp only [checkOp3, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

set_option maxHeartbeats 0 in
-- Exact 2,106-leaf flattening equality between the 218-node zf393 A_set DAG and 213-node zf390 A_set DAG.
theorem tree393_flat_eq : tree393.flat.map iota390 = tree390.flat := by rfl

set_option maxHeartbeats 0 in
-- Verify all 2,106 leaves of tree393 belong to the 36 validated external terminals.
theorem tree393_allValid : tree393.flat.all isValidOp3 = true := by rfl

set_option maxHeartbeats 0 in
-- Static max left-depth bounds guaranteeing 10 - m3 >= 3 and 65 - m1 >= 3.
theorem tree393_maxLeftDepth : tree393.maxLeftDepth ≤ 7 := by decide

set_option maxHeartbeats 0 in
-- Static max left-depth bound for tree390.
theorem tree390_maxLeftDepth : tree390.maxLeftDepth ≤ 8 := by decide

theorem tree_sizes_eq : tree393.size = tree390.size := by
  have h := congrArg List.length tree393_flat_eq
  rw [List.length_map, BTree.flat_length, BTree.flat_length] at h
  exact h

theorem tree_leaf_iota (k : ℕ) (hk : k < tree393.size) :
    iota390 (tree393.leafAt k) = tree390.leafAt k := by
  have hk1 : k < tree390.size := by rw [← tree_sizes_eq]; exact hk
  have h3 := BTree.flat_getElem tree393 k hk
  have h1 := BTree.flat_getElem tree390 k hk1
  have hget : (tree393.flat.map iota390)[k]'(by rw [List.length_map, BTree.flat_length]; exact hk) =
      tree390.flat[k]'(by rw [BTree.flat_length]; exact hk1) := by
    simp only [tree393_flat_eq]
  rw [List.getElem_map, h3, h1] at hget
  exact hget

theorem tree393_leaf_valid (k : ℕ) (hk : k < tree393.size) :
    isValidOp3 (tree393.leafAt k) = true := by
  have hall := List.all_eq_true.mp tree393_allValid
  have hmem : tree393.flat[k]'(by rw [BTree.flat_length]; exact hk) ∈ tree393.flat :=
    List.getElem_mem _
  rw [BTree.flat_getElem tree393 k hk] at hmem
  exact hall _ hmem

/-- Lockstep relation between `zf393` stacks and `zf390` stacks. -/
def IpRel (ip3 ip1 : List (Fin 2)) : Prop :=
  ∃ k : ℕ, k < tree393.size ∧
    ((∃ sub : List (Fin 2), ip3 = tree393.pathAt k ++ sub ∧ ip1 = tree390.pathAt k ++ sub) ∨
     (∃ m3 m1 : ℕ,
       ip3 ++ List.replicate m3 0 = tree393.pathAt k ∧
       ip1 ++ List.replicate m1 0 = tree390.pathAt k ∧
       m3 ≤ 7 ∧ m1 ≤ 8))

theorem ipRel_init : IpRel [] [] := by
  refine ⟨0, tree393.size_pos, Or.inr ⟨tree393.leftDepth, tree390.leftDepth, ?_, ?_, ?_, ?_⟩⟩
  · simp [BTree.pathAt_zero]
  · simp [BTree.pathAt_zero]
  · exact Nat.le_trans tree393.leftDepth_le_maxLeftDepth tree393_maxLeftDepth
  · exact Nat.le_trans tree390.leftDepth_le_maxLeftDepth tree390_maxLeftDepth

theorem ipRel_of_retStack (k : ℕ) (hk : k < tree393.size) :
    IpRel (retStack (tree393.pathAt k)) (retStack (tree390.pathAt k)) := by
  have hk1 : k < tree390.size := by rw [← tree_sizes_eq]; exact hk
  by_cases hlt : k + 1 < tree393.size
  · have hlt1 : k + 1 < tree390.size := by rw [← tree_sizes_eq]; exact hlt
    obtain ⟨m3, hm3, heq3⟩ := tree393.pathAt_retStack k hlt
    obtain ⟨m1, hm1, heq1⟩ := tree390.pathAt_retStack k hlt1
    exact ⟨k + 1, hlt, Or.inr ⟨m3, m1, heq3, heq1,
      Nat.le_trans hm3 tree393_maxLeftDepth, Nat.le_trans hm1 tree390_maxLeftDepth⟩⟩
  · have heq3 : k = tree393.size - 1 := by omega
    have heq1 : k = tree390.size - 1 := by rw [← tree_sizes_eq]; omega
    have h0_3 : retStack (tree393.pathAt k) = [] := by
      unfold retStack
      have hcnt : (tree393.pathAt k).reverse.count 0 = 0 := by
        rw [List.count_reverse, heq3]; exact tree393.pathAt_last_count0
      rw [(popBreakRev_overflow 0 (tree393.pathAt k).reverse (by omega)).1]; rfl
    have h0_1 : retStack (tree390.pathAt k) = [] := by
      unfold retStack
      have hcnt : (tree390.pathAt k).reverse.count 0 = 0 := by
        rw [List.count_reverse, heq1]; exact tree390.pathAt_last_count0
      rw [(popBreakRev_overflow 0 (tree390.pathAt k).reverse (by omega)).1]; rfl
    rw [h0_3, h0_1]
    exact ipRel_init

theorem ipRel_of_trim0 (k : ℕ) (hk : k < tree393.size) :
    IpRel (popContinueRev 0 (tree393.pathAt k).reverse).reverse
          (popContinueRev 0 (tree390.pathAt k).reverse).reverse := by
  have hp3 : (popContinueRev 0 (tree393.pathAt k).reverse).reverse ++
      List.replicate (trailZeros (tree393.pathAt k).reverse) 0 = tree393.pathAt k := by
    rw [← popContinueRev_zero_len_diff]
    have h := popContinueRev_zero_pad (tree393.pathAt k).reverse
    rw [List.reverse_reverse] at h
    exact h.symm
  have hp1 : (popContinueRev 0 (tree390.pathAt k).reverse).reverse ++
      List.replicate (trailZeros (tree390.pathAt k).reverse) 0 = tree390.pathAt k := by
    rw [← popContinueRev_zero_len_diff]
    have h := popContinueRev_zero_pad (tree390.pathAt k).reverse
    rw [List.reverse_reverse] at h
    exact h.symm
  exact ⟨k, hk, Or.inr ⟨_, _, hp3, hp1,
    Nat.le_trans (tree393.trailZeros_pathAt_le k) tree393_maxLeftDepth,
    Nat.le_trans (tree390.trailZeros_pathAt_le k) tree390_maxLeftDepth⟩⟩

def TermWalkMatch (p3 p1 : List (Fin 2)) (r3 : TreeOutcome) (r1 : WalkRes390) : Prop :=
  match r3, r1 with
  | .halt _ _ _, .halt _ _ _ => True
  | .jumpLeft q3 w3 _, .jumpLeft q1 w1 _ =>
    q1 = iota390 q3 ∧
    ∃ ws, w3 = p3 ++ ws ∧ w1 = p1 ++ ws ∧
      ((61 ≤ q3.val ∧ q3.val ≤ 63 ∧ q3.val - 61 ≤ ws.count 0) ∨
       (64 ≤ q3.val ∧ q3.val ≤ 68 ∧ q3.val - 64 ≤ ws.count 1))
  | .regLeaf q3 w3 _, .regLeaf q1 w1 _ =>
    isLeafInc q3 = isLeafInc390 q1 ∧ leafReg q3 = leafReg390 q1 ∧
    ∃ ws, w3 = p3 ++ ws ∧ w1 = p1 ++ ws ∧ (isLeafInc q3 = true ∨ 1 ≤ ws.count 0)
  | _, _ => False

theorem termZeroOk_step (zfuel : ℕ) (q : Fin 393) (p3 p1 wsub : List (Fin 2)) (m3 m1 : ℕ)
    (hm : termZeroOk zfuel q (wsub.count 0) (wsub.count 1) = true)
    (hm3 : zfuel ≤ m3) (hm1 : zfuel ≤ m1) :
    TermWalkMatch p3 p1
      (if isLeafState q then .regLeaf q (p3 ++ wsub) (List.replicate m3 0)
       else walkTape q (p3 ++ wsub) (List.replicate m3 0))
      (if isLeafState390 (iota390 q) then .regLeaf (iota390 q) (p1 ++ wsub) (List.replicate m1 0)
       else walkTape390 (iota390 q) (p1 ++ wsub) (List.replicate m1 0)) := by
  induction zfuel generalizing q wsub m3 m1 with
  | zero =>
    simp only [termZeroOk] at hm
    by_cases hlf : isLeafState q = true
    · simp only [hlf, ↓reduceIte, leafTermOk, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      obtain ⟨⟨⟨hlf1, hinc⟩, hreg⟩, hi⟩ := hm
      simp only [hlf1, ↓reduceIte, TermWalkMatch]
      exact ⟨hinc, hreg, wsub, rfl, rfl, Or.inl hi⟩
    · simp [hlf] at hm
  | succ zfuel ih =>
    by_cases hlf : isLeafState q = true
    · simp only [termZeroOk, hlf, ↓reduceIte, leafTermOk, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      obtain ⟨⟨⟨hlf1, hinc⟩, hreg⟩, hi⟩ := hm
      simp only [hlf1, ↓reduceIte, TermWalkMatch]
      exact ⟨hinc, hreg, wsub, rfl, rfl, Or.inl hi⟩
    · simp only [termZeroOk, hlf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at hm ⊢
      obtain ⟨hnl1, hm⟩ := hm
      simp only [hnl1, Bool.false_eq_true, ↓reduceIte]
      cases m3 with
      | zero => exfalso; omega
      | succ m3' =>
        cases m1 with
        | zero => exfalso; omega
        | succ m1' =>
          simp only [TermWalkMatch, List.replicate_succ, walkTape, walkTape390]
          rcases htr3 : zf393Trans q 0 with _ | ⟨w3, d3, q3'⟩ <;>
          rcases htr1 : zf390Trans (iota390 q) 0 with _ | ⟨w1, d1, q1'⟩
          · trivial
          · rw [htr3, htr1] at hm; simp at hm
          · rw [htr3, htr1] at hm; simp at hm
          · rw [htr3, htr1] at hm
            cases d3 <;> cases d1
            · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
              obtain ⟨⟨⟨hw3, hw1⟩, hq'⟩, hq⟩ := hm
              subst hw3; subst hw1; subst hq'
              simp only [BEq.rfl, ↓reduceIte]
              refine ⟨trivial, wsub, rfl, rfl, ?_⟩
              rcases hq with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, h2, h3⟩
            · simp at hm
            · simp at hm
            · simp only [Bool.and_eq_true, beq_iff_eq] at hm
              obtain ⟨⟨⟨hw3, hw1⟩, hq'⟩, hrest⟩ := hm
              subst hw3; subst hw1; subst hq'
              simp only [BEq.rfl, ↓reduceIte]
              have hz' : (wsub ++ [0]).count 0 = wsub.count 0 + 1 := by
                rw [List.count_append]; rfl
              have ho' : (wsub ++ [0]).count 1 = wsub.count 1 := by
                rw [List.count_append]; exact Nat.add_zero _
              by_cases hleaf : isLeafState q3' = true
              · simp only [hleaf, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                  decide_eq_true_eq] at hrest ⊢
                obtain ⟨⟨⟨hleaf1, hinc⟩, hreg⟩, hnz⟩ := hrest
                simp only [hleaf1, ↓reduceIte]
                refine ⟨hinc, hreg, wsub ++ [0], by simp [List.append_assoc],
                  by simp [List.append_assoc], ?_⟩
                rw [hz']; exact hnz
              · simp only [hleaf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  Bool.not_eq_true'] at hrest ⊢
                obtain ⟨hnl1', htz'⟩ := hrest
                simp only [hnl1', Bool.false_eq_true, ↓reduceIte]
                rw [← hz', ← ho'] at htz'
                have hih := ih q3' (wsub ++ [0]) m3' m1' htz' (by omega) (by omega)
                simp only [hleaf, hnl1', Bool.false_eq_true, ↓reduceIte] at hih
                simpa only [TermWalkMatch, List.append_assoc] using hih

theorem termMatchOk_sub (fuel : ℕ) (q : Fin 393) (p3 p1 wsub sub : List (Fin 2)) (m3 m1 : ℕ)
    (hm : termMatchOk fuel q (wsub.count 0) (wsub.count 1) = true)
    (hm3 : 3 ≤ m3) (hm1 : 3 ≤ m1) :
    TermWalkMatch p3 p1
      (if isLeafState q then .regLeaf q (p3 ++ wsub) (sub ++ List.replicate m3 0)
       else walkTape q (p3 ++ wsub) (sub ++ List.replicate m3 0))
      (if isLeafState390 (iota390 q) then .regLeaf (iota390 q) (p1 ++ wsub) (sub ++ List.replicate m1 0)
       else walkTape390 (iota390 q) (p1 ++ wsub) (sub ++ List.replicate m1 0)) := by
  induction fuel generalizing q wsub sub with
  | zero =>
    simp only [termMatchOk] at hm
    by_cases hlf : isLeafState q = true
    · simp only [hlf, ↓reduceIte, leafTermOk, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      obtain ⟨⟨⟨hlf1, hinc⟩, hreg⟩, hi⟩ := hm
      simp only [hlf1, ↓reduceIte, TermWalkMatch]
      exact ⟨hinc, hreg, wsub, rfl, rfl, Or.inl hi⟩
    · simp [hlf] at hm
  | succ fuel ih =>
    by_cases hlf : isLeafState q = true
    · simp only [termMatchOk, hlf, ↓reduceIte, leafTermOk, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      obtain ⟨⟨⟨hlf1, hinc⟩, hreg⟩, hi⟩ := hm
      simp only [hlf1, ↓reduceIte, TermWalkMatch]
      exact ⟨hinc, hreg, wsub, rfl, rfl, Or.inl hi⟩
    · simp only [termMatchOk, hlf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at hm ⊢
      obtain ⟨hnl1, ⟨htz, hb0⟩, hb1⟩ := hm
      simp only [hnl1, Bool.false_eq_true, ↓reduceIte]
      cases sub with
      | nil =>
        simp only [List.nil_append]
        have hstep := termZeroOk_step 3 q p3 p1 wsub m3 m1 htz hm3 hm1
        simp only [hlf, hnl1, Bool.false_eq_true, ↓reduceIte] at hstep
        exact hstep
      | cons b sub' =>
        have hb : (match zf393Trans q b, zf390Trans (iota390 q) b with
          | none, none => true
          | some (w, .left, q'), some (w1, .left, q1') =>
            w == 0 && w1 == 0 && q1' == iota390 q' &&
            ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ wsub.count 0) ||
             (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ wsub.count 1))
          | some (w, .right, q'), some (w1, .right, q1') =>
            w == b && w1 == b && q1' == iota390 q' &&
            let nz := if w == 0 then wsub.count 0 + 1 else wsub.count 0
            let no := if w == 1 then wsub.count 1 + 1 else wsub.count 1
            if isLeafState q' then
              isLeafState390 q1' && (isLeafInc q' == isLeafInc390 q1') &&
              (leafReg q' == leafReg390 q1') && (isLeafInc q' || (1 ≤ nz))
            else
              (!isLeafState390 q1') && termMatchOk fuel q' nz no
          | _, _ => false) = true := by
          rcases fin2_cases b with rfl | rfl
          · exact hb0
          · exact hb1
        simp only [TermWalkMatch, List.cons_append, walkTape, walkTape390]
        rcases htr3 : zf393Trans q b with _ | ⟨w3, d3, q3'⟩ <;>
        rcases htr1 : zf390Trans (iota390 q) b with _ | ⟨w1, d1, q1'⟩
        · trivial
        · rw [htr3, htr1] at hb; simp at hb
        · rw [htr3, htr1] at hb; simp at hb
        · rw [htr3, htr1] at hb
          cases d3 <;> cases d1
          · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
            obtain ⟨⟨⟨hw3, hw1⟩, hq'⟩, hq⟩ := hb
            subst hw3; subst hw1; subst hq'
            simp only [BEq.rfl, ↓reduceIte]
            refine ⟨trivial, wsub, rfl, rfl, ?_⟩
            rcases hq with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2, h3⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · simp at hb
          · simp at hb
          · simp only [Bool.and_eq_true, beq_iff_eq] at hb
            obtain ⟨⟨⟨hw3, hw1⟩, hq'⟩, hrest⟩ := hb
            subst w3; subst w1; subst q1'
            simp only [BEq.rfl, ↓reduceIte]
            have hz' : (wsub ++ [b]).count 0 = if b = 0 then wsub.count 0 + 1 else wsub.count 0 := by
              rw [List.count_append]
              rcases fin2_cases b with rfl | rfl
              · rfl
              · exact Nat.add_zero _
            have ho' : (wsub ++ [b]).count 1 = if b = 1 then wsub.count 1 + 1 else wsub.count 1 := by
              rw [List.count_append]
              rcases fin2_cases b with rfl | rfl
              · exact Nat.add_zero _
              · rfl
            by_cases hleaf : isLeafState q3' = true
            · simp only [hleaf, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                decide_eq_true_eq] at hrest ⊢
              obtain ⟨⟨⟨hleaf1, hinc⟩, hreg⟩, hnz⟩ := hrest
              simp only [hleaf1, ↓reduceIte]
              refine ⟨hinc, hreg, wsub ++ [b], by simp [List.append_assoc],
                by simp [List.append_assoc], ?_⟩
              rw [hz']; exact hnz
            · simp only [hleaf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                Bool.not_eq_true'] at hrest ⊢
              obtain ⟨hnl1', htm'⟩ := hrest
              simp only [hnl1', Bool.false_eq_true, ↓reduceIte]
              rw [← hz', ← ho'] at htm'
              have hih := ih q3' (wsub ++ [b]) sub' htm'
              simp only [hleaf, hnl1', Bool.false_eq_true, ↓reduceIte] at hih
              simpa only [TermWalkMatch, List.append_assoc] using hih

theorem ipRel_popBreak (k : ℕ) (hk : k < tree393.size) (j : ℕ) (ws : List (Fin 2)) (hj : j ≤ ws.count 0) :
    IpRel (popBreakRev j (tree393.pathAt k ++ ws).reverse).reverse
          (popBreakRev j (tree390.pathAt k ++ ws).reverse).reverse := by
  rw [List.reverse_append, List.reverse_append]
  have hcnt : ws.reverse.count 0 = ws.count 0 := List.count_reverse
  by_cases hgt : j + 1 ≤ ws.count 0
  · rw [popBreakRev_append_gt j ws.reverse (tree393.pathAt k).reverse (by omega),
        popBreakRev_append_gt j ws.reverse (tree390.pathAt k).reverse (by omega),
        List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
    exact ⟨k, hk, Or.inl ⟨(popBreakRev j ws.reverse).reverse, rfl, rfl⟩⟩
  · have heq : ws.reverse.count 0 = j := by omega
    rw [popBreakRev_append_eq j ws.reverse (tree393.pathAt k).reverse heq,
        popBreakRev_append_eq j ws.reverse (tree390.pathAt k).reverse heq]
    exact ipRel_of_retStack k hk

theorem ipRel_popContinue (k : ℕ) (hk : k < tree393.size) (j : ℕ) (ws : List (Fin 2)) (hj : j ≤ ws.count 1) :
    IpRel (popContinueRev j (tree393.pathAt k ++ ws).reverse).reverse
          (popContinueRev j (tree390.pathAt k ++ ws).reverse).reverse := by
  rw [List.reverse_append, List.reverse_append]
  have hcnt : ws.reverse.count 1 = ws.count 1 := List.count_reverse
  by_cases hgt : j + 1 ≤ ws.count 1
  · rw [popContinueRev_append_gt j ws.reverse (tree393.pathAt k).reverse (by omega),
        popContinueRev_append_gt j ws.reverse (tree390.pathAt k).reverse (by omega),
        List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
    exact ⟨k, hk, Or.inl ⟨(popContinueRev j ws.reverse).reverse, rfl, rfl⟩⟩
  · have heq : ws.reverse.count 1 = j := by omega
    rw [popContinueRev_append_eq j ws.reverse (tree393.pathAt k).reverse heq,
        popContinueRev_append_eq j ws.reverse (tree390.pathAt k).reverse heq]
    exact ipRel_of_trim0 k hk

theorem zf393_zf390_lockstep {c3 c1 : Zf393RegCfg}
    (hrel : IpRel c3.ip c1.ip) (hregs : c3.regs = c1.regs) :
    match zf393RegStep c3, zf390RegStep c1 with
    | none, none => True
    | some c3', some c1' => IpRel c3'.ip c1'.ip ∧ c3'.regs = c1'.regs
    | _, _ => False := by
  obtain ⟨k, hk, hcase⟩ := hrel
  have hk1 : k < tree390.size := by rw [← tree_sizes_eq]; exact hk
  have hop1 : iota390 (tree393.leafAt k) = tree390.leafAt k := tree_leaf_iota k hk
  obtain ⟨hne0_3, hne0_1, htm, htz0⟩ := validOp3_spec (tree393_leaf_valid k hk)
  have hne0_1' : tree390.leafAt k ≠ 0 := by rw [← hop1]; exact hne0_1
  have hwalk3 : ∀ rest, walkTape 99 [] (tree393.pathAt k ++ rest) =
      if isLeafState (tree393.leafAt k) then .regLeaf (tree393.leafAt k) (tree393.pathAt k) rest
      else walkTape (tree393.leafAt k) (tree393.pathAt k) rest := by
    intro rest
    have hw := walkTape_of_buildTree393 150 99 k hk hne0_3 [] rest
    have hnl : isLeafState 99 = false := rfl
    by_cases hlf : isLeafState (tree393.leafAt k) = true
    · have hlf' : isLeafState ((buildTree393 150 99).leafAt k) = true := hlf
      rw [ite_eq_left hlf]
      rw [hnl, ite_eq_right Bool.false_ne_true, ite_eq_left hlf', List.nil_append] at hw
      exact hw
    · have hlf' : ¬ isLeafState ((buildTree393 150 99).leafAt k) = true := hlf
      rw [ite_eq_right hlf]
      rw [hnl, ite_eq_right Bool.false_ne_true, ite_eq_right hlf', List.nil_append] at hw
      exact hw
  have hwalk1 : ∀ rest, walkTape390 389 [] (tree390.pathAt k ++ rest) =
      if isLeafState390 (tree390.leafAt k) then .regLeaf (tree390.leafAt k) (tree390.pathAt k) rest
      else walkTape390 (tree390.leafAt k) (tree390.pathAt k) rest := by
    intro rest
    have hw := walkTape390_of_buildTree390 45 389 k hk1 hne0_1' [] rest
    have hnl : isLeafState390 389 = false := rfl
    by_cases hlf : isLeafState390 (tree390.leafAt k) = true
    · have hlf' : isLeafState390 ((buildTree390 45 389).leafAt k) = true := hlf
      rw [ite_eq_left hlf]
      rw [hnl, ite_eq_right Bool.false_ne_true, ite_eq_left hlf', List.nil_append] at hw
      exact hw
    · have hlf' : ¬ isLeafState390 ((buildTree390 45 389).leafAt k) = true := hlf
      rw [ite_eq_right hlf]
      rw [hnl, ite_eq_right Bool.false_ne_true, ite_eq_right hlf', List.nil_append] at hw
      exact hw
  have hmatch : TermWalkMatch (tree393.pathAt k) (tree390.pathAt k)
      (walkTape 99 [] (c3.ip ++ List.replicate 10 0))
      (walkTape390 389 [] (c1.ip ++ List.replicate 65 0)) := by
    rcases hcase with ⟨sub, hip3, hip1⟩ | ⟨m3, m1, hip3, hip1, hm3, hm1⟩
    · rw [hip3, hip1, List.append_assoc, List.append_assoc, hwalk3, hwalk1, ← hop1]
      simpa using termMatchOk_sub 15 (tree393.leafAt k) (tree393.pathAt k) (tree390.pathAt k)
        [] sub 10 65 htm (by decide) (by decide)
    · have hpad3 : c3.ip ++ List.replicate 10 0 =
          tree393.pathAt k ++ List.replicate (10 - m3) 0 := by
        rw [← hip3, List.append_assoc, ← List.replicate_add]
        congr 2; omega
      have hpad1 : c1.ip ++ List.replicate 65 0 =
          tree390.pathAt k ++ List.replicate (65 - m1) 0 := by
        rw [← hip1, List.append_assoc, ← List.replicate_add]
        congr 2; omega
      rw [hpad3, hpad1, hwalk3, hwalk1, ← hop1]
      simpa using termZeroOk_step 3 (tree393.leafAt k)
        (tree393.pathAt k) (tree390.pathAt k) [] (10 - m3) (65 - m1) htz0
        (by omega) (by omega)
  unfold zf393RegStep zf390RegStep
  rcases h3 : walkTape 99 [] (c3.ip ++ List.replicate 10 0) with
    ⟨q3, w3, r3⟩ | ⟨q3, w3, r3⟩ | ⟨q3, w3, r3⟩ | _ <;>
  rcases h1 : walkTape390 389 [] (c1.ip ++ List.replicate 65 0) with
    ⟨q1, w1, r1⟩ | ⟨q1, w1, r1⟩ | ⟨q1, w1, r1⟩ | _ <;>
  rw [h3, h1] at hmatch <;>
  simp only [TermWalkMatch] at hmatch
  · trivial
  · obtain ⟨rfl, ws, rfl, rfl, hq⟩ := hmatch
    rcases hq with ⟨h61, h63, hcnt⟩ | ⟨h64, h68, hcnt⟩
    · have hq3 : q3.val = 61 ∨ q3.val = 62 ∨ q3.val = 63 :=
        if h0 : q3.val = 61 then Or.inl h0
        else if h1 : q3.val = 62 then Or.inr (Or.inl h1)
        else if h2 : q3.val = 63 then Or.inr (Or.inr h2)
        else False.elim (by omega)
      rcases hq3 with hv | hv | hv
      · have hq3e : q3 = 61 := by ext; exact hv
        have hv1 : (iota390 q3).val = 60 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k hk 0 ws (by omega), hregs⟩
      · have hq3e : q3 = 62 := by ext; exact hv
        have hv1 : (iota390 q3).val = 61 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k hk 1 ws (by omega), hregs⟩
      · have hq3e : q3 = 63 := by ext; exact hv
        have hv1 : (iota390 q3).val = 62 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k hk 2 ws (by omega), hregs⟩
    · have hq3 : q3.val = 64 ∨ q3.val = 65 ∨ q3.val = 66 ∨ q3.val = 67 ∨ q3.val = 68 :=
        if h0 : q3.val = 64 then Or.inl h0
        else if h1 : q3.val = 65 then Or.inr (Or.inl h1)
        else if h2 : q3.val = 66 then Or.inr (Or.inr (Or.inl h2))
        else if h3 : q3.val = 67 then Or.inr (Or.inr (Or.inr (Or.inl h3)))
        else if h4 : q3.val = 68 then Or.inr (Or.inr (Or.inr (Or.inr h4)))
        else False.elim (by omega)
      rcases hq3 with hv | hv | hv | hv | hv
      · have hq3e : q3 = 64 := by ext; exact hv
        have hv1 : (iota390 q3).val = 63 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k hk 0 ws (by omega), hregs⟩
      · have hq3e : q3 = 65 := by ext; exact hv
        have hv1 : (iota390 q3).val = 64 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k hk 1 ws (by omega), hregs⟩
      · have hq3e : q3 = 66 := by ext; exact hv
        have hv1 : (iota390 q3).val = 65 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k hk 2 ws (by omega), hregs⟩
      · have hq3e : q3 = 67 := by ext; exact hv
        have hv1 : (iota390 q3).val = 66 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k hk 3 ws (by omega), hregs⟩
      · have hq3e : q3 = 68 := by ext; exact hv
        have hv1 : (iota390 q3).val = 67 := by rw [hq3e]; rfl
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k hk 4 ws (by omega), hregs⟩
  · obtain ⟨hinc, hreg, ws, rfl, rfl, hnz⟩ := hmatch
    dsimp only
    rw [← hinc, ← hreg, ← hregs]
    by_cases hi : isLeafInc q3 = true
    · simp only [hi, ↓reduceIte]
      exact ⟨ipRel_popBreak k hk 0 ws (Nat.zero_le _), trivial⟩
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      have hcnt : 1 ≤ ws.count 0 := by
        rcases hnz with h | h
        · exact False.elim (hi h)
        · exact h
      by_cases hv : c3.regs.getD (leafReg q3).val 0 = 0
      · simp only [hv, BEq.rfl, ↓reduceIte]
        exact ⟨ipRel_popBreak k hk 1 ws hcnt, trivial⟩
      · have hv' : (c3.regs.getD (leafReg q3).val 0 == 0) = false := beq_false_of_ne hv
        simp only [hv, hv', Bool.false_eq_true, ↓reduceIte]
        exact ⟨ipRel_popBreak k hk 0 ws (Nat.zero_le _), trivial⟩

theorem zf393_zf390_nSteps (n : ℕ) (c3 c1 : Zf393RegCfg)
    (hrel : IpRel c3.ip c1.ip) (hregs : c3.regs = c1.regs) :
    match zf393RegNSteps n c3, zf390RegNSteps n c1 with
    | none, none => True
    | some c3', some c1' => IpRel c3'.ip c1'.ip ∧ c3'.regs = c1'.regs
    | _, _ => False := by
  induction n generalizing c3 c1 with
  | zero => exact ⟨hrel, hregs⟩
  | succ n ih =>
    have hst := zf393_zf390_lockstep hrel hregs
    simp only [zf393RegNSteps, zf390RegNSteps]
    rcases hs3 : zf393RegStep c3 with _ | c3' <;>
    rcases hs1 : zf390RegStep c1 with _ | c1' <;>
    rw [hs3, hs1] at hst
    · trivial
    · exact False.elim hst
    · exact False.elim hst
    · exact ih c3' c1' hst.1 hst.2

theorem zf390RegHalts_iff_zf393RegHalts : Zf390RegHalts ↔ Zf393RegHalts := by
  constructor
  · rintro ⟨n, c1, hn1, hnone1⟩
    have hn := zf393_zf390_nSteps n zf393RegInit zf393RegInit ipRel_init rfl
    rw [hn1] at hn
    rcases hn3 : zf393RegNSteps n zf393RegInit with _ | c3
    · rw [hn3] at hn; exact False.elim hn
    · rw [hn3] at hn
      have hst := zf393_zf390_lockstep hn.1 hn.2
      rw [hnone1] at hst
      rcases hs3 : zf393RegStep c3 with _ | c3'
      · exact ⟨n, c3, hn3, hs3⟩
      · rw [hs3] at hst; exact False.elim hst
  · rintro ⟨n, c3, hn3, hnone3⟩
    have hn := zf393_zf390_nSteps n zf393RegInit zf393RegInit ipRel_init rfl
    rw [hn3] at hn
    rcases hn1 : zf390RegNSteps n zf393RegInit with _ | c1
    · rw [hn1] at hn; exact False.elim hn
    · rw [hn1] at hn
      have hst := zf393_zf390_lockstep hn.1 hn.2
      rw [hnone3] at hst
      rcases hs1 : zf390RegStep c1 with _ | c1'
      · exact ⟨n, c1, hn1, hs1⟩
      · rw [hs1] at hst; exact False.elim hst

/-- Master theorem: `zf390` started at `main().0` (`State 389`) on any canonical root tape
`rootTape pre 20` (`pre ≠ []`) halts iff `Zf393RegHalts` halts. -/
theorem zf390_halts_from_root20_iff_zf393RegHalts (pre : List ℕ) [Fact (pre ≠ [])] :
    (eval (step zf390) ⟨389, ZfRootEntry.rootTape pre 20⟩).Dom ↔ Zf393RegHalts := by
  have hcfg : (⟨389, ZfRootEntry.rootTape pre 20⟩ : Cfg 390 2) =
      @rootCfg390 pre 20 [] (List.replicate 11 0) := rfl
  rw [hcfg, zf390_halts_from_root20_iff_zf390RegHalts (pre := pre), zf390RegHalts_iff_zf393RegHalts]

end ConjectureMachines.Zf390
