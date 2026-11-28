/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ZfRootEntry

/-!
# Intermediate 391-State ZF Machine (`Cryptids.Zf391`)

`zf391` is obtained from Wade's 393-state machine `zf393` by:
1. Compressing the pure-sequence `main()` binary DAG (`185 -> 184` states) with exact identical
   330-leaf flattening and `max_z_walked = 8` (never exceeding 8 consecutive zeros in any DAG path).
2. Eliminating `4.dispatch.9` (`State 59` in `zf393`), redirecting `(4.dispatch.8, 0)` directly to
   `5.root`.

This module proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that `zf391`
started at `main().0` (`State 390`) on any canonical root tape `rootTape pre 20` (`pre ≠ []`)
halts iff `Zf393RegHalts` halts.
-/

@[expose] public section

namespace ConjectureMachines.Zf391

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

/-! ## 1. Definition of `zf391` and Single-Step Lemmas -/

def zf391Trans_0 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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

def zf391Trans_1 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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

def zf391Trans_2 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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

def zf391Trans_3 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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

def zf391Trans_4 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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
          if a == 0 then some (0, .right, 59) else some (1, .right, 390)

def zf391Trans_5 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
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
          if a == 0 then some (0, .right, 103) else some (1, .right, 69)
    else
      if q.val < 70 then
        if a == 0 then some (0, .right, 108) else some (1, .right, 193)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 71) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 72)

def zf391Trans_6 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 78 then
    if q.val < 75 then
      if q.val < 73 then
        if a == 0 then some (0, .right, 73) else some (1, .right, 76)
      else
        if q.val < 74 then
          if a == 0 then some (0, .right, 29) else some (1, .right, 74)
        else
          if a == 0 then some (0, .right, 75) else some (0, .left, 61)
    else
      if q.val < 76 then
        if a == 0 then some (0, .right, 30) else some (1, .right, 30)
      else
        if q.val < 77 then
          if a == 0 then some (0, .right, 77) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 30) else some (1, .right, 103)
  else
    if q.val < 81 then
      if q.val < 79 then
        if a == 0 then some (0, .right, 70) else some (1, .right, 79)
      else
        if q.val < 80 then
          if a == 0 then some (0, .right, 166) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 70) else some (1, .right, 81)
    else
      if q.val < 82 then
        if a == 0 then some (0, .right, 170) else some (1, .right, 182)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 29) else some (1, .right, 83)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 185)

def zf391Trans_7 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 90 then
    if q.val < 87 then
      if q.val < 85 then
        if a == 0 then some (0, .right, 85) else some (1, .right, 89)
      else
        if q.val < 86 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 86)
        else
          if a == 0 then some (0, .right, 87) else some (1, .right, 88)
    else
      if q.val < 88 then
        if a == 0 then some (0, .right, 45) else some (0, .left, 64)
      else
        if q.val < 89 then
          if a == 0 then some (0, .right, 190) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 90)
  else
    if q.val < 93 then
      if q.val < 91 then
        if a == 0 then some (0, .right, 195) else some (0, .left, 61)
      else
        if q.val < 92 then
          if a == 0 then some (0, .right, 84) else some (1, .right, 196)
        else
          if a == 0 then some (0, .right, 84) else some (1, .right, 93)
    else
      if q.val < 94 then
        if a == 0 then some (0, .right, 162) else some (1, .right, 178)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 95) else some (1, .right, 96)
        else
          if a == 0 then some (0, .right, 39) else some (0, .left, 61)

def zf391Trans_8 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 102 then
    if q.val < 99 then
      if q.val < 97 then
        if a == 0 then some (0, .right, 157) else some (1, .right, 97)
      else
        if q.val < 98 then
          if a == 0 then some (0, .right, 176) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 99)
    else
      if q.val < 100 then
        if a == 0 then some (0, .right, 100) else none
      else
        if q.val < 101 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 101)
        else
          if a == 0 then some (0, .right, 102) else some (0, .left, 61)
  else
    if q.val < 105 then
      if q.val < 103 then
        if a == 0 then some (0, .right, 48) else some (1, .right, 48)
      else
        if q.val < 104 then
          if a == 0 then some (0, .right, 128) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 197) else some (1, .right, 105)
    else
      if q.val < 106 then
        if a == 0 then some (0, .right, 49) else some (1, .right, 106)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 107) else some (0, .left, 65)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 203)

def zf391Trans_9 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 114 then
    if q.val < 111 then
      if q.val < 109 then
        if a == 0 then some (0, .right, 187) else some (1, .right, 109)
      else
        if q.val < 110 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 110)
        else
          if a == 0 then some (0, .right, 111) else some (0, .left, 65)
    else
      if q.val < 112 then
        if a == 0 then some (0, .right, 44) else some (1, .right, 200)
      else
        if q.val < 113 then
          if a == 0 then some (0, .right, 118) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 161) else some (1, .right, 178)
  else
    if q.val < 117 then
      if q.val < 115 then
        if a == 0 then some (0, .right, 118) else some (1, .right, 115)
      else
        if q.val < 116 then
          if a == 0 then some (0, .right, 167) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 118) else some (1, .right, 117)
    else
      if q.val < 118 then
        if a == 0 then some (0, .right, 171) else some (1, .right, 182)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 104) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 120)

def zf391Trans_10 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 126 then
    if q.val < 123 then
      if q.val < 121 then
        if a == 0 then some (0, .right, 129) else some (1, .right, 121)
      else
        if q.val < 122 then
          if a == 0 then some (0, .right, 194) else some (1, .right, 122)
        else
          if a == 0 then some (0, .right, 82) else some (1, .right, 173)
    else
      if q.val < 124 then
        if a == 0 then some (0, .right, 43) else some (0, .left, 65)
      else
        if q.val < 125 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 123) else some (1, .right, 126)
  else
    if q.val < 129 then
      if q.val < 127 then
        if a == 0 then some (0, .right, 184) else some (0, .left, 66)
      else
        if q.val < 128 then
          if a == 0 then some (0, .right, 39) else some (1, .right, 124)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 124)
    else
      if q.val < 130 then
        if a == 0 then some (0, .right, 49) else some (1, .right, 130)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 123) else some (1, .right, 132)

def zf391Trans_11 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 138 then
    if q.val < 135 then
      if q.val < 133 then
        if a == 0 then some (0, .right, 202) else some (0, .left, 66)
      else
        if q.val < 134 then
          if a == 0 then some (0, .right, 118) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 118) else some (1, .right, 102)
    else
      if q.val < 136 then
        if a == 0 then some (0, .right, 133) else some (1, .right, 102)
      else
        if q.val < 137 then
          if a == 0 then some (0, .right, 134) else some (1, .right, 102)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 138)
  else
    if q.val < 141 then
      if q.val < 139 then
        if a == 0 then some (0, .right, 204) else some (1, .right, 206)
      else
        if q.val < 140 then
          if a == 0 then some (0, .right, 68) else some (1, .right, 140)
        else
          if a == 0 then some (0, .right, 136) else some (1, .right, 68)
    else
      if q.val < 142 then
        if a == 0 then some (0, .right, 68) else some (1, .right, 142)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 133) else some (1, .right, 68)
        else
          if a == 0 then some (0, .right, 68) else some (1, .right, 144)

def zf391Trans_12 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 150 then
    if q.val < 147 then
      if q.val < 145 then
        if a == 0 then some (0, .right, 118) else some (1, .right, 68)
      else
        if q.val < 146 then
          if a == 0 then some (0, .right, 206) else some (1, .right, 146)
        else
          if a == 0 then some (0, .right, 139) else some (1, .right, 206)
    else
      if q.val < 148 then
        if a == 0 then some (0, .right, 44) else some (0, .left, 64)
      else
        if q.val < 149 then
          if a == 0 then some (0, .right, 50) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 48) else some (0, .left, 64)
  else
    if q.val < 153 then
      if q.val < 151 then
        if a == 0 then some (0, .right, 151) else some (0, .left, 64)
      else
        if q.val < 152 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 153) else some (0, .left, 64)
    else
      if q.val < 154 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 46)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 155) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 44)

def zf391Trans_13 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 162 then
    if q.val < 159 then
      if q.val < 157 then
        if a == 0 then some (0, .right, 29) else some (0, .left, 63)
      else
        if q.val < 158 then
          if a == 0 then some (0, .right, 31) else some (1, .right, 158)
        else
          if a == 0 then some (0, .right, 159) else some (0, .left, 64)
    else
      if q.val < 160 then
        if a == 0 then some (0, .right, 42) else some (1, .right, 40)
      else
        if q.val < 161 then
          if a == 0 then some (0, .right, 33) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 150)
  else
    if q.val < 165 then
      if q.val < 163 then
        if a == 0 then some (0, .right, 33) else some (1, .right, 163)
      else
        if q.val < 164 then
          if a == 0 then some (0, .right, 164) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 48)
    else
      if q.val < 166 then
        if a == 0 then some (0, .right, 33) else some (1, .right, 154)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 35) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 35) else some (1, .right, 150)

def zf391Trans_14 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 174 then
    if q.val < 171 then
      if q.val < 169 then
        if a == 0 then some (0, .right, 35) else some (1, .right, 152)
      else
        if q.val < 170 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 154)
        else
          if a == 0 then some (0, .right, 37) else some (0, .left, 63)
    else
      if q.val < 172 then
        if a == 0 then some (0, .right, 37) else some (1, .right, 150)
      else
        if q.val < 173 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 152)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 63)
  else
    if q.val < 177 then
      if q.val < 175 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 175)
      else
        if q.val < 176 then
          if a == 0 then some (0, .right, 30) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 177)
    else
      if q.val < 178 then
        if a == 0 then some (0, .right, 32) else some (0, .left, 64)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 179)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 64)

def zf391Trans_15 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 186 then
    if q.val < 183 then
      if q.val < 181 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 181)
      else
        if q.val < 182 then
          if a == 0 then some (0, .right, 36) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 183)
    else
      if q.val < 184 then
        if a == 0 then some (0, .right, 38) else some (0, .left, 64)
      else
        if q.val < 185 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 147)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 149)
  else
    if q.val < 189 then
      if q.val < 187 then
        if a == 0 then some (0, .right, 41) else some (1, .right, 148)
      else
        if q.val < 188 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 188)
        else
          if a == 0 then some (0, .right, 189) else some (0, .left, 64)
    else
      if q.val < 190 then
        if a == 0 then some (0, .right, 48) else some (1, .right, 44)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 192)

def zf391Trans_16 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 198 then
    if q.val < 195 then
      if q.val < 193 then
        if a == 0 then some (0, .right, 40) else some (0, .left, 64)
      else
        if q.val < 194 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 149)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 148)
    else
      if q.val < 196 then
        if a == 0 then some (0, .right, 45) else some (0, .left, 63)
      else
        if q.val < 197 then
          if a == 0 then some (0, .right, 47) else some (0, .left, 63)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 198)
  else
    if q.val < 201 then
      if q.val < 199 then
        if a == 0 then some (0, .right, 199) else some (0, .left, 64)
      else
        if q.val < 200 then
          if a == 0 then some (0, .right, 50) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 201)
    else
      if q.val < 202 then
        if a == 0 then some (0, .right, 42) else some (0, .left, 64)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 147)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 149)

def zf391Trans_17 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 210 then
    if q.val < 207 then
      if q.val < 205 then
        if a == 0 then some (0, .right, 68) else some (1, .right, 205)
      else
        if q.val < 206 then
          if a == 0 then some (0, .right, 134) else some (1, .right, 68)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 68)
    else
      if q.val < 208 then
        if a == 0 then some (0, .right, 127) else some (1, .right, 191)
      else
        if q.val < 209 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 118)
  else
    if q.val < 213 then
      if q.val < 211 then
        if a == 0 then some (0, .right, 209) else some (1, .right, 135)
      else
        if q.val < 212 then
          if a == 0 then some (0, .right, 208) else some (1, .right, 210)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 211)
    else
      if q.val < 214 then
        if a == 0 then some (0, .right, 133) else some (1, .right, 134)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 212) else some (1, .right, 213)
        else
          if a == 0 then some (0, .right, 112) else some (1, .right, 139)

def zf391Trans_18 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 222 then
    if q.val < 219 then
      if q.val < 217 then
        if a == 0 then some (0, .right, 133) else some (1, .right, 215)
      else
        if q.val < 218 then
          if a == 0 then some (0, .right, 216) else some (1, .right, 134)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 204)
    else
      if q.val < 220 then
        if a == 0 then some (0, .right, 133) else some (1, .right, 218)
      else
        if q.val < 221 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 145)
        else
          if a == 0 then some (0, .right, 133) else some (1, .right, 141)
  else
    if q.val < 225 then
      if q.val < 223 then
        if a == 0 then some (0, .right, 134) else some (1, .right, 221)
      else
        if q.val < 224 then
          if a == 0 then some (0, .right, 118) else some (1, .right, 141)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 223)
    else
      if q.val < 226 then
        if a == 0 then some (0, .right, 137) else some (1, .right, 145)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 216) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 224) else some (1, .right, 226)

def zf391Trans_19 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 234 then
    if q.val < 231 then
      if q.val < 229 then
        if a == 0 then some (0, .right, 135) else some (1, .right, 227)
      else
        if q.val < 230 then
          if a == 0 then some (0, .right, 222) else some (1, .right, 228)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 228)
    else
      if q.val < 232 then
        if a == 0 then some (0, .right, 204) else some (1, .right, 137)
      else
        if q.val < 233 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 232) else some (1, .right, 133)
  else
    if q.val < 237 then
      if q.val < 235 then
        if a == 0 then some (0, .right, 134) else some (1, .right, 135)
      else
        if q.val < 236 then
          if a == 0 then some (0, .right, 233) else some (1, .right, 234)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 134)
    else
      if q.val < 238 then
        if a == 0 then some (0, .right, 141) else some (1, .right, 224)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 236) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 235) else some (1, .right, 238)

def zf391Trans_20 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 246 then
    if q.val < 243 then
      if q.val < 241 then
        if a == 0 then some (0, .right, 220) else some (1, .right, 239)
      else
        if q.val < 242 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 139)
        else
          if a == 0 then some (0, .right, 222) else some (1, .right, 204)
    else
      if q.val < 244 then
        if a == 0 then some (0, .right, 119) else some (1, .right, 112)
      else
        if q.val < 245 then
          if a == 0 then some (0, .right, 220) else some (1, .right, 243)
        else
          if a == 0 then some (0, .right, 242) else some (1, .right, 244)
  else
    if q.val < 249 then
      if q.val < 247 then
        if a == 0 then some (0, .right, 245) else some (1, .right, 206)
      else
        if q.val < 248 then
          if a == 0 then some (0, .right, 241) else some (1, .right, 246)
        else
          if a == 0 then some (0, .right, 240) else some (1, .right, 247)
    else
      if q.val < 250 then
        if a == 0 then some (0, .right, 204) else some (1, .right, 112)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 237) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 234) else some (1, .right, 250)

def zf391Trans_21 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 258 then
    if q.val < 255 then
      if q.val < 253 then
        if a == 0 then some (0, .right, 235) else some (1, .right, 251)
      else
        if q.val < 254 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 252)
        else
          if a == 0 then some (0, .right, 112) else some (1, .right, 253)
    else
      if q.val < 256 then
        if a == 0 then some (0, .right, 254) else some (1, .right, 245)
      else
        if q.val < 257 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 231) else some (1, .right, 256)
  else
    if q.val < 261 then
      if q.val < 259 then
        if a == 0 then some (0, .right, 112) else some (1, .right, 206)
      else
        if q.val < 260 then
          if a == 0 then some (0, .right, 258) else some (1, .right, 114)
        else
          if a == 0 then some (0, .right, 257) else some (1, .right, 259)
    else
      if q.val < 262 then
        if a == 0 then some (0, .right, 222) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 232)
        else
          if a == 0 then some (0, .right, 112) else some (1, .right, 114)

def zf391Trans_22 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 270 then
    if q.val < 267 then
      if q.val < 265 then
        if a == 0 then some (0, .right, 262) else some (1, .right, 263)
      else
        if q.val < 266 then
          if a == 0 then some (0, .right, 112) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 265)
    else
      if q.val < 268 then
        if a == 0 then some (0, .right, 264) else some (1, .right, 266)
      else
        if q.val < 269 then
          if a == 0 then some (0, .right, 114) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 264)
  else
    if q.val < 273 then
      if q.val < 271 then
        if a == 0 then some (0, .right, 268) else some (1, .right, 269)
      else
        if q.val < 272 then
          if a == 0 then some (0, .right, 141) else some (1, .right, 270)
        else
          if a == 0 then some (0, .right, 271) else some (1, .right, 143)
    else
      if q.val < 274 then
        if a == 0 then some (0, .right, 116) else some (1, .right, 112)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 272) else some (1, .right, 273)
        else
          if a == 0 then some (0, .right, 267) else some (1, .right, 274)

def zf391Trans_23 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 282 then
    if q.val < 279 then
      if q.val < 277 then
        if a == 0 then some (0, .right, 261) else some (1, .right, 275)
      else
        if q.val < 278 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 204)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 277)
    else
      if q.val < 280 then
        if a == 0 then some (0, .right, 114) else some (1, .right, 278)
      else
        if q.val < 281 then
          if a == 0 then some (0, .right, 276) else some (1, .right, 279)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 280)
  else
    if q.val < 285 then
      if q.val < 283 then
        if a == 0 then some (0, .right, 141) else some (1, .right, 116)
      else
        if q.val < 284 then
          if a == 0 then some (0, .right, 282) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 263) else some (1, .right, 283)
    else
      if q.val < 286 then
        if a == 0 then some (0, .right, 284) else some (1, .right, 141)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 281) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 229) else some (1, .right, 286)

def zf391Trans_24 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 294 then
    if q.val < 291 then
      if q.val < 289 then
        if a == 0 then some (0, .right, 213) else some (1, .right, 287)
      else
        if q.val < 290 then
          if a == 0 then some (0, .right, 182) else some (1, .right, 91)
        else
          if a == 0 then some (0, .right, 172) else some (1, .right, 289)
    else
      if q.val < 292 then
        if a == 0 then some (0, .right, 243) else some (1, .right, 268)
      else
        if q.val < 293 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 139)
        else
          if a == 0 then some (0, .right, 265) else some (1, .right, 139)
  else
    if q.val < 297 then
      if q.val < 295 then
        if a == 0 then some (0, .right, 114) else some (1, .right, 293)
      else
        if q.val < 296 then
          if a == 0 then some (0, .right, 294) else some (1, .right, 277)
        else
          if a == 0 then some (0, .right, 243) else some (1, .right, 263)
    else
      if q.val < 298 then
        if a == 0 then some (0, .right, 295) else some (1, .right, 296)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 292) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 291) else some (1, .right, 298)

def zf391Trans_25 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 306 then
    if q.val < 303 then
      if q.val < 301 then
        if a == 0 then some (0, .right, 145) else some (1, .right, 291)
      else
        if q.val < 302 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 300)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 263)
    else
      if q.val < 304 then
        if a == 0 then some (0, .right, 301) else some (1, .right, 302)
      else
        if q.val < 305 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 293)
        else
          if a == 0 then some (0, .right, 267) else some (1, .right, 143)
  else
    if q.val < 309 then
      if q.val < 307 then
        if a == 0 then some (0, .right, 304) else some (1, .right, 305)
      else
        if q.val < 308 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 275)
        else
          if a == 0 then some (0, .right, 269) else some (1, .right, 204)
    else
      if q.val < 310 then
        if a == 0 then some (0, .right, 308) else some (1, .right, 268)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 114) else some (1, .right, 309)
        else
          if a == 0 then some (0, .right, 282) else some (1, .right, 310)

def zf391Trans_26 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 318 then
    if q.val < 315 then
      if q.val < 313 then
        if a == 0 then some (0, .right, 311) else some (1, .right, 249)
      else
        if q.val < 314 then
          if a == 0 then some (0, .right, 307) else some (1, .right, 312)
        else
          if a == 0 then some (0, .right, 268) else some (1, .right, 313)
    else
      if q.val < 316 then
        if a == 0 then some (0, .right, 116) else some (1, .right, 204)
      else
        if q.val < 317 then
          if a == 0 then some (0, .right, 314) else some (1, .right, 315)
        else
          if a == 0 then some (0, .right, 306) else some (1, .right, 316)
  else
    if q.val < 321 then
      if q.val < 319 then
        if a == 0 then some (0, .right, 303) else some (1, .right, 317)
      else
        if q.val < 320 then
          if a == 0 then some (0, .right, 299) else some (1, .right, 318)
        else
          if a == 0 then some (0, .right, 134) else some (1, .right, 223)
    else
      if q.val < 322 then
        if a == 0 then some (0, .right, 134) else some (1, .right, 320)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 321) else some (1, .right, 242)
        else
          if a == 0 then some (0, .right, 262) else some (1, .right, 322)

def zf391Trans_27 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 330 then
    if q.val < 327 then
      if q.val < 325 then
        if a == 0 then some (0, .right, 231) else some (1, .right, 139)
      else
        if q.val < 326 then
          if a == 0 then some (0, .right, 320) else some (1, .right, 324)
        else
          if a == 0 then some (0, .right, 222) else some (1, .right, 325)
    else
      if q.val < 328 then
        if a == 0 then some (0, .right, 323) else some (1, .right, 326)
      else
        if q.val < 329 then
          if a == 0 then some (0, .right, 119) else some (1, .right, 80)
        else
          if a == 0 then some (0, .right, 78) else some (1, .right, 362)
  else
    if q.val < 333 then
      if q.val < 331 then
        if a == 0 then some (0, .right, 92) else some (1, .right, 328)
      else
        if q.val < 332 then
          if a == 0 then some (0, .right, 220) else some (1, .right, 334)
        else
          if a == 0 then some (0, .right, 299) else some (1, .right, 331)
    else
      if q.val < 334 then
        if a == 0 then some (0, .right, 293) else some (1, .right, 332)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 114) else some (1, .right, 233)
        else
          if a == 0 then some (0, .right, 330) else some (1, .right, 333)

def zf391Trans_28 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 342 then
    if q.val < 339 then
      if q.val < 337 then
        if a == 0 then some (0, .right, 118) else some (1, .right, 221)
      else
        if q.val < 338 then
          if a == 0 then some (0, .right, 336) else some (1, .right, 118)
        else
          if a == 0 then some (0, .right, 335) else some (1, .right, 337)
    else
      if q.val < 340 then
        if a == 0 then some (0, .right, 134) else some (1, .right, 222)
      else
        if q.val < 341 then
          if a == 0 then some (0, .right, 133) else some (1, .right, 118)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 340)
  else
    if q.val < 345 then
      if q.val < 343 then
        if a == 0 then some (0, .right, 218) else some (1, .right, 340)
      else
        if q.val < 344 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 213)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 324)
    else
      if q.val < 346 then
        if a == 0 then some (0, .right, 343) else some (1, .right, 344)
      else
        if q.val < 347 then
          if a == 0 then some (0, .right, 345) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 225)

def zf391Trans_29 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 354 then
    if q.val < 351 then
      if q.val < 349 then
        if a == 0 then some (0, .right, 119) else some (1, .right, 98)
      else
        if q.val < 350 then
          if a == 0 then some (0, .right, 342) else some (1, .right, 346)
        else
          if a == 0 then some (0, .right, 341) else some (1, .right, 349)
    else
      if q.val < 352 then
        if a == 0 then some (0, .right, 350) else some (1, .right, 347)
      else
        if q.val < 353 then
          if a == 0 then some (0, .right, 351) else some (1, .right, 348)
        else
          if a == 0 then some (0, .right, 213) else some (1, .right, 352)
  else
    if q.val < 357 then
      if q.val < 355 then
        if a == 0 then some (0, .right, 133) else some (1, .right, 353)
      else
        if q.val < 356 then
          if a == 0 then some (0, .right, 339) else some (1, .right, 354)
        else
          if a == 0 then some (0, .right, 336) else some (1, .right, 355)
    else
      if q.val < 358 then
        if a == 0 then some (0, .right, 338) else some (1, .right, 356)
      else
        if q.val < 359 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 357)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 358)

def zf391Trans_30 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 366 then
    if q.val < 363 then
      if q.val < 361 then
        if a == 0 then some (0, .right, 202) else some (1, .right, 359)
      else
        if q.val < 362 then
          if a == 0 then some (0, .right, 204) else some (1, .right, 360)
        else
          if a == 0 then some (0, .right, 273) else some (1, .right, 361)
    else
      if q.val < 364 then
        if a == 0 then some (0, .right, 328) else some (1, .right, 329)
      else
        if q.val < 365 then
          if a == 0 then some (0, .right, 219) else some (1, .right, 363)
        else
          if a == 0 then some (0, .right, 118) else some (1, .right, 364)
  else
    if q.val < 369 then
      if q.val < 367 then
        if a == 0 then some (0, .right, 327) else some (1, .right, 365)
      else
        if q.val < 368 then
          if a == 0 then some (0, .right, 319) else some (1, .right, 366)
        else
          if a == 0 then some (0, .right, 290) else some (1, .right, 367)
    else
      if q.val < 370 then
        if a == 0 then some (0, .right, 180) else some (1, .right, 368)
      else
        if q.val < 371 then
          if a == 0 then some (0, .right, 169) else some (1, .right, 369)
        else
          if a == 0 then some (0, .right, 290) else some (1, .right, 370)

def zf391Trans_31 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 378 then
    if q.val < 375 then
      if q.val < 373 then
        if a == 0 then some (0, .right, 178) else some (1, .right, 371)
      else
        if q.val < 374 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 372)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 373)
    else
      if q.val < 376 then
        if a == 0 then some (0, .right, 277) else some (1, .right, 374)
      else
        if q.val < 377 then
          if a == 0 then some (0, .right, 288) else some (1, .right, 375)
        else
          if a == 0 then some (0, .right, 139) else some (1, .right, 376)
  else
    if q.val < 381 then
      if q.val < 379 then
        if a == 0 then some (0, .right, 220) else some (1, .right, 377)
      else
        if q.val < 380 then
          if a == 0 then some (0, .right, 219) else some (1, .right, 378)
        else
          if a == 0 then some (0, .right, 217) else some (1, .right, 379)
    else
      if q.val < 382 then
        if a == 0 then some (0, .right, 214) else some (1, .right, 380)
      else
        if q.val < 383 then
          if a == 0 then some (0, .right, 178) else some (1, .right, 381)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 382)

def zf391Trans_32 (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 387 then
    if q.val < 385 then
      if a == 0 then some (0, .right, 174) else some (1, .right, 383)
    else
      if q.val < 386 then
        if a == 0 then some (0, .right, 207) else some (1, .right, 384)
      else
        if a == 0 then some (0, .right, 170) else some (1, .right, 385)
  else
    if q.val < 389 then
      if q.val < 388 then
        if a == 0 then some (0, .right, 166) else some (1, .right, 386)
      else
        if a == 0 then some (0, .right, 160) else some (1, .right, 387)
    else
      if q.val < 390 then
        if a == 0 then some (0, .right, 156) else some (1, .right, 388)
      else
        if a == 0 then some (0, .right, 94) else some (1, .right, 389)

def zf391Trans (q : Fin 391) (a : Fin 2) : Option (Fin 2 × Dir × Fin 391) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 24 then
          if q.val < 12 then
            zf391Trans_0 q a
          else
            zf391Trans_1 q a
        else
          if q.val < 36 then
            zf391Trans_2 q a
          else
            zf391Trans_3 q a
      else
        if q.val < 72 then
          if q.val < 60 then
            zf391Trans_4 q a
          else
            zf391Trans_5 q a
        else
          if q.val < 84 then
            zf391Trans_6 q a
          else
            zf391Trans_7 q a
    else
      if q.val < 144 then
        if q.val < 120 then
          if q.val < 108 then
            zf391Trans_8 q a
          else
            zf391Trans_9 q a
        else
          if q.val < 132 then
            zf391Trans_10 q a
          else
            zf391Trans_11 q a
      else
        if q.val < 168 then
          if q.val < 156 then
            zf391Trans_12 q a
          else
            zf391Trans_13 q a
        else
          if q.val < 180 then
            zf391Trans_14 q a
          else
            zf391Trans_15 q a
  else
    if q.val < 288 then
      if q.val < 240 then
        if q.val < 216 then
          if q.val < 204 then
            zf391Trans_16 q a
          else
            zf391Trans_17 q a
        else
          if q.val < 228 then
            zf391Trans_18 q a
          else
            zf391Trans_19 q a
      else
        if q.val < 264 then
          if q.val < 252 then
            zf391Trans_20 q a
          else
            zf391Trans_21 q a
        else
          if q.val < 276 then
            zf391Trans_22 q a
          else
            zf391Trans_23 q a
    else
      if q.val < 336 then
        if q.val < 312 then
          if q.val < 300 then
            zf391Trans_24 q a
          else
            zf391Trans_25 q a
        else
          if q.val < 324 then
            zf391Trans_26 q a
          else
            zf391Trans_27 q a
      else
        if q.val < 360 then
          if q.val < 348 then
            zf391Trans_28 q a
          else
            zf391Trans_29 q a
        else
          if q.val < 372 then
            zf391Trans_30 q a
          else
            if q.val < 384 then
              zf391Trans_31 q a
            else
              zf391Trans_32 q a


/-- Intermediate 391-state ZF machine (`184`-node `main()` DAG + 8-state `4.dispatch`). -/
def zf391 : Machine 391 2 := ⟨zf391Trans⟩

theorem step_mkL_left391 {q q' : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf391 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf391, h, Tape.mkL, Tape.write, Tape.move]

theorem step_mkL_right391 {q q' : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf391 ⟨q, Tape.mkL (L.cons a) R⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf391, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_right391 {q q' : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step zf391 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp [step, zf391, h, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_left391 {q q' : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step zf391 ⟨q, Tape.mk' L (R.cons a)⟩ = some ⟨q', Tape.mkL L (R.cons b)⟩ := by
  simp [step, zf391, h, Tape.mkL, Tape.mk', Tape.write, Tape.move]

theorem step_mk'_none391 {q : Fin 391} {a : Fin 2}
    (h : zf391Trans q a = none) (L R : ListBlank (Fin 2)) :
    step zf391 ⟨q, Tape.mk' L (R.cons a)⟩ = none := by
  simp [step, zf391, h, Tape.mk']

theorem nSteps_mkL_left_scan391 {q : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .left, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 n ⟨q, Tape.mkL (ListBlank.append (List.replicate n a) L) R⟩ =
      some ⟨q, Tape.mkL L (ListBlank.append (List.replicate n b) R)⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mkL_left391 h, Option.bind_some,
      ih (R.cons b), append_replicate_cons]

theorem nSteps_mk'_right_scan391 {q : Fin 391} {a b : Fin 2}
    (h : zf391Trans q a = some (b, .right, q)) (n : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 n ⟨q, Tape.mk' L (ListBlank.append (List.replicate n a) R)⟩ =
      some ⟨q, Tape.mk' (ListBlank.append (List.replicate n b) L) R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ListBlank.append, nSteps_succ, step_mk'_right391 h, Option.bind_some,
      ih (L.cons b), append_replicate_cons]

/-! ## 2. Canonical Root Configuration & 8-Zero Return Scanner (`4.dispatch.1..8`) -/

def rootCfg391 (pre : List ℕ) (slot : ℕ) (ip : List (Fin 2)) (regs : List ℕ) : Cfg 391 2 :=
  ⟨390, Tape.mk' LB01
    (ListBlank.append (ip ++ List.replicate (slot - ip.length) 0 ++ encodeRegs pre)
      (regsTape regs))⟩

def zf391ScanState : ℕ → Fin 391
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

/-- Boolean check that scanning `rev` from `zf391ScanState z` (`z ∈ 0..8`) never sees 9 zeros. -/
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

theorem zf391Scan_rev (rev : List (Fin 2)) (z : ℕ) (hz : z ≤ 8)
    (hok : scanZerosOk8 z rev = true) (R : ListBlank (Fin 2)) :
    ∃ z', z' ≤ 8 ∧
      nSteps zf391 rev.length ⟨zf391ScanState z, Tape.mkL (ListBlank.append rev default) R⟩ =
        some ⟨zf391ScanState z', Tape.mkL default (ListBlank.append rev.reverse R)⟩ := by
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
        have htr0 : zf391Trans (zf391ScanState z) 0 = some (0, .left, zf391ScanState (z + 1)) := by
          match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
        have hstep : step zf391 ⟨zf391ScanState z, Tape.mkL ((ListBlank.append xs default).cons 0) R⟩ =
            some ⟨zf391ScanState (z + 1), Tape.mkL (ListBlank.append xs default) (R.cons 0)⟩ :=
          step_mkL_left391 htr0 _ _
        obtain ⟨z', hz', hrest⟩ := ih (z + 1) (by omega) hok.2 (R.cons 0)
        rw [append_cons_snoc, ← List.reverse_cons] at hrest
        exact ⟨z', hz', step_nSteps hstep hrest⟩
    · have htr1 : zf391Trans (zf391ScanState z) 1 = some (1, .left, zf391ScanState 0) := by
        match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
      have hstep : step zf391 ⟨zf391ScanState z, Tape.mkL ((ListBlank.append xs default).cons 1) R⟩ =
          some ⟨zf391ScanState 0, Tape.mkL (ListBlank.append xs default) (R.cons 1)⟩ :=
        step_mkL_left391 htr1 _ _
      obtain ⟨z', hz', hrest⟩ := ih 0 (by decide) hok (R.cons 1)
      rw [append_cons_snoc, ← List.reverse_cons] at hrest
      exact ⟨z', hz', step_nSteps hstep hrest⟩

theorem zf391Scan_bounce_default (z : ℕ) (hz : z ≤ 8) (R : ListBlank (Fin 2)) :
    nSteps zf391 (2 * (8 - z) + 1) ⟨zf391ScanState z, Tape.mkL default R⟩ =
      some ⟨59, Tape.mk' default R⟩ := by
  have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default := default_cons_zero.symm
  generalize hd : 8 - z = d
  induction d generalizing z R with
  | zero =>
    have hz8 : z = 8 := by omega
    subst hz8
    apply step_one
    conv_lhs => rw [hdef]
    rw [step_mkL_right391 (by rfl), default_cons_zero]
  | succ d ih =>
    have hz7 : z ≤ 7 := by omega
    have htr0 : zf391Trans (zf391ScanState z) 0 = some (0, .left, zf391ScanState (z + 1)) := by
      match z with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    have h1 : step zf391 ⟨zf391ScanState z, Tape.mkL default R⟩ =
        some ⟨zf391ScanState (z + 1), Tape.mkL default (R.cons 0)⟩ := by
      conv_lhs => rw [hdef]
      exact step_mkL_left391 htr0 default R
    have h2 := ih (z + 1) (by omega) (R.cons 0) (by omega)
    have h3 : step zf391 ⟨59, Tape.mk' default (R.cons 0)⟩ =
        some ⟨59, Tape.mk' default R⟩ := by
      rw [step_mk'_right391 (by rfl), default_cons_zero]
    have hcomb := step_nSteps h1 (nSteps_bind_eq h2 (step_one h3))
    have hlen : 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 := by omega
    rwa [hlen] at hcomb

theorem root_scan_to_main0_391 (R : ListBlank (Fin 2)) :
    step zf391 ⟨59, Tape.mk' default (R.cons 1)⟩ =
      some ⟨390, Tape.mk' LB01 R⟩ :=
  step_mk'_right391 (by rfl) default R

theorem scan_reaches_main0_391 (z : ℕ) (hz : z ≤ 8) (ip : List (Fin 2))
    (hok : scanZerosOk8 z (ip.reverse ++ [1]) = true) (R : ListBlank (Fin 2)) :
    ∃ s, 1 ≤ s ∧
      nSteps zf391 s ⟨zf391ScanState z, Tape.mkL (ListBlank.append ip.reverse LB01) R⟩ =
        some ⟨390, Tape.mk' LB01 (ListBlank.append ip R)⟩ := by
  have hL : ListBlank.append ip.reverse LB01 =
      ListBlank.append (ip.reverse ++ [1]) default := by
    rw [ListBlank.append_assoc]; rfl
  rw [hL]
  obtain ⟨z', hz', hscan⟩ := zf391Scan_rev (ip.reverse ++ [1]) z hz hok R
  have hrev : (ip.reverse ++ [1]).reverse = 1 :: ip := by
    simp [List.reverse_append]
  rw [hrev, ListBlank.append] at hscan
  have hbounce := zf391Scan_bounce_default z' hz' ((ListBlank.append ip R).cons 1)
  have hroot := step_one (root_scan_to_main0_391 (ListBlank.append ip R))
  exact ⟨_, by omega, nSteps_bind_eq hscan (nSteps_bind_eq hbounce hroot)⟩

def breakState391 : ℕ → Fin 391
  | 0 => 60
  | 1 => 61
  | _ => 62

def continueState391 : ℕ → Fin 391
  | 0 => 63
  | 1 => 64
  | 2 => 65
  | 3 => 66
  | _ => 67

def isLeafState391 (q : Fin 391) : Bool :=
  29 ≤ q.val && q.val ≤ 50

def isLeafInc391 (q : Fin 391) : Bool :=
  q.val % 2 == 0

def leafReg391 (q : Fin 391) : Fin 11 :=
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

inductive WalkRes391 where
  | halt (q : Fin 391) (walked rem : List (Fin 2))
  | jumpLeft (q : Fin 391) (walked rem : List (Fin 2))
  | regLeaf (q : Fin 391) (walked rem : List (Fin 2))
  | outOfFuel
  deriving DecidableEq, Repr

def walkTape391 (q : Fin 391) (walked : List (Fin 2)) : List (Fin 2) → WalkRes391
  | [] => .outOfFuel
  | b :: rest =>
    match zf391Trans q b with
    | none => .halt q walked (b :: rest)
    | some (w, .left, q') =>
      if w == 0 then .jumpLeft q' walked rest else .outOfFuel
    | some (w, .right, q') =>
      if w == b then
        if isLeafState391 q' then .regLeaf q' (walked ++ [w]) rest
        else walkTape391 q' (walked ++ [w]) rest
      else .outOfFuel

/-! ## 3. Ported Call-Stack & Register Gadgets on `zf391` -/

section GenericPrefix391

variable {pre : List ℕ} [hpre : Fact (pre ≠ [])]

theorem continueState_step0 (k : Fin 4) :
    zf391Trans (continueState391 (k.val + 1)) 0 = some (0, .left, continueState391 (k.val + 1)) := by
  revert k; decide

theorem continueState_step1 (k : Fin 4) :
    zf391Trans (continueState391 (k.val + 1)) 1 = some (0, .left, continueState391 k.val) := by
  revert k; decide

theorem continue_scan_to_64 (k : ℕ) (hk4 : k ≤ 4) (rev : List (Fin 2))
    (h1 : k ≤ rev.count 1) (L R : ListBlank (Fin 2)) :
    let w' := (rawContinueRev k rev).reverse
    ∃ s, nSteps zf391 s ⟨continueState391 k, Tape.mkL (ListBlank.append rev L) R⟩ =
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
        have hstep : step zf391
            ⟨continueState391 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨continueState391 (k' + 1), Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left391 htr0 _ _
        obtain ⟨s, hs⟩ := ih (k' + 1) hk4 (by simpa using h1) (R.cons 0)
        have hw'_eq : (rawContinueRev (k' + 1) xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le (k' + 1) xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩
      · have htr1 := continueState_step1 ⟨k', hk'3⟩
        have hstep : step zf391
            ⟨continueState391 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
            some ⟨continueState391 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left391 htr1 _ _
        obtain ⟨s, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h1; omega) (R.cons 0)
        have hw'_eq : (rawContinueRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact rawContinueRev_length_le k' xs
        have hsub : (1 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, step_nSteps hstep hs⟩


theorem continue_k_reaches_main0 (k : ℕ) (hk4 : k ≤ 4) (slot : ℕ) (P : List (Fin 2))
    (h1 : k ≤ P.count 1) (hsl : P.length ≤ slot)
    (hok : scanZerosOk8 0 (P.reverse ++ [1]) = true) (regs : List ℕ) :
    let ip' := (popContinueRev k P.reverse).reverse
    ∃ s, 1 ≤ s ∧
      nSteps zf391 s ⟨continueState391 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg391 pre slot ip' regs) := by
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
  obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_391 0 (by decide) raw.reverse hok_raw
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s ⟨breakState391 k, Tape.mkL (ListBlank.append rev L) R⟩ =
      some ⟨63, Tape.mkL (ListBlank.append (w'.reverse.tail) L)
        ((ListBlank.append (List.replicate (rev.length - w'.length) 0) R).cons 1)⟩ := by
  induction rev generalizing k R with
  | nil => simp at h0
  | cons b xs ih =>
    intro w'
    rcases fin2_cases b with rfl | rfl
    · cases k with
      | zero =>
        have hstep : step zf391 ⟨60, Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨63, Tape.mkL (ListBlank.append xs L) (R.cons 1)⟩ :=
          step_mkL_left391 (by rfl) _ _
        have hw'_rev : w'.reverse = 1 :: xs := by simp [w', popBreakRev]
        have hsub : (0 :: xs).length - w'.length = 0 := by
          have : w'.length = (0 :: xs).length := by rw [← List.length_reverse, hw'_rev]; rfl
          omega
        refine ⟨1, le_refl 1, ?_⟩
        rw [hw'_rev, List.tail_cons, hsub, List.replicate_zero, ListBlank.append]
        exact step_one hstep
      | succ k' =>
        have hk'1 : k' ≤ 1 := by omega
        have htr0 : zf391Trans (breakState391 (k' + 1)) 0 = some (0, .left, breakState391 k') := by
          match k' with | 0 | 1 => rfl | _ + 2 => omega
        have hstep : step zf391
            ⟨breakState391 (k' + 1), Tape.mkL ((ListBlank.append xs L).cons 0) R⟩ =
            some ⟨breakState391 k', Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
          step_mkL_left391 htr0 _ _
        obtain ⟨s, hs1, hs⟩ := ih k' (by omega) (by rw [List.count_cons_self] at h0; omega)
          (R.cons 0)
        have hw'_eq : (popBreakRev k' xs).reverse = w' := rfl
        have hlen_le : w'.length ≤ xs.length := by
          rw [← hw'_eq, List.length_reverse]; exact popBreakRev_length_le k' xs
        have hsub : (0 :: xs).length - w'.length = (xs.length - w'.length) + 1 := by simp; omega
        rw [hw'_eq, append_replicate_cons, ← hsub] at hs
        exact ⟨s + 1, by omega, step_nSteps hstep hs⟩
    · have htr1 : zf391Trans (breakState391 k) 1 = some (0, .left, breakState391 k) := by
        match k with | 0 | 1 | 2 => rfl | _ + 3 => omega
      have hstep : step zf391 ⟨breakState391 k, Tape.mkL ((ListBlank.append xs L).cons 1) R⟩ =
          some ⟨breakState391 k, Tape.mkL (ListBlank.append xs L) (R.cons 0)⟩ :=
        step_mkL_left391 htr1 _ _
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
      nSteps zf391 s ⟨breakState391 k, Tape.mkL (ListBlank.append P.reverse LB01)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
          (regsTape regs))⟩ =
      some (@rootCfg391 pre (breakSlot k slot P) ip' regs) := by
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
    obtain ⟨s₂, hs₂_pos, hs₂⟩ := scan_reaches_main0_391 0 (by decide) ip'.reverse.tail.reverse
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
    have hbounce := zf391Scan_bounce_default 0 (by decide)
      ((ListBlank.append (List.replicate (P.length + (k - P.count 0) + 1) 0)
        (ListBlank.append (List.replicate (slot - P.length) 0 ++ encodeRegs pre)
           (regsTape regs))).cons 1)
    have hroot := step_one (root_scan_to_main0_391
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
    nSteps zf391 (u + 2) ⟨23, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨23, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf391
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have h2 : step zf391
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan391 (q := 23) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb


theorem ret1_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨60, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret1_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf391
      ⟨23, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hz2 : step zf391
      ⟨24, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨25, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan391 (q := 25) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf391
      ⟨25, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨60, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem ret2_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (u + 2) ⟨26, Tape.mkL (ListBlank.append (encodeReg u).reverse L) R⟩ =
      some ⟨26, Tape.mkL L (ListBlank.append (encodeReg u) R)⟩ := by
  rw [append_encodeReg_reverse, List.replicate_succ, ListBlank.append]
  have h1 : step zf391
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have h2 : step zf391
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R.cons 0)⟩ =
      some ⟨26, Tape.mkL (ListBlank.append (List.replicate u 1) L) ((R.cons 0).cons 1)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan391 (q := 26) (a := 1) (b := 1) (by rfl) u L
    ((R.cons 0).cons 1)
  have hcomb := step_nSteps h1 (step_nSteps h2 hscan)
  have hlen : u + 1 + 1 = u + 2 := rfl
  rw [hlen, append_replicate_cons, append_cons_snoc] at hcomb
  exact hcomb

theorem ret2_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (encodeRegs rs).length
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨26, Tape.mkL (ListBlank.append (encodeRegs rs).reverse
        (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1))) R⟩ =
      some ⟨61, Tape.mkL L
        (ListBlank.append (List.replicate (z + 3) 0) (ListBlank.append (encodeRegs rs) R))⟩ := by
  have h1 := ret2_scan_regs rs (ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)) R
  set R₁ := ListBlank.append (encodeRegs rs) R
  have hz1 : step zf391
      ⟨26, Tape.mkL (((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0).cons 0) R₁⟩ =
      some ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0)
        (R₁.cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hz2 : step zf391
      ⟨27, Tape.mkL ((ListBlank.append (List.replicate z 0) (L.cons 1)).cons 0) (R₁.cons 0)⟩ =
      some ⟨28, Tape.mkL (ListBlank.append (List.replicate z 0) (L.cons 1))
        ((R₁.cons 0).cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hscan := nSteps_mkL_left_scan391 (q := 28) (a := 0) (b := 0) (by rfl) z (L.cons 1)
    ((R₁.cons 0).cons 0)
  have hm1 : step zf391
      ⟨28, Tape.mkL (L.cons 1) (ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0))⟩ =
      some ⟨61, Tape.mkL L
        ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hcomb := nSteps_bind_eq h1 (step_nSteps hz1 (step_nSteps hz2
    (nSteps_bind_eq hscan (step_one hm1))))
  have hrep : ((ListBlank.append (List.replicate z 0) ((R₁.cons 0).cons 0)).cons 0) =
      ListBlank.append (List.replicate (z + 3) 0) R₁ := by
    rw [append_replicate_cons, append_replicate_cons]; rfl
  rw [hrep] at hcomb
  exact ⟨_, by omega, hcomb⟩

theorem sel_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (u + 2) ⟨20, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf391
      ⟨20, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨19, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan391 (q := 19) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf391
      ⟨19, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨20, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem sel_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (encodeRegs rs).length ⟨20, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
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
  have hs1 : step zf391
      ⟨17, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))).cons 0)⟩ =
      some ⟨18, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre)
            (ListBlank.append (encodeReg v) (R_tail.cons 0))))⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan391 (q := 18) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (ListBlank.append (encodeReg v) (R_tail.cons 0)))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h18_to_20 : nSteps zf391 (encodeRegs rs_pre).length
      ⟨18, Tape.mk' L_z
        (ListBlank.append (encodeRegs rs_pre)
          (ListBlank.append (encodeReg v) (R_tail.cons 0)))⟩ =
      some ⟨20, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z)
        (ListBlank.append (encodeReg v) (R_tail.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf391 (u₀ + 2)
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
      have ha1 := step_mk'_right391 (q := 18) (q' := 19) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan391 (q := 19) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right391 (q := 19) (q' := 20) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf391 ⟨20, Tape.mk' (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ :=
    step_mk'_left391 (by rfl) _ _
  have he0 : step zf391 ⟨21, Tape.mkL (L_ones.cons 0) (R_tail.cons 0)⟩ =
      some ⟨22, Tape.mkL L_ones ((R_tail.cons 0).cons 1)⟩ :=
    step_mkL_left391 (by rfl) _ _
  have hf_ones := nSteps_mkL_left_scan391 (q := 22) (a := 1) (b := 1) (by rfl) (v + 1) L_pre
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
  have hf0 : step zf391 ⟨22, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ := by
    rw [hL_pre_0]
    exact step_mkL_right391 (by rfl) _ _
  have he1 : step zf391 ⟨21, Tape.mk' L_pre ((ListBlank.append (encodeReg v) R_tail).cons 1)⟩ =
      some ⟨23, Tape.mkL L_pre ((ListBlank.append (encodeReg v) R_tail).cons 0)⟩ :=
    step_mk'_left391 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨17, Tape.mk' (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
          (zf393SelRight pre m regs))⟩ =
      some ⟨390, Tape.mk' LB01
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
  have hb0 : step zf391 ⟨60, Tape.mkL (ListBlank.append P.reverse LB01) R_sel⟩ =
      some ⟨63, Tape.mkL (ListBlank.append (walked ++ List.replicate m 1).reverse
        LB01) (R_sel.cons 1)⟩ := by
    rw [hP_rev]
    exact step_mkL_left391 (by rfl) _ _
  have hscan_ones : ∀ n xs, scanZerosOk8 0 (List.replicate n (1 : Fin 2) ++ xs) =
      scanZerosOk8 0 xs := by
    intro n xs; induction n with
    | zero => rfl
    | succ n ih => exact ih
  have hok_ones : scanZerosOk8 0 ((walked ++ List.replicate m 1).reverse ++ [1]) = true := by
    rw [List.reverse_append, List.reverse_replicate, List.append_assoc, hscan_ones m]
    exact hok
  obtain ⟨s₂, _, hs₂⟩ := scan_reaches_main0_391 0 (by decide) (walked ++ List.replicate m 1) hok_ones
    (R_sel.cons 1)
  have hR : ListBlank.append (walked ++ List.replicate m 1) (R_sel.cons 1) =
      ListBlank.append ((walked ++ List.replicate (m + 1) 1) ++ List.replicate (z + 3) 0)
        (zf393SelRight pre (m + 1) regs) := by
    rw [append_cons_snoc, List.append_assoc walked, ← List.replicate_succ']
    simp only [R_sel, ← ListBlank.append_assoc]
  rw [hR] at hs₂
  exact ⟨_, by omega, nSteps_bind_eq hs₁ (step_nSteps hb0 hs₂)⟩

theorem inc_scan_reg (u : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (u + 2) ⟨16, Tape.mk' L (ListBlank.append (encodeReg u) R)⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeReg u).reverse L) R⟩ := by
  rw [append_encodeReg, List.replicate_succ, ListBlank.append]
  have h1 : step zf391
      ⟨16, Tape.mk' L ((ListBlank.append (List.replicate u 1) (R.cons 0)).cons 1)⟩ =
      some ⟨15, Tape.mk' (L.cons 1) (ListBlank.append (List.replicate u 1) (R.cons 0))⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hscan := nSteps_mk'_right_scan391 (q := 15) (a := 1) (b := 1) (by rfl) u (L.cons 1)
    (R.cons 0)
  have h2 : step zf391
      ⟨15, Tape.mk' (ListBlank.append (List.replicate u 1) (L.cons 1)) (R.cons 0)⟩ =
      some ⟨16, Tape.mk' ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) R⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hcomb := step_nSteps h1 (nSteps_bind_eq hscan (step_one h2))
  have henc : ((ListBlank.append (List.replicate u 1) (L.cons 1)).cons 0) =
      ListBlank.append (encodeReg u).reverse L := by
    rw [append_replicate_cons, append_encodeReg_reverse]
  have hlen : u + 1 + 1 = u + 2 := rfl
  rwa [hlen, henc] at hcomb

theorem inc_scan_regs (rs : List ℕ) (L R : ListBlank (Fin 2)) :
    nSteps zf391 (encodeRegs rs).length ⟨16, Tape.mk' L (ListBlank.append (encodeRegs rs) R)⟩ =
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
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
  have hs1 : step zf391
      ⟨13, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨14, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan391 (q := 14) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hpre_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hpre_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h14_to_16 : nSteps zf391 (encodeRegs rs_pre).length
      ⟨14, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      some ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc]
    have hfirst : nSteps zf391 (u₀ + 2)
        ⟨14, Tape.mk' L_z
          (ListBlank.append (encodeReg u₀) (ListBlank.append (encodeRegs rs_rest)
            (R_after.cons 0)))⟩ =
        some ⟨16, Tape.mk' (ListBlank.append (encodeReg u₀).reverse L_z)
          (ListBlank.append (encodeRegs rs_rest) (R_after.cons 0))⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      set R_u0 := ListBlank.append (encodeRegs rs_rest) (R_after.cons 0)
      have ha1 := step_mk'_right391 (q := 14) (q' := 15) (a := 1) (b := 1) (by rfl) L_z
        (ListBlank.append (List.replicate u₀ 1) (R_u0.cons 0))
      have hasc := nSteps_mk'_right_scan391 (q := 15) (a := 1) (b := 1) (by rfl) u₀ (L_z.cons 1)
        (R_u0.cons 0)
      have ha2 := step_mk'_right391 (q := 15) (q' := 16) (a := 0) (b := 0) (by rfl)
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
  have hd0 : step zf391
      ⟨16, Tape.mk' (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs_pre).reverse L_z) (R_after.cons 1)⟩ :=
    step_mk'_left391 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨13, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (@rootCfg391 pre (breakSlot 0 slot walked) (retStack walked)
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨8, Tape.mk' L (ListBlank.append (encodeRegs rs) (R.cons 0))⟩ =
      some ⟨9, Tape.mk' (ListBlank.append (encodeRegs rs).reverse (L.cons 0)) R⟩ := by
  induction rs generalizing L with
  | nil =>
    exact ⟨1, le_refl 1, step_one (step_mk'_right391 (by rfl) L R)⟩
  | cons u rs ih =>
    rw [encodeRegs_cons, ListBlank.append_assoc]
    set R_rs := ListBlank.append (encodeRegs rs) (R.cons 0)
    have h1 : nSteps zf391 (u + 2)
        ⟨8, Tape.mk' L (ListBlank.append (encodeReg u) R_rs)⟩ =
        some ⟨8, Tape.mk' (ListBlank.append (List.replicate (u + 1) 1) (L.cons 0)) R_rs⟩ := by
      rw [append_encodeReg, List.replicate_succ, ListBlank.append]
      have ha1 := step_mk'_right391 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl) L
        (ListBlank.append (List.replicate u 1) (R_rs.cons 0))
      have hasc := nSteps_mk'_right_scan391 (q := 7) (a := 1) (b := 1) (by rfl) u (L.cons 0)
        (R_rs.cons 0)
      have ha2 := step_mk'_right391 (q := 7) (q' := 8) (a := 0) (b := 1) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s ⟨11, Tape.mk' L ((regsTape rs).cons 0)⟩ =
      some ⟨23, Tape.mkL (ListBlank.append (encodeRegs rs).reverse L) default⟩ := by
  induction rs generalizing L with
  | nil =>
    have hdef : (default : ListBlank (Fin 2)) = ListBlank.cons 0 default :=
      default_cons_zero.symm
    have h1 : step zf391 ⟨11, Tape.mk' L ((regsTape []).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) default⟩ :=
      step_mk'_right391 (by rfl) L default
    have h2 : step zf391 ⟨12, Tape.mk' (L.cons 1) default⟩ =
        some ⟨17, Tape.mkL (L.cons 1) default⟩ := by
      conv_lhs => rw [hdef]
      rw [step_mk'_left391 (by rfl), default_cons_zero]
    have h3 : step zf391 ⟨17, Tape.mkL (L.cons 1) default⟩ =
        some ⟨23, Tape.mkL L default⟩ := by
      rw [step_mkL_left391 (by rfl), default_cons_zero]
    exact ⟨3, by decide, step_nSteps h1 (step_nSteps h2 (step_one h3))⟩
  | cons u rs ih =>
    rw [regsTape_cons, append_encodeReg, List.replicate_succ, ListBlank.append]
    set R_u := (regsTape rs).cons 0
    have h1 : step zf391
        ⟨11, Tape.mk' L (((ListBlank.append (List.replicate u 1) R_u).cons 1).cons 0)⟩ =
        some ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ :=
      step_mk'_right391 (by rfl) _ _
    have h2 : step zf391
        ⟨12, Tape.mk' (L.cons 1) ((ListBlank.append (List.replicate u 1) R_u).cons 1)⟩ =
        some ⟨9, Tape.mk' ((L.cons 1).cons 1) (ListBlank.append (List.replicate u 1) R_u)⟩ :=
      step_mk'_right391 (by rfl) _ _
    have hscan := nSteps_mk'_right_scan391 (q := 9) (a := 1) (b := 1) (by rfl) u ((L.cons 1).cons 1)
      R_u
    set L_u := ListBlank.append (List.replicate u 1) ((L.cons 1).cons 1)
    have hL_u_eq : L_u = ((ListBlank.append (List.replicate u 1) L).cons 1).cons 1 := by
      dsimp only [L_u]
      rw [append_replicate_inner_cons, append_replicate_inner_cons]
    have h3 : step zf391 ⟨9, Tape.mk' L_u R_u⟩ =
        some ⟨5, Tape.mkL L_u R_u⟩ :=
      step_mk'_left391 (by rfl) _ _
    have h4 : step zf391 ⟨5, Tape.mkL (((ListBlank.append (List.replicate u 1) L).cons 1).cons 1)
        R_u⟩ =
        some ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_left391 (by rfl) _ _
    have h5 : step zf391
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ :=
      step_mkL_right391 (by rfl) _ _
    have h6 : step zf391
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate u 1) L).cons 1) (R_u.cons 1)⟩ =
        some ⟨11, Tape.mk' (((ListBlank.append (List.replicate u 1) L).cons 1).cons 0) R_u⟩ :=
      step_mk'_right391 (by rfl) _ _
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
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
  have hs1 : step zf391
      ⟨5, Tape.mk' L ((ListBlank.append (List.replicate (z + 2) 0)
        (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))).cons 0)⟩ =
      some ⟨6, Tape.mk' (L.cons 1)
        (ListBlank.append (List.replicate (z + 2) 0)
          (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0)))⟩ :=
    step_mk'_right391 (by rfl) _ _
  have hscan0 := nSteps_mk'_right_scan391 (q := 6) (a := 0) (b := 0) (by rfl) (z + 2) (L.cons 1)
    (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))
  set L_z := ListBlank.append (List.replicate (z + 2) 0) (L.cons 1)
  have hrs_ne : rs_pre ≠ [] := by simp [rs_pre, hpre.out]
  obtain ⟨u₀, rs_rest, hpre_cons⟩ : ∃ u₀ rs_rest, rs_pre = u₀ :: rs_rest := by
    rcases h : rs_pre with _ | ⟨u₀, rs_rest⟩
    · exact absurd h hrs_ne
    · exact ⟨u₀, rs_rest, rfl⟩
  have h6_eq_8 : step zf391
      ⟨6, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ =
      step zf391
      ⟨8, Tape.mk' L_z (ListBlank.append (encodeRegs rs_pre) (R_after.cons 0))⟩ := by
    rw [hpre_cons, encodeRegs_cons, ListBlank.append_assoc, append_encodeReg,
      List.replicate_succ, ListBlank.append]
    rw [step_mk'_right391 (q := 6) (q' := 7) (a := 1) (b := 0) (by rfl),
      step_mk'_right391 (q := 8) (q' := 7) (a := 1) (b := 0) (by rfl)]
  obtain ⟨s_sh, hs_sh_pos, hshift⟩ := decnz_shift_right rs_pre L_z R_after
  have h6_shift : nSteps zf391 s_sh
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
  have hscan_v := nSteps_mk'_right_scan391 (q := 9) (a := 1) (b := 1) (by rfl) (v + 1) L_pre R_t0
  rw [← hR_after] at hscan_v
  have he0 : step zf391
      ⟨9, Tape.mk' (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ =
      some ⟨5, Tape.mkL (ListBlank.append (List.replicate (v + 1) 1) L_pre) R_t0⟩ :=
    step_mk'_left391 (by rfl) _ _
  have hd1 : step zf391
      ⟨5, Tape.mkL ((ListBlank.append (List.replicate v 1) L_pre).cons 1) R_t0⟩ =
      some ⟨10, Tape.mkL (ListBlank.append (List.replicate v 1) L_pre)
        (R_t0.cons 1)⟩ :=
    step_mkL_left391 (by rfl) _ _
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
    have hg0 : step zf391 ⟨10, Tape.mkL L_pre (R_t0.cons 1)⟩ =
        some ⟨26, Tape.mkL (ListBlank.append (List.replicate (u_last + 1) 1)
          (ListBlank.append (encodeRegs rs_init).reverse (L_z.cons 0)))
          ((R_t0.cons 1).cons 0)⟩ := by
      rw [hL_pre_0]; exact step_mkL_left391 (by rfl) _ _
    have hscan_last := nSteps_mkL_left_scan391 (q := 26) (a := 1) (b := 1) (by rfl) (u_last + 1)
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
    have hg1 : step zf391
        ⟨10, Tape.mkL ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ :=
      step_mkL_right391 (by rfl) _ _
    have hh1 : step zf391
        ⟨11, Tape.mk' ((ListBlank.append (List.replicate v' 1) L_pre).cons 1)
          (R_t0.cons 1)⟩ =
        some ⟨11, Tape.mk' (ListBlank.append (encodeReg v').reverse L_pre)
          R_t0⟩ := by
      have h := step_mk'_right391 (q := 11) (q' := 11) (a := 1) (b := 0) (by rfl)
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
    ∃ s, 1 ≤ s ∧ nSteps zf391 s
      ⟨5, Tape.mk' (ListBlank.append (walked ++ List.replicate (11 - r.val) 1).reverse
        LB01)
        (ListBlank.append (List.replicate (slot - (walked.length + (11 - r.val))) 0)
          (zf393SelRight pre (11 - r.val) regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg391 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg391 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
def regIncStage3_391 : Fin 11 → Fin 391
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
def regDecnzStage3_391 : Fin 11 → Fin 391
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

theorem isLeafState_iff (q : Fin 391) :
    (29 ≤ q.val ∧ q.val ≤ 50) ↔
      (∃ r : Fin 11, q = regIncStage3_391 r) ∨ (∃ r : Fin 11, q = regDecnzStage3_391 r) := by
  revert q; decide

theorem regIncStage3_step1 (r : Fin 10) :
    zf391Trans (regIncStage3_391 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regIncStage3_391 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regDecnzStage3_step1 (r : Fin 10) :
    zf391Trans (regDecnzStage3_391 ⟨r.val, by omega⟩) 1 =
      some (1, .right, regDecnzStage3_391 ⟨r.val + 1, by omega⟩) := by
  revert r; decide

theorem regIncStage3_step0 (q : Fin 11) :
    zf391Trans (regIncStage3_391 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem regDecnzStage3_step0 (q : Fin 11) :
    zf391Trans (regDecnzStage3_391 q) 0 = some (0, .right, 17) := by
  revert q; decide

theorem stage3_walk_ones_inc (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf391 j ⟨regIncStage3_391 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regIncStage3_391 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf391Trans (regIncStage3_391 r) 1 =
        some (1, .right, regIncStage3_391 ⟨r.val + 1, by omega⟩) :=
      regIncStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right391 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

theorem stage3_walk_ones_decnz (r : Fin 11) (j : ℕ) (hj : r.val + j ≤ 10)
    (L R : ListBlank (Fin 2)) :
    nSteps zf391 j ⟨regDecnzStage3_391 r, Tape.mk' L (ListBlank.append (List.replicate j 1) R)⟩ =
      some ⟨regDecnzStage3_391 ⟨r.val + j, by omega⟩,
        Tape.mk' (ListBlank.append (List.replicate j 1) L) R⟩ := by
  induction j generalizing r L with
  | zero =>
    simp only [Nat.add_zero, Fin.eta, List.replicate_zero, ListBlank.append]
    rfl
  | succ j ih =>
    have htr1 : zf391Trans (regDecnzStage3_391 r) 1 =
        some (1, .right, regDecnzStage3_391 ⟨r.val + 1, by omega⟩) :=
      regDecnzStage3_step1 ⟨r.val, by omega⟩
    rw [List.replicate_succ, ListBlank.append]
    have hs1 := step_mk'_right391 htr1 L (ListBlank.append (List.replicate j 1) R)
    have hj' : (⟨r.val + 1, by omega⟩ : Fin 11).val + j ≤ 10 := by dsimp; omega
    have hrest := ih ⟨r.val + 1, by omega⟩ hj' (L.cons 1)
    have hcomb := step_nSteps hs1 hrest
    have hidx : (⟨(⟨r.val + 1, by omega⟩ : Fin 11).val + j, by omega⟩ : Fin 11) =
        ⟨r.val + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rwa [append_replicate_cons, hidx] at hcomb

/-!
## 5. Decision-Tree Dispatcher, Abstract Machine (`zf393RegStep`), & `Halts zf391 ↔ Zf393RegHalts`
-/

theorem leafReg391_inc_spec (q : Fin 391) (hl : isLeafState391 q = true) (hi : isLeafInc391 q = true) :
    q = regIncStage3_391 (leafReg391 q) := by
  revert q hl hi; decide

theorem leafReg391_decnz_spec (q : Fin 391) (hl : isLeafState391 q = true) (hi : isLeafInc391 q = false) :
    q = regDecnzStage3_391 (leafReg391 q) := by
  revert q hl hi; decide

def treeWalkCfg (q : Fin 391) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) : Cfg 391 2 :=
  ⟨q, Tape.mk' (ListBlank.append walked.reverse L₀) (ListBlank.append rem R_tail)⟩

theorem walkTape391_sound (q : Fin 391) (walked rem : List (Fin 2))
    (L₀ R_tail : ListBlank (Fin 2)) :
    match walkTape391 q walked rem with
    | .halt q_h walked_h rem_h =>
      ∃ s, walked_h.length = walked.length + s ∧
        nSteps zf391 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q_h walked_h rem_h L₀ R_tail) ∧
        step zf391 (treeWalkCfg q_h walked_h rem_h L₀ R_tail) = none
    | .jumpLeft q' walked_j rem' =>
      (∃ b, walked_j ++ (b :: rem') = walked ++ rem) ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf391 s (treeWalkCfg q walked rem L₀ R_tail) =
          some ⟨q', Tape.mkL (ListBlank.append walked_j.reverse L₀)
            (ListBlank.append (0 :: rem') R_tail)⟩
    | .regLeaf q' walked_l rem' =>
      walked_l ++ rem' = walked ++ rem ∧
      ∃ s, 1 ≤ s ∧
        nSteps zf391 s (treeWalkCfg q walked rem L₀ R_tail) =
          some (treeWalkCfg q' walked_l rem' L₀ R_tail)
    | .outOfFuel => True := by
  induction rem generalizing q walked with
  | nil => trivial
  | cons b rem' ih =>
    simp only [walkTape391]
    rcases htr : zf391Trans q b with _ | ⟨w, d, q'⟩
    · refine ⟨0, Nat.add_zero _, rfl, ?_⟩
      exact step_mk'_none391 htr (ListBlank.append walked.reverse L₀)
        (ListBlank.append rem' R_tail)
    · cases d with
      | left =>
        by_cases hw : (w == 0) = true
        · simp only [hw, ↓reduceIte]
          have hw0 : w = 0 := beq_iff_eq.mp hw
          subst hw0
          refine ⟨⟨b, rfl⟩, 1, le_refl 1, ?_⟩
          exact step_one (step_mk'_left391 htr (ListBlank.append walked.reverse L₀)
            (ListBlank.append rem' R_tail))
        · simp [hw]
      | right =>
        by_cases hw : (w == b) = true
        · simp only [hw, ↓reduceIte]
          have hwb : w = b := beq_iff_eq.mp hw
          subst hwb
          have hstep1 : step zf391 (treeWalkCfg q walked (w :: rem') L₀ R_tail) =
              some (treeWalkCfg q' (walked ++ [w]) rem' L₀ R_tail) := by
            simpa [treeWalkCfg, append_reverse_cons] using
              step_mk'_right391 htr (ListBlank.append walked.reverse L₀)
                (ListBlank.append rem' R_tail)
          by_cases hleaf : isLeafState391 q' = true
          · simp only [hleaf, ↓reduceIte]
            exact ⟨by simp, 1, le_refl 1, step_one hstep1⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih q' (walked ++ [w])
            rcases hout : walkTape391 q' (walked ++ [w]) rem' with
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

/-- Combined multi-pass `3.<reg_r>.inc` leaf execution from `main().0` (`State 390`):
runs all `(11 - r.val)` passes of `1.sel` (`m = 0 ↦ 1 ↦ ... ↦ 11 - r.val`) followed by
`1.inc`, landing at `@rootCfg391 pre (breakSlot 0 slot walked) (retStack walked)
(regs.set r.val (regs[r.val] + 1))`. -/
theorem inc_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape391 390 [] walked = .regLeaf (regIncStage3_391 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf391 s
        ⟨390, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (@rootCfg391 pre (breakSlot 0 slot walked) (retStack walked)
        (regs.set r.val (regs[r.val] + 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf391 sw
        ⟨390, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regIncStage3_391 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape391_sound 390 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf391 s
        ⟨390, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (@rootCfg391 pre (breakSlot 0 slot walked) (retStack walked)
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
      have hs10 : step zf391
          ⟨regIncStage3_391 10, Tape.mk'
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
        have h := step_mk'_right391 (q := regIncStage3_391 10) (q' := 13) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf391Trans (regIncStage3_391 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regIncStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf391
          ⟨regIncStage3_391 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right391 htr0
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

/-- Combined multi-pass `3.<reg_r>.decnz` leaf execution from `main().0` (`State 390`). -/
theorem decnz_leaf_reaches_main0 (r : Fin 11) (slot : ℕ) (walked : List (Fin 2))
    (hwalk : walkTape391 390 [] walked = .regLeaf (regDecnzStage3_391 r) walked [])
    (hsl : walked.length + (11 - r.val) + 3 ≤ slot)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (regs : List ℕ) (hregs : regs.length = 11) :
    ∃ s, 1 ≤ s ∧
      nSteps zf391 s
        ⟨390, Tape.mk' LB01
          (ListBlank.append (walked ++ List.replicate (slot - walked.length) 0 ++
            encodeRegs pre) (regsTape regs))⟩ =
      some (if regs[r.val] = 0 then
        @rootCfg391 pre (breakSlot 1 (slot + 1) walked) ((popBreakRev 1 walked.reverse).reverse) regs
      else
        @rootCfg391 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
          (regs.set r.val (regs[r.val] - 1))) := by
  have walk_exact : ∀ (R_rem : ListBlank (Fin 2)),
      ∃ sw, 1 ≤ sw ∧ nSteps zf391 sw
        ⟨390, Tape.mk' LB01 (ListBlank.append walked R_rem)⟩ =
        some ⟨regDecnzStage3_391 r, Tape.mk' (ListBlank.append walked.reverse LB01)
          R_rem⟩ := by
    intro R_rem
    have hws := walkTape391_sound 390 [] walked LB01 R_rem
    rw [hwalk] at hws
    obtain ⟨_, sw, hsw_pos, hs⟩ := hws
    exact ⟨sw, hsw_pos, hs⟩
  have loop : ∀ m k : ℕ, m + k = 11 - r.val →
      ∃ s, 1 ≤ s ∧ nSteps zf391 s
        ⟨390, Tape.mk' LB01
          (ListBlank.append walked
            (ListBlank.append (List.replicate m 1)
              (ListBlank.append (List.replicate (slot - (walked.length + m)) 0)
                (zf393SelRight pre m regs))))⟩ =
        some (if regs[r.val] = 0 then
          @rootCfg391 pre (breakSlot 1 (slot + 1) walked)
            ((popBreakRev 1 walked.reverse).reverse) regs
        else
          @rootCfg391 pre (breakSlot 0 (slot + 1) walked) (retStack walked)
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
      have hs10 : step zf391
          ⟨regDecnzStage3_391 10, Tape.mk'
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
        have h := step_mk'_right391 (q := regDecnzStage3_391 10) (q' := 5) (a := 1) (b := 1) (by rfl)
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
      have htr0 : zf391Trans (regDecnzStage3_391 ⟨r.val + m, hrm⟩) 0 =
          some (0, .right, 17) :=
        regDecnzStage3_step0 ⟨r.val + m, hrm⟩
      have hs0 : step zf391
          ⟨regDecnzStage3_391 ⟨r.val + m, hrm⟩,
            Tape.mk' (ListBlank.append (List.replicate m 1)
              (ListBlank.append walked.reverse LB01))
              ((ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
                (zf393SelRight pre m regs)).cons 0)⟩ =
          some ⟨17, Tape.mk'
            (ListBlank.append (walked ++ List.replicate m 1 ++ [0]).reverse LB01)
            (ListBlank.append (List.replicate (slot - (walked.length + m + 1)) 0)
              (zf393SelRight pre m regs))⟩ := by
        have h := step_mk'_right391 htr0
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



/-! ## 4. Static DAG Safety (`max_z ≤ 8`, `maxNeed ≤ 73`), `zf391RegStep`, and `slot 20 -> 73` -/

def staysInDag391 : Fin 391 → List (Fin 2) → Bool
  | _, [] => true
  | q, b :: xs =>
    match zf391Trans q b with
    | some (w, .right, q') => (w == b) && (!isLeafState391 q') && staysInDag391 q' xs
    | _ => false

theorem staysInDag391_prefix (q : Fin 391) {p w : List (Fin 2)}
    (hpw : p <+: w) (hw : staysInDag391 q w = true) :
    staysInDag391 q p = true := by
  induction p generalizing q w with
  | nil => rfl
  | cons b ps ih =>
    rcases w with _ | ⟨b', ws⟩
    · obtain ⟨t, ht⟩ := hpw; cases ht
    · obtain ⟨t, ht⟩ := hpw
      injection ht with hb hps; subst hb
      simp only [staysInDag391] at hw ⊢
      rcases htr : zf391Trans q b with _ | ⟨w0, d, q'⟩
      · rw [htr] at hw; cases hw
      · rw [htr] at hw
        cases d with
        | left => cases hw
        | right =>
          simp only [Bool.and_eq_true] at hw ⊢
          exact ⟨hw.1, ih q' ⟨t, hps⟩ hw.2⟩

theorem walkTape391_staysInDag (q : Fin 391) (walked p rest : List (Fin 2))
    (hp : staysInDag391 q p = true) :
    ∃ q', walkTape391 q walked (p ++ rest) = walkTape391 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil => exact ⟨q, by simp⟩
  | cons b ps ih =>
    simp only [staysInDag391] at hp
    rcases htr : zf391Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hwb : w = b := beq_iff_eq.mp hp.1.1; subst hwb
        simp only [List.cons_append, walkTape391, htr, beq_self_eq_true, hp.1.2,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨q', hq'⟩ := ih q₁ (walked ++ [w]) hp.2
        exact ⟨q', by rw [hq', List.append_assoc]; rfl⟩

theorem walkTape391_zeros_tail (q : Fin 391) (walked : List (Fin 2)) (n : ℕ) :
    match walkTape391 q walked (List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (walked.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (walked.length + n - w_l.length) 0 := by
  induction n generalizing q walked with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, walkTape391]
    rcases zf391Trans q 0 with _ | ⟨w, d, q'⟩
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
          by_cases hleaf : isLeafState391 q' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : walked.length + (n + 1) - (walked ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hih := ih q' (walked ++ [w])
            have hlen : (walked ++ [w]).length + n = walked.length + (n + 1) := by simp; omega
            simpa only [hlen] using hih
        · simp [hw]

theorem walkTape391_ip_zeros_tail (ip : List (Fin 2)) (n : ℕ)
    (hstay : staysInDag391 390 ip.dropLast = true) :
    match walkTape391 390 [] (ip ++ List.replicate n 0) with
    | .outOfFuel => True
    | .halt _ _ _ => True
    | .jumpLeft _ w_j r_j =>
      r_j = List.replicate (ip.length + n - (w_j.length + 1)) 0
    | .regLeaf _ w_l r_l =>
      r_l = List.replicate (ip.length + n - w_l.length) 0 := by
  by_cases hnil : ip = []
  · subst hnil
    simpa using walkTape391_zeros_tail 390 [] n
  · have hsplit : ip = ip.dropLast ++ [ip.getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    have hlen_dl : ip.dropLast.length + 1 = ip.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hnil; omega
    have hwalk_eq : walkTape391 390 [] (ip ++ List.replicate n 0) =
        walkTape391 390 [] (ip.dropLast ++ ([ip.getLast hnil] ++ List.replicate n 0)) := by
      rw [← List.append_assoc, ← hsplit]
    rw [hwalk_eq]
    obtain ⟨q', hq'⟩ := walkTape391_staysInDag 390 [] ip.dropLast
      ([ip.getLast hnil] ++ List.replicate n 0) hstay
    rw [hq', List.nil_append]
    simp only [List.singleton_append, walkTape391]
    rcases zf391Trans q' (ip.getLast hnil) with _ | ⟨w, d, q''⟩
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
          by_cases hleaf : isLeafState391 q'' = true
          · simp only [hleaf, ↓reduceIte]
            have hsub : ip.length + n - (ip.dropLast ++ [w]).length = n := by simp; omega
            rw [hsub]
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
            have hz := walkTape391_zeros_tail q'' (ip.dropLast ++ [w]) n
            have hlen : (ip.dropLast ++ [w]).length + n = ip.length + n := by simp; omega
            simpa only [hlen] using hz
        · simp [hw]

def walkNeed391 : WalkRes391 → ℕ
  | .halt _ w _ => w.length + 1
  | .jumpLeft _ w _ => w.length + 1
  | .regLeaf q w _ => w.length + (11 - (leafReg391 q).val) + 3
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

def dagSafe391 : ℕ → Fin 391 → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, q, depth, z, ones =>
    let checkBit (b : Fin 2) : Bool :=
      match zf391Trans q b with
      | none => depth + 1 ≤ 73
      | some (w, .left, q') =>
        w == 0 && depth + 1 ≤ 73 &&
        ((60 ≤ q'.val && q'.val ≤ 62) || (63 ≤ q'.val && q'.val ≤ 67 && q'.val - 63 ≤ ones))
      | some (w, .right, q') =>
        w == b &&
        let nz := if w == 0 then z + 1 else 0
        let nones := if w == 1 then ones + 1 else ones
        nz ≤ 8 &&
        if isLeafState391 q' then
          depth + 1 + (11 - (leafReg391 q').val) + 3 ≤ 73
        else
          dagSafe391 fuel q' (depth + 1) nz nones
    checkBit 0 && checkBit 1

theorem dagSafe391_root : dagSafe391 60 390 0 0 0 = true := by
  decide

theorem dagSafe391_sound (fuel : ℕ) (q : Fin 391) (walked rest : List (Fin 2))
    (hsafe : dagSafe391 fuel q walked.length (trailZeros walked.reverse) (walked.count 1) = true)
    (hok : scanZerosOk8 0 (walked.reverse ++ [1]) = true)
    (hlen : fuel ≤ rest.length) :
    match walkTape391 q walked rest with
    | .outOfFuel => False
    | .halt q_h w_h r_h =>
      w_h.length + 1 ≤ 73 ∧ w_h.length ≤ walked.length + fuel ∧
      (∀ ext, walkTape391 q walked (rest ++ ext) = .halt q_h w_h (r_h ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_h.length < walked.length + pfx.length →
        ∃ r', walkTape391 q walked pfx = .halt q_h w_h r')
    | .jumpLeft q' w_j r_j =>
      w_j.length + 1 ≤ 73 ∧ w_j.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_j.reverse ++ [1]) = true ∧
      (∃ suf, w_j = walked ++ suf ∧ staysInDag391 q suf = true) ∧
      ((60 ≤ q'.val ∧ q'.val ≤ 62) ∨ (63 ≤ q'.val ∧ q'.val ≤ 67 ∧ q'.val - 63 ≤ w_j.count 1)) ∧
      (∀ ext, walkTape391 q walked (rest ++ ext) = .jumpLeft q' w_j (r_j ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_j.length + 1 ≤ walked.length + pfx.length →
        ∃ r', walkTape391 q walked pfx = .jumpLeft q' w_j r')
    | .regLeaf q' w_l r_l =>
      isLeafState391 q' = true ∧
      w_l.length + (11 - (leafReg391 q').val) + 3 ≤ 73 ∧
      w_l.length ≤ walked.length + fuel ∧
      scanZerosOk8 0 (w_l.reverse ++ [1]) = true ∧
      (∃ suf, w_l = walked ++ suf ∧ staysInDag391 q suf.dropLast = true ∧
        walkTape391 q walked suf = .regLeaf q' w_l []) ∧
      (∀ ext, walkTape391 q walked (rest ++ ext) = .regLeaf q' w_l (r_l ++ ext)) ∧
      (∀ pfx suf, rest = pfx ++ suf → w_l.length ≤ walked.length + pfx.length →
        ∃ r', walkTape391 q walked pfx = .regLeaf q' w_l r') := by
  induction fuel generalizing q walked rest with
  | zero => simp [dagSafe391] at hsafe
  | succ fuel ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rem =>
      simp only [dagSafe391, Bool.and_eq_true] at hsafe
      have hb : (match zf391Trans q b with
        | none => walked.length + 1 ≤ 73
        | some (w, .left, q') =>
          w == 0 && walked.length + 1 ≤ 73 &&
          ((60 ≤ q'.val && q'.val ≤ 62) || (63 ≤ q'.val && q'.val ≤ 67 && q'.val - 63 ≤ walked.count 1))
        | some (w, .right, q') =>
          w == b &&
          let nz := if w == 0 then trailZeros walked.reverse + 1 else 0
          let nones := if w == 1 then walked.count 1 + 1 else walked.count 1
          nz ≤ 8 &&
          if isLeafState391 q' then
            walked.length + 1 + (11 - (leafReg391 q').val) + 3 ≤ 73
          else
            dagSafe391 fuel q' (walked.length + 1) nz nones) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hsafe.1
        · exact hsafe.2
      simp only [walkTape391]
      rcases htr : zf391Trans q b with _ | ⟨w, d, q'⟩
      · rw [htr] at hb
        refine ⟨of_decide_eq_true hb, by omega, fun ext => by simp [walkTape391, htr], ?_⟩
        intro pfx suf hcat hlt
        cases pfx with
        | nil => simp at hlt
        | cons b' pfx' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          obtain ⟨rfl, _⟩ := hcat
          exact ⟨b :: pfx', by simp [walkTape391, htr]⟩
      · rw [htr] at hb
        cases d with
        | left =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
          obtain ⟨⟨hw0, hle⟩, hq⟩ := hb
          subst hw0
          simp only [BEq.rfl, ↓reduceIte]
          refine ⟨hle, by omega, hok, ⟨[], by simp, rfl⟩, ?_, fun ext => by simp [walkTape391, htr], ?_⟩
          · rcases hq with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2, h3⟩
          · intro pfx suf hcat hle_p
            cases pfx with
            | nil => simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape391, htr]⟩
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
          by_cases hleaf : isLeafState391 q' = true
          · simp only [hleaf, ↓reduceIte] at hrest ⊢
            refine ⟨trivial, by rw [hlen']; exact of_decide_eq_true hrest, by rw [hlen']; omega, hok',
              ⟨[w], rfl, rfl, by simp [walkTape391, htr, hleaf]⟩,
              fun ext => by simp [walkTape391, htr, hleaf], ?_⟩
            intro pfx suf hcat hle_p
            cases pfx with
            | nil => rw [hlen'] at hle_p; simp at hle_p
            | cons b' pfx' =>
              simp only [List.cons_append, List.cons.injEq] at hcat
              obtain ⟨rfl, _⟩ := hcat
              exact ⟨pfx', by simp [walkTape391, htr, hleaf]⟩
          · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rw [← hlen', ← htz', ← hcnt'] at hrest
            have hih := ih q' (walked ++ [w]) rem hrest hok' (by simp at hlen; omega)
            rcases hout : walkTape391 q' (walked ++ [w]) rem with
              ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
            · rw [hout] at hih
              refine ⟨hih.1, by rw [hlen'] at hih; omega, fun ext => by
                simp only [List.cons_append, walkTape391, htr, BEq.rfl, ↓reduceIte, hleaf,
                  Bool.false_eq_true]
                exact hih.2.2.1 ext, ?_⟩
              intro pfx suf hcat hlt
              cases pfx with
              | nil =>
                have hws := walkTape391_sound q' (walked ++ [w]) rem default default
                rw [hout] at hws
                obtain ⟨s, hsl, _, _⟩ := hws
                exfalso; rw [hlen'] at hsl; simp at hlt; omega
              | cons b' pfx' =>
                simp only [List.cons_append, List.cons.injEq] at hcat
                obtain ⟨rfl, hrem⟩ := hcat
                obtain ⟨r', hr'⟩ := hih.2.2.2 pfx' suf hrem (by rw [hlen']; simp at hlt; omega)
                exact ⟨r', by simp [walkTape391, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hneed, hwlen, hokj, ⟨suf, hsuf_eq, hsuf_st⟩, hq_c, hext, hpfx⟩ := hih
              refine ⟨hneed, by rw [hlen'] at hwlen; omega, hokj,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  simp [staysInDag391, htr, hleaf, hsuf_st]⟩,
                hq_c,
                fun ext => by
                  simp only [List.cons_append, walkTape391, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape391, htr, hleaf, hr']⟩
            · rw [hout] at hih
              obtain ⟨hlq, hneed, hwlen, hokl, ⟨suf, hsuf_eq, hsuf_st, hsuf_walk⟩, hext, hpfx⟩ := hih
              have hsuf_ne : suf ≠ [] := by
                intro h0; subst h0; simp [walkTape391] at hsuf_walk
              have hdl : (w :: suf).dropLast = w :: suf.dropLast := by
                cases suf with
                | nil => exact False.elim (hsuf_ne rfl)
                | cons _ _ => rfl
              refine ⟨hlq, hneed, by rw [hlen'] at hwlen; omega, hokl,
                ⟨w :: suf, by simpa [List.append_assoc] using hsuf_eq, by
                  rw [hdl]; simp [staysInDag391, htr, hleaf, hsuf_st], by
                  simp [walkTape391, htr, hleaf, hsuf_walk]⟩,
                fun ext => by
                  simp only [List.cons_append, walkTape391, htr, BEq.rfl, ↓reduceIte, hleaf,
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
                exact ⟨r', by simp [walkTape391, htr, hleaf, hr']⟩
            · rw [hout] at hih; exact hih

def zf391RegStep (c : Zf393RegCfg) : Option Zf393RegCfg :=
  match walkTape391 390 [] (c.ip ++ List.replicate 60 0) with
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
    let r := (leafReg391 q').val
    let v := c.regs.getD r 0
    if isLeafInc391 q' then
      some ⟨retStack w, c.regs.set r (v + 1)⟩
    else if v = 0 then
      some ⟨(popBreakRev 1 w.reverse).reverse, c.regs⟩
    else
      some ⟨retStack w, c.regs.set r (v - 1)⟩

def zf391RegNSteps : ℕ → Zf393RegCfg → Option Zf393RegCfg
  | 0, c => some c
  | n + 1, c => (zf391RegStep c).bind (zf391RegNSteps n)

def Zf391RegHaltsFrom (c₀ : Zf393RegCfg) : Prop :=
  ∃ n c, zf391RegNSteps n c₀ = some c ∧ zf391RegStep c = none

def Zf391RegHalts : Prop :=
  Zf391RegHaltsFrom zf393RegInit

theorem zf391RegNSteps_snoc (n : ℕ) (c₀ c c' : Zf393RegCfg)
    (h1 : zf391RegNSteps n c₀ = some c) (h2 : zf391RegStep c = some c') :
    zf391RegNSteps (n + 1) c₀ = some c' := by
  induction n generalizing c₀ with
  | zero => obtain rfl : c₀ = c := Option.some.inj h1; simp [zf391RegNSteps, h2]
  | succ m ih =>
    simp only [zf391RegNSteps] at h1 ⊢
    rcases hst : zf391RegStep c₀ with _ | c₁
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; exact ih c₁ h1

theorem zf391RegNSteps_add (m n : ℕ) (c₀ : Zf393RegCfg) :
    zf391RegNSteps (m + n) c₀ = (zf391RegNSteps m c₀).bind (zf391RegNSteps n) := by
  induction m generalizing c₀ with
  | zero => simp [zf391RegNSteps]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [zf391RegNSteps]
    rcases zf391RegStep c₀ with _ | c₁
    · rfl
    · exact ih c₁

def nextSlot391 (c : Zf393RegCfg) (slot : ℕ) : ℕ :=
  match walkTape391 390 [] (c.ip ++ List.replicate 60 0) with
  | .jumpLeft q' w _ =>
    match q'.val with
    | 60 => breakSlot 0 slot w
    | 61 => breakSlot 1 slot w
    | 62 => breakSlot 2 slot w
    | _ => slot
  | .regLeaf q' w _ =>
    let r := (leafReg391 q').val
    let v := c.regs.getD r 0
    if isLeafInc391 q' then breakSlot 0 slot w
    else if v = 0 then breakSlot 1 (slot + 1) w
    else breakSlot 0 (slot + 1) w
  | _ => slot

def stepSlotOk391 (ip : List (Fin 2)) (slot : ℕ) : Bool :=
  ip.length ≤ slot && walkNeed391 (walkTape391 390 [] (ip ++ List.replicate 60 0)) ≤ slot

theorem stepSlotOk391_of_ge_73 (ip : List (Fin 2)) (slot : ℕ)
    (hip : ip.length ≤ 73) (hsl : 73 ≤ slot) :
    stepSlotOk391 ip slot = true := by
  have hs := dagSafe391_sound 60 390 [] (ip ++ List.replicate 60 0) dagSafe391_root rfl (by simp)
  unfold stepSlotOk391
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rcases hwalk : walkTape391 390 [] (ip ++ List.replicate 60 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q_j, w_j, r_j⟩ | ⟨q_l, w_l, r_l⟩ | _
  · rw [hwalk] at hs; simp only [walkNeed391]; omega
  · rw [hwalk] at hs; simp only [walkNeed391]; omega
  · rw [hwalk] at hs; simp only [walkNeed391]; omega
  · rw [hwalk] at hs; exact False.elim hs

/-- Forward 1-step simulation for `zf391` whenever `stepSlotOk391 c.ip slot = true`. -/
theorem tm_simulates_zf391RegStep_of_slot {slot : ℕ} {c : Zf393RegCfg}
    (hregs : c.regs.length = 11) (hdag_in : staysInDag391 390 c.ip.dropLast = true)
    (hok_sl : stepSlotOk391 c.ip slot = true) :
    match zf391RegStep c with
    | none =>
      ∃ s ch, nSteps zf391 s (@rootCfg391 pre slot c.ip c.regs) = some ch ∧ step zf391 ch = none
    | some c' =>
      ∃ s, 1 ≤ s ∧ c'.regs.length = 11 ∧ c'.ip.length ≤ 60 ∧
        staysInDag391 390 c'.ip.dropLast = true ∧ slot ≤ nextSlot391 c slot ∧
        nSteps zf391 s (@rootCfg391 pre slot c.ip c.regs) =
          some (@rootCfg391 pre (nextSlot391 c slot) c'.ip c'.regs) := by
  have hs := dagSafe391_sound 60 390 [] (c.ip ++ List.replicate 60 0) dagSafe391_root rfl (by simp)
  unfold stepSlotOk391 at hok_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_sl
  obtain ⟨hip_sl, hneed_sl⟩ := hok_sl
  unfold zf391RegStep nextSlot391
  rcases hwalk : walkTape391 390 [] (c.ip ++ List.replicate 60 0) with
    ⟨q_h, w_h, r_h⟩ | ⟨q', w_j, r_j⟩ | ⟨q', w_l, r_l⟩ | _
  · -- halt
    rw [hwalk] at hs hneed_sl
    obtain ⟨_, _, hext, hpfx⟩ := hs
    simp only [walkNeed391] at hneed_sl
    have hmatch : ∃ r_s, walkTape391 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .halt q_h w_h r_s := by
      by_cases h60 : slot - c.ip.length ≤ 60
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
    have hws := walkTape391_sound 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨s, _, hs_tm, hnone⟩ := hws
    have hroot : @rootCfg391 pre slot c.ip c.regs =
        treeWalkCfg 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg391, treeWalkCfg, ListBlank.append_assoc]
    rw [hroot]; exact ⟨s, _, hs_tm, hnone⟩
  · -- jumpLeft
    rw [hwalk] at hs hneed_sl
    obtain ⟨_, hw_le60, hok_j, ⟨suf_j, hsuf_j, hstays_wj⟩, hq_cases, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_j; subst hsuf_j
    simp only [walkNeed391] at hneed_sl
    have hmatch : ∃ r_s, walkTape391 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .jumpLeft q' w_j r_s := by
      by_cases h60 : slot - c.ip.length ≤ 60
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
    have hzt := walkTape391_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape391_sound 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    obtain ⟨_, s₁, hs₁_pos, hs₁⟩ := hws
    have hroot : @rootCfg391 pre slot c.ip c.regs =
        treeWalkCfg 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
          LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs)) := by
      simp [rootCfg391, treeWalkCfg, ListBlank.append_assoc]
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
      have hmatch_q : q'.val = 60 ∨ q'.val = 61 ∨ q'.val = 62 := by omega
      rcases hmatch_q with hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = breakState391 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 (popBreakRev_dropLast_prefix 0 w_j) (staysInDag391_prefix 390 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 0 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState391 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 (popBreakRev_dropLast_prefix 1 w_j) (staysInDag391_prefix 390 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 1 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = breakState391 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := break_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popBreakRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 (popBreakRev_dropLast_prefix 2 w_j) (staysInDag391_prefix 390 (List.dropLast_prefix w_j) hstays_wj),
          breakSlot_ge 2 slot w_j, nSteps_bind_eq hs₁ hs₂⟩
    · -- continue 0..4 (states 63..67)
      have hmatch_q : q'.val = 63 ∨ q'.val = 64 ∨ q'.val = 65 ∨ q'.val = 66 ∨ q'.val = 67 := by omega
      rcases hmatch_q with hq | hq | hq | hq | hq
      · simp only [hq]
        have hq_eq : q' = continueState391 0 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 0 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 0 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 ((List.dropLast_prefix _).trans (popContinueRev_prefix 0 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState391 1 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 1 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 1 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 ((List.dropLast_prefix _).trans (popContinueRev_prefix 1 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState391 2 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 2 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 2 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 ((List.dropLast_prefix _).trans (popContinueRev_prefix 2 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState391 3 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 3 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 3 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 ((List.dropLast_prefix _).trans (popContinueRev_prefix 3 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
      · simp only [hq]
        have hq_eq : q' = continueState391 4 := by ext; exact hq
        rw [hq_eq] at hs₁
        obtain ⟨s₂, _, hs₂⟩ := continue_k_reaches_main0 (pre := pre) 4 (by decide) slot w_j
          (by omega) (by omega) hok_j c.regs
        exact ⟨s₁ + s₂, by omega, hregs,
          by rw [List.length_reverse]; exact (popContinueRev_length_le 4 w_j.reverse).trans (by rw [List.length_reverse]; omega),
          staysInDag391_prefix 390 ((List.dropLast_prefix _).trans (popContinueRev_prefix 4 w_j)) hstays_wj,
          le_refl slot, nSteps_bind_eq hs₁ hs₂⟩
  · -- regLeaf
    rw [hwalk] at hs hneed_sl
    obtain ⟨hleaf_q, _, hw_le60, hok_l, ⟨suf_l, hsuf_l, hstays_wl, hself⟩, hext, hpfx⟩ := hs
    rw [List.nil_append] at hsuf_l; subst hsuf_l
    simp only [walkNeed391] at hneed_sl
    have hmatch : ∃ r_s, walkTape391 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0) =
        .regLeaf q' w_l r_s := by
      by_cases h60 : slot - c.ip.length ≤ 60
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
    have hzt := walkTape391_ip_zeros_tail c.ip (slot - c.ip.length) hdag_in
    rw [hr_s] at hzt
    have hadd_len : c.ip.length + (slot - c.ip.length) = slot := by omega
    rw [hadd_len] at hzt
    have hws := walkTape391_sound 390 [] (c.ip ++ List.replicate (slot - c.ip.length) 0)
      LB01 (ListBlank.append (encodeRegs pre) (regsTape c.regs))
    rw [hr_s] at hws
    have hcat := hws.1
    rw [List.nil_append, hzt] at hcat
    have hroot_wl : @rootCfg391 pre slot c.ip c.regs =
        ⟨390, Tape.mk' LB01
          (ListBlank.append (w_l ++ List.replicate (slot - w_l.length) 0 ++ encodeRegs pre)
            (regsTape c.regs))⟩ := by
      unfold rootCfg391; rw [hcat]
    have hlt_r : (leafReg391 q').val < c.regs.length := hregs.symm ▸ (leafReg391 q').isLt
    have hgetD : c.regs.getD (leafReg391 q').val 0 = c.regs[(leafReg391 q').val]'hlt_r := by
      simp [List.getD, getElem?_pos c.regs (leafReg391 q').val hlt_r]
    have hip0_len : (retStack w_l).length ≤ 60 := by
      unfold retStack; rw [List.length_reverse]
      exact (popBreakRev_length_le 0 w_l.reverse).trans (by rw [List.length_reverse]; omega)
    have hdag0 : staysInDag391 390 (retStack w_l).dropLast = true := by
      unfold retStack
      exact staysInDag391_prefix 390 (popBreakRev_dropLast_prefix 0 w_l) hstays_wl
    by_cases hinc : isLeafInc391 q' = true
    · simp only [hinc, ↓reduceIte]
      have hq_inc := leafReg391_inc_spec q' hleaf_q hinc
      rw [hq_inc] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := inc_leaf_reaches_main0 (pre := pre) (leafReg391 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
        breakSlot_ge 0 slot w_l, hs₂⟩
    · simp only [Bool.not_eq_true] at hinc
      simp only [hinc, Bool.false_eq_true, ↓reduceIte]
      have hq_dec := leafReg391_decnz_spec q' hleaf_q hinc
      rw [hq_dec] at hself
      obtain ⟨s₂, hs₂_pos, hs₂⟩ := decnz_leaf_reaches_main0 (pre := pre) (leafReg391 q') slot w_l
        hself hneed_sl hok_l c.regs hregs
      rw [← hroot_wl, ← hgetD] at hs₂
      by_cases hv : c.regs.getD (leafReg391 q').val 0 = 0
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        have hip1_len : (popBreakRev 1 w_l.reverse).reverse.length ≤ 60 := by
          rw [List.length_reverse]
          exact (popBreakRev_length_le 1 w_l.reverse).trans (by rw [List.length_reverse]; omega)
        have hdag1 : staysInDag391 390 (popBreakRev 1 w_l.reverse).reverse.dropLast = true :=
          staysInDag391_prefix 390 (popBreakRev_dropLast_prefix 1 w_l) hstays_wl
        exact ⟨s₂, hs₂_pos, hregs, hip1_len, hdag1,
          le_trans (Nat.le_succ slot) (breakSlot_ge 1 (slot + 1) w_l), hs₂⟩
      · simp only [hv, ↓reduceIte] at hs₂ ⊢
        exact ⟨s₂, hs₂_pos, by rw [List.length_set, hregs], hip0_len, hdag0,
          le_trans (Nat.le_succ slot) (breakSlot_ge 0 (slot + 1) w_l), hs₂⟩
  · rw [hwalk] at hs; exact False.elim hs

/-- Concrete checked step-with-slot simulator for bootstrapping `slot = 20 -> 73` in 101 steps. -/
def simStepWithSlot391 (st : Zf393RegCfg × ℕ) : Option (Zf393RegCfg × ℕ) :=
  if stepSlotOk391 st.1.ip st.2 then
    match zf391RegStep st.1 with
    | none => none
    | some c' => some (c', nextSlot391 st.1 st.2)
  else none

def simNWithSlot391 : ℕ → Zf393RegCfg × ℕ → Option (Zf393RegCfg × ℕ)
  | 0, st => some st
  | n + 1, st => (simStepWithSlot391 st).bind (simNWithSlot391 n)

def ip101 : List (Fin 2) := [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1]
def regs101 : List ℕ := [0, 0, 1, 0, 0, 0, 0, 7, 0, 1, 0]
def cfg101 : Zf393RegCfg := ⟨ip101, regs101⟩

theorem sim101_reaches_73 :
    simNWithSlot391 101 (zf393RegInit, 20) = some (cfg101, 73) := by
  decide

theorem simNWithSlot391_sound (n : ℕ) (c₀ c₁ : Zf393RegCfg) (sl₀ sl₁ : ℕ)
    (hregs : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 60)
    (hdag : staysInDag391 390 c₀.ip.dropLast = true)
    (hsim : simNWithSlot391 n (c₀, sl₀) = some (c₁, sl₁)) :
    zf391RegNSteps n c₀ = some c₁ ∧ c₁.regs.length = 11 ∧ c₁.ip.length ≤ 60 ∧
    staysInDag391 390 c₁.ip.dropLast = true ∧
    ∃ s, nSteps zf391 s (@rootCfg391 pre sl₀ c₀.ip c₀.regs) =
      some (@rootCfg391 pre sl₁ c₁.ip c₁.regs) := by
  induction n generalizing c₀ sl₀ with
  | zero =>
    simp only [simNWithSlot391, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    exact ⟨rfl, hregs, hip0, hdag, 0, rfl⟩
  | succ m ih =>
    simp only [simNWithSlot391, simStepWithSlot391] at hsim
    by_cases hok : stepSlotOk391 c₀.ip sl₀ = true
    · simp only [hok, ↓reduceIte] at hsim
      have htm := tm_simulates_zf391RegStep_of_slot (pre := pre) hregs hdag hok
      rcases hst : zf391RegStep c₀ with _ | c_mid
      · rw [hst] at hsim; cases hsim
      · rw [hst] at hsim htm
        simp only [Option.bind_some] at hsim
        obtain ⟨s₁, _, hregs_m, hip_m, hdag_m, _, hs₁⟩ := htm
        obtain ⟨hn_m, hregs₁, hip₁, hdag₁, s₂, hs₂⟩ :=
          ih c_mid (nextSlot391 c₀ sl₀) hregs_m hip_m hdag_m hsim
        refine ⟨?_, hregs₁, hip₁, hdag₁, s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩
        simp only [zf391RegNSteps, hst, Option.bind_some, hn_m]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hsim; cases hsim

theorem halts_from_slot73_iff {c₀ : Zf393RegCfg} {sl₀ : ℕ}
    (hregs0 : c₀.regs.length = 11) (hip0 : c₀.ip.length ≤ 60)
    (hdag0 : staysInDag391 390 c₀.ip.dropLast = true) (hsl0 : 73 ≤ sl₀) :
    (eval (step zf391) (@rootCfg391 pre sl₀ c₀.ip c₀.regs)).Dom ↔ Zf391RegHaltsFrom c₀ := by
  rw [Part.dom_iff_mem]
  simp_rw [mem_eval_iff_nSteps]
  constructor
  · rintro ⟨ch, T, hT, hhalt⟩
    have hinf : ∀ n : ℕ, Zf391RegHaltsFrom c₀ ∨ ∃ sl s c, n ≤ s ∧ 73 ≤ sl ∧
        c.regs.length = 11 ∧ c.ip.length ≤ 60 ∧ staysInDag391 390 c.ip.dropLast = true ∧
        zf391RegNSteps n c₀ = some c ∧
        nSteps zf391 s (@rootCfg391 pre sl₀ c₀.ip c₀.regs) =
          some (@rootCfg391 pre sl c.ip c.regs) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨sl₀, 0, c₀, le_refl 0, hsl0, hregs0, hip0, hdag0, rfl, rfl⟩
      | succ n ih =>
        rcases ih with hH | ⟨sl, s, c, hns, hsl, hregs, hip, hdag, hreg, hsteps⟩
        · exact Or.inl hH
        · have hok := stepSlotOk391_of_ge_73 c.ip sl (by omega) hsl
          have htm := tm_simulates_zf391RegStep_of_slot (pre := pre) hregs hdag hok
          rcases hst : zf391RegStep c with _ | c'
          · exact Or.inl ⟨n, c, hreg, hst⟩
          · rw [hst] at htm
            obtain ⟨ds, hds1, hregs', hip', hdag', hsl_le, hds⟩ := htm
            exact Or.inr ⟨nextSlot391 c sl, s + ds, c', by omega, by omega, hregs', hip', hdag',
              zf391RegNSteps_snoc n c₀ c c' hreg hst, nSteps_bind_eq hsteps hds⟩
    rcases hinf (T + 1) with hH | ⟨_, s, _, hTs, _, _, _, _, _, hsteps⟩
    · exact hH
    · have hsplit : s = T + (s - T) := by omega
      rw [hsplit, nSteps_add, hT, Option.bind_some, nSteps_of_halt hhalt (by omega)] at hsteps
      cases hsteps
  · rintro ⟨n, c, hn, hnone⟩
    have hsim : ∀ m (c₁ : Zf393RegCfg) sl₁,
        c₁.regs.length = 11 → c₁.ip.length ≤ 60 → staysInDag391 390 c₁.ip.dropLast = true →
        73 ≤ sl₁ → zf391RegNSteps m c₁ = some c →
        ∃ sl' s', 73 ≤ sl' ∧ c.regs.length = 11 ∧ c.ip.length ≤ 60 ∧
          staysInDag391 390 c.ip.dropLast = true ∧
          nSteps zf391 s' (@rootCfg391 pre sl₁ c₁.ip c₁.regs) =
            some (@rootCfg391 pre sl' c.ip c.regs) := by
      intro m
      induction m with
      | zero =>
        intro c₁ sl₁ hr hi hd hs h0
        obtain rfl : c₁ = c := Option.some.inj h0
        exact ⟨sl₁, 0, hs, hr, hi, hd, rfl⟩
      | succ m ih =>
        intro c₁ sl₁ hr hi hd hs hm
        simp only [zf391RegNSteps] at hm
        have hok := stepSlotOk391_of_ge_73 c₁.ip sl₁ (by omega) hs
        have htm := tm_simulates_zf391RegStep_of_slot (pre := pre) hr hd hok
        rcases hst : zf391RegStep c₁ with _ | c₂
        · rw [hst] at hm; cases hm
        · rw [hst] at hm htm
          obtain ⟨s₁, _, hr2, hi2, hd2, hsl_le, hs₁⟩ := htm
          obtain ⟨sl', s₂, hsl', hrc, hic, hdc, hs₂⟩ :=
            ih c₂ (nextSlot391 c₁ sl₁) hr2 hi2 hd2 (by omega) hm
          exact ⟨sl', s₁ + s₂, hsl', hrc, hic, hdc, nSteps_bind_eq hs₁ hs₂⟩
    obtain ⟨sl', s₁, hsl', hrc, hic, hdc, hs₁⟩ := hsim n c₀ sl₀ hregs0 hip0 hdag0 hsl0 hn
    have hok := stepSlotOk391_of_ge_73 c.ip sl' (by omega) hsl'
    have htm := tm_simulates_zf391RegStep_of_slot (pre := pre) hrc hdc hok
    rw [hnone] at htm
    obtain ⟨s₂, ch, hs₂, hch⟩ := htm
    exact ⟨ch, s₁ + s₂, nSteps_bind_eq hs₁ hs₂, hch⟩

theorem zf391RegHalts_iff_from_cfg101 : Zf391RegHalts ↔ Zf391RegHaltsFrom cfg101 := by
  have : Fact (([0] : List ℕ) ≠ []) := ⟨by decide⟩
  have h101 : zf391RegNSteps 101 zf393RegInit = some cfg101 :=
    (simNWithSlot391_sound (pre := [0]) 101 zf393RegInit cfg101 20 73 rfl (by decide) rfl
      sim101_reaches_73).1
  constructor
  · rintro ⟨n, c, hn, hnone⟩
    by_cases hlt : n < 101
    · have h101' : 101 = n + ((100 - n) + 1) := by omega
      rw [h101', zf391RegNSteps_add, hn, Option.bind_some] at h101
      simp only [zf391RegNSteps, hnone, Option.bind_none, reduceCtorEq] at h101
    · have hn' : n = 101 + (n - 101) := by omega
      rw [hn', zf391RegNSteps_add, h101, Option.bind_some] at hn
      exact ⟨n - 101, c, hn, hnone⟩
  · rintro ⟨n, c, hn, hnone⟩
    refine ⟨101 + n, c, ?_, hnone⟩
    rw [zf391RegNSteps_add, h101, Option.bind_some, hn]

theorem zf391_halts_from_root20_iff_zf391RegHalts :
    (eval (step zf391) (@rootCfg391 pre 20 [] (List.replicate 11 0))).Dom ↔ Zf391RegHalts := by
  obtain ⟨_, hregs101, hip101, hdag101, s₁, hs₁⟩ :=
    simNWithSlot391_sound (pre := pre) 101 zf393RegInit cfg101 20 73 rfl (by decide) rfl
      sim101_reaches_73
  dsimp only [zf393RegInit] at hs₁
  rw [nSteps_eval_dom hs₁, halts_from_slot73_iff hregs101 hip101 hdag101 (le_refl 73),
    ← zf391RegHalts_iff_from_cfg101]

end GenericPrefix391

/-! ## 5. Lockstep 330-Leaf Bijection (`Zf391RegHalts ↔ Zf393RegHalts`) -/

/-- Injection of non-main `zf393` states (`0..58, 60..98, 222..225, 288..392`) into `zf391`. -/
def iota391 (q : Fin 393) : Fin 391 :=
  if h1 : q.val < 59 then ⟨q.val, by omega⟩
  else if h2 : q.val < 99 then ⟨q.val - 1, by omega⟩
  else if h3 : 222 ≤ q.val ∧ q.val < 226 then ⟨q.val - 124, by omega⟩
  else if h4 : 288 ≤ q.val then ⟨q.val - 186, by omega⟩
  else 390


def leaf393_0 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 15 then
    if k.val < 7 then
      if k.val < 3 then
        if k.val < 1 then
          ([0], 95)
        else
          if k.val < 2 then
            ([1, 0], 342)
          else
            ([1, 1, 0], 346)
      else
        if k.val < 5 then
          if k.val < 4 then
            ([1, 1, 1, 0], 352)
          else
            ([1, 1, 1, 1, 0], 356)
        else
          if k.val < 6 then
            ([1, 1, 1, 1, 1, 0, 0], 313)
          else
            ([1, 1, 1, 1, 1, 0, 1], 377)
    else
      if k.val < 11 then
        if k.val < 9 then
          if k.val < 8 then
            ([1, 1, 1, 1, 1, 1, 0], 360)
          else
            ([1, 1, 1, 1, 1, 1, 1, 0, 0], 313)
        else
          if k.val < 10 then
            ([1, 1, 1, 1, 1, 1, 1, 0, 1], 377)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 0], 364)
      else
        if k.val < 13 then
          if k.val < 12 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 313)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 377)
        else
          if k.val < 14 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 366)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 313)
  else
    if k.val < 22 then
      if k.val < 18 then
        if k.val < 16 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 377)
        else
          if k.val < 17 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 368)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 304)
      else
        if k.val < 20 then
          if k.val < 19 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 321)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 319)
        else
          if k.val < 21 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 320)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 319)
    else
      if k.val < 26 then
        if k.val < 24 then
          if k.val < 23 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 298)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 325)
        else
          if k.val < 25 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 320)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 319)
      else
        if k.val < 28 then
          if k.val < 27 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 329)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 390)
        else
          if k.val < 29 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 325)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 331)

def leaf393_1 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 45 then
    if k.val < 37 then
      if k.val < 33 then
        if k.val < 31 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 325)
        else
          if k.val < 32 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 0], 320)
      else
        if k.val < 35 then
          if k.val < 34 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 0], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1, 0], 319)
        else
          if k.val < 36 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1, 1], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0], 321)
    else
      if k.val < 41 then
        if k.val < 39 then
          if k.val < 38 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 1, 0], 304)
        else
          if k.val < 40 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 1, 1], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 0], 319)
      else
        if k.val < 43 then
          if k.val < 42 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 1], 325)
        else
          if k.val < 44 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 1], 331)
  else
    if k.val < 52 then
      if k.val < 48 then
        if k.val < 46 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 0], 390)
        else
          if k.val < 47 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 0, 0], 321)
      else
        if k.val < 50 then
          if k.val < 49 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 0, 1, 0], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 0, 1, 1], 327)
        else
          if k.val < 51 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 0, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 0, 1, 0], 298)
    else
      if k.val < 56 then
        if k.val < 54 then
          if k.val < 53 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 0, 1, 1], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 1, 0], 323)
        else
          if k.val < 55 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 1, 1], 331)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0, 0], 320)
      else
        if k.val < 58 then
          if k.val < 57 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0, 1, 1], 327)
        else
          if k.val < 59 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0], 323)

def leaf393_2 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 75 then
    if k.val < 67 then
      if k.val < 63 then
        if k.val < 61 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 0, 0], 325)
        else
          if k.val < 62 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0, 1], 331)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 390)
      else
        if k.val < 65 then
          if k.val < 64 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 319)
        else
          if k.val < 66 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 321)
    else
      if k.val < 71 then
        if k.val < 69 then
          if k.val < 68 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 320)
        else
          if k.val < 70 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 321)
      else
        if k.val < 73 then
          if k.val < 72 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 327)
        else
          if k.val < 74 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 325)
  else
    if k.val < 82 then
      if k.val < 78 then
        if k.val < 76 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 320)
        else
          if k.val < 77 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1], 327)
      else
        if k.val < 80 then
          if k.val < 79 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0], 325)
        else
          if k.val < 81 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1], 331)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 305)
    else
      if k.val < 86 then
        if k.val < 84 then
          if k.val < 83 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 392)
        else
          if k.val < 85 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 390)
      else
        if k.val < 88 then
          if k.val < 87 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 390)
        else
          if k.val < 89 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 319)

def leaf393_3 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 105 then
    if k.val < 97 then
      if k.val < 93 then
        if k.val < 91 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 320)
        else
          if k.val < 92 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 320)
      else
        if k.val < 95 then
          if k.val < 94 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 327)
        else
          if k.val < 96 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 321)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 304)
    else
      if k.val < 101 then
        if k.val < 99 then
          if k.val < 98 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 323)
        else
          if k.val < 100 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 331)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              0, 0], 320)
      else
        if k.val < 103 then
          if k.val < 102 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              0, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              0, 1, 1], 327)
        else
          if k.val < 104 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
              0, 0], 325)
  else
    if k.val < 112 then
      if k.val < 108 then
        if k.val < 106 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
            0, 1], 331)
        else
          if k.val < 107 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
              1, 0], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
              1, 1], 298)
      else
        if k.val < 110 then
          if k.val < 109 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0], 392)
        else
          if k.val < 111 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 0, 0], 390)
    else
      if k.val < 116 then
        if k.val < 114 then
          if k.val < 113 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 0, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 0, 1, 1], 305)
        else
          if k.val < 115 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 1, 1], 300)
      else
        if k.val < 118 then
          if k.val < 117 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 0], 329)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 1, 0], 298)
        else
          if k.val < 119 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 1, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 0], 327)

def leaf393_4 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 135 then
    if k.val < 127 then
      if k.val < 123 then
        if k.val < 121 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 0, 1, 1, 0, 0], 300)
        else
          if k.val < 122 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 0, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 0], 327)
      else
        if k.val < 125 then
          if k.val < 124 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1, 0, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], 390)
        else
          if k.val < 126 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1, 1, 0], 298)
    else
      if k.val < 131 then
        if k.val < 129 then
          if k.val < 128 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1, 1, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 1, 0], 329)
        else
          if k.val < 130 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 1, 1, 0], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 1, 1, 1], 298)
      else
        if k.val < 133 then
          if k.val < 132 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0], 329)
        else
          if k.val < 134 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 1], 390)
  else
    if k.val < 142 then
      if k.val < 138 then
        if k.val < 136 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 0, 0, 0], 298)
        else
          if k.val < 137 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0, 0, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0, 1], 327)
      else
        if k.val < 140 then
          if k.val < 139 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], 298)
        else
          if k.val < 141 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 327)
    else
      if k.val < 146 then
        if k.val < 144 then
          if k.val < 143 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 390)
        else
          if k.val < 145 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 351)
      else
        if k.val < 148 then
          if k.val < 147 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 364)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 358)
        else
          if k.val < 149 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 368)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 92)

def leaf393_5 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 165 then
    if k.val < 157 then
      if k.val < 153 then
        if k.val < 151 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 355)
        else
          if k.val < 152 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 366)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 358)
      else
        if k.val < 155 then
          if k.val < 154 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 368)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 92)
        else
          if k.val < 156 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], 298)
    else
      if k.val < 161 then
        if k.val < 159 then
          if k.val < 158 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], 302)
        else
          if k.val < 160 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 325)
      else
        if k.val < 163 then
          if k.val < 162 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              0, 0, 0], 298)
        else
          if k.val < 164 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              0, 0, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              0, 1], 325)
  else
    if k.val < 172 then
      if k.val < 168 then
        if k.val < 166 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
            1, 0, 0], 325)
        else
          if k.val < 167 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              1, 0, 1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              1, 1, 0, 0], 305)
      else
        if k.val < 170 then
          if k.val < 169 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              1, 1, 0, 1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              1, 1, 1, 0], 298)
        else
          if k.val < 171 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1,
              1, 1, 1, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 329)
    else
      if k.val < 176 then
        if k.val < 174 then
          if k.val < 173 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 331)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              0], 305)
        else
          if k.val < 175 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
              1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
              0], 300)
      else
        if k.val < 178 then
          if k.val < 177 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
              1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              0], 390)
        else
          if k.val < 179 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              1], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 0], 298)

def leaf393_6 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 195 then
    if k.val < 187 then
      if k.val < 183 then
        if k.val < 181 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            0, 1], 300)
        else
          if k.val < 182 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0], 298)
      else
        if k.val < 185 then
          if k.val < 184 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1], 325)
        else
          if k.val < 186 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0, 0, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0, 0, 1, 0], 390)
    else
      if k.val < 191 then
        if k.val < 189 then
          if k.val < 188 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0, 0, 1, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0, 1, 0], 298)
        else
          if k.val < 190 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 0, 1, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 0], 329)
      else
        if k.val < 193 then
          if k.val < 192 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0, 1, 1, 1], 302)
        else
          if k.val < 194 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0], 329)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 0], 300)
  else
    if k.val < 202 then
      if k.val < 198 then
        if k.val < 196 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 0, 1], 302)
        else
          if k.val < 197 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0], 329)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], 390)
      else
        if k.val < 200 then
          if k.val < 199 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1], 305)
        else
          if k.val < 201 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1], 300)
    else
      if k.val < 206 then
        if k.val < 204 then
          if k.val < 203 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], 329)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0], 298)
        else
          if k.val < 205 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 327)
      else
        if k.val < 208 then
          if k.val < 207 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1], 302)
        else
          if k.val < 209 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0], 390)

def leaf393_7 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 225 then
    if k.val < 217 then
      if k.val < 213 then
        if k.val < 211 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], 390)
        else
          if k.val < 212 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0], 298)
      else
        if k.val < 215 then
          if k.val < 214 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0], 329)
        else
          if k.val < 216 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1], 298)
    else
      if k.val < 221 then
        if k.val < 219 then
          if k.val < 218 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 302)
        else
          if k.val < 220 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 327)
      else
        if k.val < 223 then
          if k.val < 222 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0], 390)
        else
          if k.val < 224 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 298)
  else
    if k.val < 232 then
      if k.val < 228 then
        if k.val < 226 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 300)
        else
          if k.val < 227 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 300)
      else
        if k.val < 230 then
          if k.val < 229 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 390)
        else
          if k.val < 231 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 302)
    else
      if k.val < 236 then
        if k.val < 234 then
          if k.val < 233 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 390)
        else
          if k.val < 235 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 305)
      else
        if k.val < 238 then
          if k.val < 237 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 320)
        else
          if k.val < 239 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 327)

def leaf393_8 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 255 then
    if k.val < 247 then
      if k.val < 243 then
        if k.val < 241 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
            0, 0], 320)
        else
          if k.val < 242 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              0, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              0, 1, 1], 327)
      else
        if k.val < 245 then
          if k.val < 244 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 0], 320)
        else
          if k.val < 246 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1], 327)
    else
      if k.val < 251 then
        if k.val < 249 then
          if k.val < 248 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1], 304)
        else
          if k.val < 250 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 0], 390)
      else
        if k.val < 253 then
          if k.val < 252 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1], 325)
        else
          if k.val < 254 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0], 319)
  else
    if k.val < 262 then
      if k.val < 258 then
        if k.val < 256 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 0, 1, 0], 329)
        else
          if k.val < 257 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 1, 1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 0], 305)
      else
        if k.val < 260 then
          if k.val < 259 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 1], 81)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0], 79)
        else
          if k.val < 261 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1], 298)
    else
      if k.val < 266 then
        if k.val < 264 then
          if k.val < 263 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 388)
        else
          if k.val < 265 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 354)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 366)
      else
        if k.val < 268 then
          if k.val < 267 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 93)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 305)
        else
          if k.val < 269 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 81)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], 298)

def leaf393_9 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 285 then
    if k.val < 277 then
      if k.val < 273 then
        if k.val < 271 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 302)
        else
          if k.val < 272 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 305)
      else
        if k.val < 275 then
          if k.val < 274 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], 300)
        else
          if k.val < 276 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], 302)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 325)
    else
      if k.val < 281 then
        if k.val < 279 then
          if k.val < 278 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0], 300)
        else
          if k.val < 280 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0,
              0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0,
              1], 302)
      else
        if k.val < 283 then
          if k.val < 282 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0,
              0], 325)
        else
          if k.val < 284 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0,
              1], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
              0, 0], 305)
  else
    if k.val < 292 then
      if k.val < 288 then
        if k.val < 286 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
            0, 1], 298)
        else
          if k.val < 287 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
              1, 0], 298)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
              1, 1], 300)
      else
        if k.val < 290 then
          if k.val < 289 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 325)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 331)
        else
          if k.val < 291 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 300)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], 390)
    else
      if k.val < 296 then
        if k.val < 294 then
          if k.val < 293 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 319)
        else
          if k.val < 295 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 319)
      else
        if k.val < 298 then
          if k.val < 297 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 304)
        else
          if k.val < 299 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              0], 304)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
              1, 0], 319)

def leaf393_10 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 315 then
    if k.val < 307 then
      if k.val < 303 then
        if k.val < 301 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0,
            1, 1], 327)
        else
          if k.val < 302 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 0], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 0], 320)
      else
        if k.val < 305 then
          if k.val < 304 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1, 1], 327)
        else
          if k.val < 306 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0], 319)
    else
      if k.val < 311 then
        if k.val < 309 then
          if k.val < 308 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1], 320)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0], 327)
        else
          if k.val < 310 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 1, 0], 304)
      else
        if k.val < 313 then
          if k.val < 312 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 1, 1], 329)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0], 390)
        else
          if k.val < 314 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0, 1, 0], 304)
  else
    if k.val < 322 then
      if k.val < 318 then
        if k.val < 316 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 0, 1, 1], 329)
        else
          if k.val < 317 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0], 319)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1], 320)
      else
        if k.val < 320 then
          if k.val < 319 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 327)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 390)
        else
          if k.val < 321 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 325)
    else
      if k.val < 326 then
        if k.val < 324 then
          if k.val < 323 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 331)
        else
          if k.val < 325 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 390)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 325)
      else
        if k.val < 328 then
          if k.val < 327 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 323)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 331)
        else
          if k.val < 329 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 305)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 222)

def leaf393 (k : Fin 330) : List (Fin 2) × Fin 393 :=
  if k.val < 150 then
    if k.val < 60 then
      if k.val < 30 then
        leaf393_0 k
      else
        leaf393_1 k
    else
      if k.val < 90 then
        leaf393_2 k
      else
        if k.val < 120 then
          leaf393_3 k
        else
          leaf393_4 k
  else
    if k.val < 240 then
      if k.val < 180 then
        leaf393_5 k
      else
        if k.val < 210 then
          leaf393_6 k
        else
          leaf393_7 k
    else
      if k.val < 270 then
        leaf393_8 k
      else
        if k.val < 300 then
          leaf393_9 k
        else
          leaf393_10 k

def leaf391_0 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 15 then
    if k.val < 7 then
      if k.val < 3 then
        if k.val < 1 then
          ([0], 94)
        else
          if k.val < 2 then
            ([1, 0], 156)
          else
            ([1, 1, 0], 160)
      else
        if k.val < 5 then
          if k.val < 4 then
            ([1, 1, 1, 0], 166)
          else
            ([1, 1, 1, 1, 0], 170)
        else
          if k.val < 6 then
            ([1, 1, 1, 1, 1, 0, 0], 127)
          else
            ([1, 1, 1, 1, 1, 0, 1], 191)
    else
      if k.val < 11 then
        if k.val < 9 then
          if k.val < 8 then
            ([1, 1, 1, 1, 1, 1, 0], 174)
          else
            ([1, 1, 1, 1, 1, 1, 1, 0, 0], 127)
        else
          if k.val < 10 then
            ([1, 1, 1, 1, 1, 1, 1, 0, 1], 191)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 0], 178)
      else
        if k.val < 13 then
          if k.val < 12 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 127)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], 191)
        else
          if k.val < 14 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0], 180)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0], 127)
  else
    if k.val < 22 then
      if k.val < 18 then
        if k.val < 16 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1], 191)
        else
          if k.val < 17 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0], 182)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1], 118)
      else
        if k.val < 20 then
          if k.val < 19 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1], 135)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 133)
        else
          if k.val < 21 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 134)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], 133)
    else
      if k.val < 26 then
        if k.val < 24 then
          if k.val < 23 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], 112)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], 139)
        else
          if k.val < 25 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 134)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 133)
      else
        if k.val < 28 then
          if k.val < 27 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 143)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 204)
        else
          if k.val < 29 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 139)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 145)

def leaf391_1 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 45 then
    if k.val < 37 then
      if k.val < 33 then
        if k.val < 31 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 139)
        else
          if k.val < 32 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], 133)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], 134)
      else
        if k.val < 35 then
          if k.val < 34 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0], 134)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0], 133)
        else
          if k.val < 36 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1], 141)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0], 135)
    else
      if k.val < 41 then
        if k.val < 39 then
          if k.val < 38 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0], 135)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0], 118)
        else
          if k.val < 40 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1], 141)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0], 133)
      else
        if k.val < 43 then
          if k.val < 42 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1,
              0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1,
              1], 139)
        else
          if k.val < 44 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0], 137)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], 145)
  else
    if k.val < 52 then
      if k.val < 48 then
        if k.val < 46 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0], 204)
        else
          if k.val < 47 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0], 135)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0,
              0], 135)
      else
        if k.val < 50 then
          if k.val < 49 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0,
              1, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0,
              1, 1], 141)
        else
          if k.val < 51 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1,
              0, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1,
              0, 1, 0], 112)
    else
      if k.val < 56 then
        if k.val < 54 then
          if k.val < 53 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1,
              0, 1, 1], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1,
              1, 0], 137)
        else
          if k.val < 55 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1,
              1, 1], 145)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0,
              0], 134)
      else
        if k.val < 58 then
          if k.val < 57 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0,
              1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0,
              1, 1], 141)
        else
          if k.val < 59 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 0, 1], 137)

def leaf391_2 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 75 then
    if k.val < 67 then
      if k.val < 63 then
        if k.val < 61 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
            0, 1, 0, 0, 0, 0], 139)
        else
          if k.val < 62 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 0, 1], 145)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 0, 0, 0, 0], 204)
      else
        if k.val < 65 then
          if k.val < 64 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 0, 0, 0, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 0, 0, 1], 133)
        else
          if k.val < 66 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 0, 1, 0], 134)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 0, 1, 1], 135)
    else
      if k.val < 71 then
        if k.val < 69 then
          if k.val < 68 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 0, 0], 135)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 0, 1], 134)
        else
          if k.val < 70 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 1, 0], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 1, 1, 0], 135)
      else
        if k.val < 73 then
          if k.val < 72 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 1, 1, 1, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 0, 1, 1, 1, 1, 1, 1], 141)
        else
          if k.val < 74 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 0, 1], 139)
  else
    if k.val < 82 then
      if k.val < 78 then
        if k.val < 76 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
            0, 1, 0, 1, 1, 0, 0, 0, 0], 134)
        else
          if k.val < 77 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 0, 0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 0, 0, 1, 1], 141)
      else
        if k.val < 80 then
          if k.val < 79 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 0, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 1, 0, 0], 139)
        else
          if k.val < 81 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 1, 0, 1], 145)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 1, 1, 0], 119)
    else
      if k.val < 86 then
        if k.val < 84 then
          if k.val < 83 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 0, 1, 1, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 0, 1, 1, 1], 206)
        else
          if k.val < 85 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 0, 0], 204)
      else
        if k.val < 88 then
          if k.val < 87 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 0, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 0, 0, 0, 0], 204)
        else
          if k.val < 89 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 0, 0, 0, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 0, 0, 1], 133)

def leaf391_3 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 105 then
    if k.val < 97 then
      if k.val < 93 then
        if k.val < 91 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
            0, 1, 1, 0, 1, 1, 0, 1, 0], 134)
        else
          if k.val < 92 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 0, 1, 1], 135)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 0, 0], 134)
      else
        if k.val < 95 then
          if k.val < 94 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 0, 1], 135)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 0, 0], 141)
        else
          if k.val < 96 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0], 135)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0], 118)
    else
      if k.val < 101 then
        if k.val < 99 then
          if k.val < 98 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 1, 0], 137)
        else
          if k.val < 100 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 0, 1, 1, 1, 1, 1, 1], 145)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 0, 0, 0], 134)
      else
        if k.val < 103 then
          if k.val < 102 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 0, 0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 0, 0, 1, 1], 141)
        else
          if k.val < 104 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 0, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 1, 0, 0], 139)
  else
    if k.val < 112 then
      if k.val < 108 then
        if k.val < 106 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
            0, 1, 1, 1, 1, 0, 1], 145)
        else
          if k.val < 107 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 1, 1, 0], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              0, 1, 1, 1, 1, 1, 1], 112)
      else
        if k.val < 110 then
          if k.val < 109 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              1, 0, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              1, 0, 1], 206)
        else
          if k.val < 111 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1,
              1, 1], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              0, 0, 0], 204)
    else
      if k.val < 116 then
        if k.val < 114 then
          if k.val < 113 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              0, 0, 1, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              0, 0, 1, 1], 119)
        else
          if k.val < 115 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              0, 1, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              0, 1, 1], 114)
      else
        if k.val < 118 then
          if k.val < 117 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              1, 0], 143)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              1, 1, 0], 112)
        else
          if k.val < 119 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0,
              1, 1, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 0], 141)

def leaf391_4 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 135 then
    if k.val < 127 then
      if k.val < 123 then
        if k.val < 121 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
            0, 0, 1, 0, 0], 114)
        else
          if k.val < 122 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 0, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 0], 141)
      else
        if k.val < 125 then
          if k.val < 124 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 1, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 1, 0, 1, 0], 204)
        else
          if k.val < 126 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 1, 0, 1, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 1, 1, 0], 112)
    else
      if k.val < 131 then
        if k.val < 129 then
          if k.val < 128 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 0, 1, 1, 1, 1, 1], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              0, 1], 143)
        else
          if k.val < 130 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              1, 0], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1,
              1, 1], 112)
      else
        if k.val < 133 then
          if k.val < 132 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0], 114)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0], 143)
        else
          if k.val < 134 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1,
              0], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1,
              1], 204)
  else
    if k.val < 142 then
      if k.val < 138 then
        if k.val < 136 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0], 112)
        else
          if k.val < 137 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1], 114)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0], 141)
      else
        if k.val < 140 then
          if k.val < 139 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1], 116)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0], 112)
        else
          if k.val < 141 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], 114)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1], 141)
    else
      if k.val < 146 then
        if k.val < 144 then
          if k.val < 143 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 139)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 204)
        else
          if k.val < 145 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 137)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 165)
      else
        if k.val < 148 then
          if k.val < 147 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 178)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 172)
        else
          if k.val < 149 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 182)
          else
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 91)

def leaf391_5 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 165 then
    if k.val < 157 then
      if k.val < 153 then
        if k.val < 151 then
          ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 169)
        else
          if k.val < 152 then
            ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 180)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 0], 172)
      else
        if k.val < 155 then
          if k.val < 154 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 0], 182)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              0, 1, 1], 91)
        else
          if k.val < 156 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 0, 0, 0], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 0, 0, 1], 112)
    else
      if k.val < 161 then
        if k.val < 159 then
          if k.val < 158 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 0, 1, 0], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 0, 1, 1], 116)
        else
          if k.val < 160 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 0, 0], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 0, 1], 139)
      else
        if k.val < 163 then
          if k.val < 162 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 0, 0, 0], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 0, 0, 1, 0, 0], 112)
        else
          if k.val < 164 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 0, 0, 1, 0, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 0, 0, 1, 1], 139)
  else
    if k.val < 172 then
      if k.val < 168 then
        if k.val < 166 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 0, 0, 1, 1, 0, 1, 0], 139)
        else
          if k.val < 167 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 0, 1, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 1, 0, 0], 119)
      else
        if k.val < 170 then
          if k.val < 169 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 1, 0, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 1, 1, 0], 112)
        else
          if k.val < 171 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 0, 1, 1, 1, 1, 1], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 0], 143)
    else
      if k.val < 176 then
        if k.val < 174 then
          if k.val < 173 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 1, 0], 145)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 1, 1, 0, 0], 119)
        else
          if k.val < 175 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 1, 1, 0, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 1, 1, 1, 0], 114)
      else
        if k.val < 178 then
          if k.val < 177 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 0, 1, 1, 1, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 1, 0, 0], 204)
        else
          if k.val < 179 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 1, 0, 1], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 0, 1, 1, 0], 112)

def leaf391_6 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 195 then
    if k.val < 187 then
      if k.val < 183 then
        if k.val < 181 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 0, 1, 0, 1, 1, 1], 114)
        else
          if k.val < 182 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 0, 0], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 0, 1, 0, 0], 112)
      else
        if k.val < 185 then
          if k.val < 184 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 0, 1, 0, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 0, 1, 1], 139)
        else
          if k.val < 186 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 0, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0], 204)
    else
      if k.val < 191 then
        if k.val < 189 then
          if k.val < 188 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 0, 1, 0], 112)
        else
          if k.val < 190 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 0, 1, 1], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 1, 0], 143)
      else
        if k.val < 193 then
          if k.val < 192 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 1, 1, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 0, 1, 1, 1], 116)
        else
          if k.val < 194 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 0, 1, 1], 143)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 0, 0], 114)
  else
    if k.val < 202 then
      if k.val < 198 then
        if k.val < 196 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 0, 1, 1, 1, 0, 0, 1], 116)
        else
          if k.val < 197 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 0], 143)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0], 204)
      else
        if k.val < 200 then
          if k.val < 199 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1], 119)
        else
          if k.val < 201 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1], 114)
    else
      if k.val < 206 then
        if k.val < 204 then
          if k.val < 203 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0], 143)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0], 112)
        else
          if k.val < 205 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0], 141)
      else
        if k.val < 208 then
          if k.val < 207 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1], 116)
        else
          if k.val < 209 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0], 204)

def leaf391_7 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 225 then
    if k.val < 217 then
      if k.val < 213 then
        if k.val < 211 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0], 204)
        else
          if k.val < 212 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0], 112)
      else
        if k.val < 215 then
          if k.val < 214 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1], 143)
        else
          if k.val < 216 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1], 112)
    else
      if k.val < 221 then
        if k.val < 219 then
          if k.val < 218 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1], 116)
        else
          if k.val < 220 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0], 141)
      else
        if k.val < 223 then
          if k.val < 222 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0], 204)
        else
          if k.val < 224 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0], 112)
  else
    if k.val < 232 then
      if k.val < 228 then
        if k.val < 226 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], 114)
        else
          if k.val < 227 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0], 114)
      else
        if k.val < 230 then
          if k.val < 229 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 1, 0], 204)
        else
          if k.val < 231 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 0, 1, 1, 1, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 1, 0], 116)
    else
      if k.val < 236 then
        if k.val < 234 then
          if k.val < 233 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 0, 1, 1, 1, 1, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 0], 204)
        else
          if k.val < 235 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 1, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 0, 1, 1], 119)
      else
        if k.val < 238 then
          if k.val < 237 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 0, 0], 134)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 0, 1, 0], 134)
        else
          if k.val < 239 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 0, 1, 1, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 0, 1, 1, 1], 141)

def leaf391_8 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 255 then
    if k.val < 247 then
      if k.val < 243 then
        if k.val < 241 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 0, 0, 1, 1, 0, 0], 134)
        else
          if k.val < 242 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 1, 0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 1, 0, 1, 1], 141)
      else
        if k.val < 245 then
          if k.val < 244 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 0, 1, 1, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 0, 0], 134)
        else
          if k.val < 246 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 0, 1, 1], 141)
    else
      if k.val < 251 then
        if k.val < 249 then
          if k.val < 248 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 0, 0], 134)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 0, 1, 0], 118)
        else
          if k.val < 250 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 0, 1, 1], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 0], 204)
      else
        if k.val < 253 then
          if k.val < 252 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 0, 1], 137)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 0, 1, 1, 1, 1], 139)
        else
          if k.val < 254 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 0], 133)
  else
    if k.val < 262 then
      if k.val < 258 then
        if k.val < 256 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 0, 1, 0], 143)
        else
          if k.val < 257 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 0, 1, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 0], 119)
      else
        if k.val < 260 then
          if k.val < 259 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 0, 1], 80)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 0], 78)
        else
          if k.val < 261 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 0], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 0, 1], 112)
    else
      if k.val < 266 then
        if k.val < 264 then
          if k.val < 263 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 202)
        else
          if k.val < 265 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 168)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 180)
      else
        if k.val < 268 then
          if k.val < 267 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 92)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0], 119)
        else
          if k.val < 269 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1], 80)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0], 112)

def leaf391_9 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 285 then
    if k.val < 277 then
      if k.val < 273 then
        if k.val < 271 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], 116)
        else
          if k.val < 272 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0], 119)
      else
        if k.val < 275 then
          if k.val < 274 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0], 114)
        else
          if k.val < 276 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], 116)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0], 139)
    else
      if k.val < 281 then
        if k.val < 279 then
          if k.val < 278 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0], 114)
        else
          if k.val < 280 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1,
              0, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1,
              0, 1], 116)
      else
        if k.val < 283 then
          if k.val < 282 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1,
              1], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0], 139)
        else
          if k.val < 284 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0], 119)
  else
    if k.val < 292 then
      if k.val < 288 then
        if k.val < 286 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1], 112)
        else
          if k.val < 287 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0], 112)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1], 114)
      else
        if k.val < 290 then
          if k.val < 289 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0], 139)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1], 145)
        else
          if k.val < 291 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0], 114)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0], 204)
    else
      if k.val < 296 then
        if k.val < 294 then
          if k.val < 293 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1], 133)
        else
          if k.val < 295 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0], 133)
      else
        if k.val < 298 then
          if k.val < 297 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 118)
        else
          if k.val < 299 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 118)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 133)

def leaf391_10 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 315 then
    if k.val < 307 then
      if k.val < 303 then
        if k.val < 301 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], 141)
        else
          if k.val < 302 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 134)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0], 134)
      else
        if k.val < 305 then
          if k.val < 304 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 141)
        else
          if k.val < 306 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 133)
    else
      if k.val < 311 then
        if k.val < 309 then
          if k.val < 308 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], 134)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], 141)
        else
          if k.val < 310 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1], 118)
      else
        if k.val < 313 then
          if k.val < 312 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0,
              0], 143)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0,
              1], 204)
        else
          if k.val < 314 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1,
              0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1,
              1], 118)
  else
    if k.val < 322 then
      if k.val < 318 then
        if k.val < 316 then
          ([
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
            0, 0], 143)
        else
          if k.val < 317 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              0, 1, 0], 133)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              0, 1, 1], 134)
      else
        if k.val < 320 then
          if k.val < 319 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              1, 0], 141)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              1, 1, 0, 0], 204)
        else
          if k.val < 321 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              1, 1, 0, 1], 137)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0,
              1, 1, 1], 139)
    else
      if k.val < 326 then
        if k.val < 324 then
          if k.val < 323 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1,
              0], 137)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1,
              1], 145)
        else
          if k.val < 325 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0], 204)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1], 139)
      else
        if k.val < 328 then
          if k.val < 327 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0], 137)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], 145)
        else
          if k.val < 329 then
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 119)
          else
            ([
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98)

def leaf391 (k : Fin 330) : List (Fin 2) × Fin 391 :=
  if k.val < 150 then
    if k.val < 60 then
      if k.val < 30 then
        leaf391_0 k
      else
        leaf391_1 k
    else
      if k.val < 90 then
        leaf391_2 k
      else
        if k.val < 120 then
          leaf391_3 k
        else
          leaf391_4 k
  else
    if k.val < 240 then
      if k.val < 180 then
        leaf391_5 k
      else
        if k.val < 210 then
          leaf391_6 k
        else
          leaf391_7 k
    else
      if k.val < 270 then
        leaf391_8 k
      else
        if k.val < 300 then
          leaf391_9 k
        else
          leaf391_10 k


/-- Walk `zf393` along a bit-prefix without hitting a leaf/halt/jump. -/
def walkPrefix393 : Fin 393 → List (Fin 2) → Option (Fin 393)
  | q, [] => some q
  | q, b :: bs =>
    match zf393Trans q b with
    | some (w, .right, q') =>
      if w == b && !isLeafState q' then walkPrefix393 q' bs else none
    | _ => none

def walkPrefix391 : Fin 391 → List (Fin 2) → Option (Fin 391)
  | q, [] => some q
  | q, b :: bs =>
    match zf391Trans q b with
    | some (w, .right, q') =>
      if w == b && !isLeafState391 q' then walkPrefix391 q' bs else none
    | _ => none

theorem walkTape_of_walkPrefix393 (q q' : Fin 393) (p walked rest : List (Fin 2))
    (hp : walkPrefix393 q p = some q') :
    walkTape q walked (p ++ rest) = walkTape q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil =>
    simp only [walkPrefix393, Option.some.injEq] at hp; subst hp; simp
  | cons b bs ih =>
    simp only [walkPrefix393] at hp
    rcases htr : zf393Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        by_cases hcond : ((w == b) && !isLeafState q₁) = true
        · simp only [hcond, ↓reduceIte] at hp
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
          obtain ⟨hw, hnl⟩ := hcond; subst hw
          simp only [List.cons_append, walkTape, htr, BEq.rfl, ↓reduceIte, hnl, Bool.false_eq_true]
          rw [ih q₁ (walked ++ [w]) hp, List.append_assoc]; rfl
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp

theorem walkTape391_of_walkPrefix391 (q q' : Fin 391) (p walked rest : List (Fin 2))
    (hp : walkPrefix391 q p = some q') :
    walkTape391 q walked (p ++ rest) = walkTape391 q' (walked ++ p) rest := by
  induction p generalizing q walked with
  | nil =>
    simp only [walkPrefix391, Option.some.injEq] at hp; subst hp; simp
  | cons b bs ih =>
    simp only [walkPrefix391] at hp
    rcases htr : zf391Trans q b with _ | ⟨w, d, q₁⟩
    · rw [htr] at hp; cases hp
    · rw [htr] at hp
      cases d with
      | left => cases hp
      | right =>
        by_cases hcond : ((w == b) && !isLeafState391 q₁) = true
        · simp only [hcond, ↓reduceIte] at hp
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
          obtain ⟨hw, hnl⟩ := hcond; subst hw
          simp only [List.cons_append, walkTape391, htr, BEq.rfl, ↓reduceIte, hnl, Bool.false_eq_true]
          rw [ih q₁ (walked ++ [w]) hp, List.append_assoc]; rfl
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp

/-- Check that `pre` is a zero-trimmed prefix of `full` (i.e. `full = pre ++ 0^m`). -/
def isZeroTrimPrefix (pre full : List (Fin 2)) : Bool :=
  pre.length ≤ full.length && (pre ++ List.replicate (full.length - pre.length) 0 == full)

theorem isZeroTrimPrefix_spec {pre full : List (Fin 2)} (h : isZeroTrimPrefix pre full = true) :
    ∃ m, pre ++ List.replicate m 0 = full := by
  unfold isZeroTrimPrefix at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨full.length - pre.length, h.2⟩

/-- Check 0-only path from terminal state `q` terminates in `zfuel` steps and matches `zf391`. -/
def termZeroOk : ℕ → Fin 393 → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | zfuel + 1, q, zeros, ones =>
    match zf393Trans q 0, zf391Trans (iota391 q) 0 with
    | none, none => true
    | some (w, .left, q'), some (w1, .left, q1') =>
      w == 0 && w1 == 0 && q1' == iota391 q' &&
      ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ zeros) ||
       (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ ones))
    | some (w, .right, q'), some (w1, .right, q1') =>
      w == 0 && w1 == 0 && q1' == iota391 q' &&
      if isLeafState q' then
        isLeafState391 q1' && (isLeafInc q' == isLeafInc391 q1') &&
        (leafReg q' == leafReg391 q1') && (isLeafInc q' || (1 ≤ zeros + 1))
      else
        (!isLeafState391 q1') && termZeroOk zfuel q' (zeros + 1) ones
    | _, _ => false

/-- Check that a terminal state `q` of `zf393` matches `zf391` via `iota391`, has 0-only depth ≤ 7
at every reachable node, terminates in `fuel` steps, and satisfies the `decnz`/`break`/`continue` bounds. -/
def termMatchOk : ℕ → Fin 393 → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, q, zeros, ones =>
    let chk (b : Fin 2) : Bool :=
      match zf393Trans q b, zf391Trans (iota391 q) b with
      | none, none => true
      | some (w, .left, q'), some (w1, .left, q1') =>
        w == 0 && w1 == 0 && q1' == iota391 q' &&
        ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ zeros) ||
         (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ ones))
      | some (w, .right, q'), some (w1, .right, q1') =>
        w == b && w1 == b && q1' == iota391 q' &&
        let nz := if w == 0 then zeros + 1 else zeros
        let no := if w == 1 then ones + 1 else ones
        if isLeafState q' then
          isLeafState391 q1' && (isLeafInc q' == isLeafInc391 q1') &&
          (leafReg q' == leafReg391 q1') && (isLeafInc q' || (1 ≤ nz))
        else
          (!isLeafState391 q1') && termMatchOk fuel q' nz no
      | _, _ => false
    termZeroOk 7 q zeros ones && chk 0 && chk 1

def checkLeaf330 (k : Fin 330) : Bool :=
  let (p3, op3) := leaf393 k
  let (p1, op1) := leaf391 k
  let t3 := (popContinueRev 0 p3.reverse).reverse
  let t1 := (popContinueRev 0 p1.reverse).reverse
  let mt3 := p3.length - t3.length
  let mt1 := p1.length - t1.length
  (op1 == iota391 op3) &&
  (walkPrefix393 99 p3 == some op3) &&
  (walkPrefix391 390 p1 == some op1) &&
  termMatchOk 15 op3 0 0 &&
  (mt3 ≤ 10) && (mt1 ≤ 60) &&
  termZeroOk (min (10 - mt3) (60 - mt1)) op3 0 0 &&
  if h : k.val < 329 then
    let kn : Fin 330 := ⟨k.val + 1, by omega⟩
    let r3 := retStack p3
    let r1 := retStack p1
    let mr3 := (leaf393 kn).1.length - r3.length
    let mr1 := (leaf391 kn).1.length - r1.length
    isZeroTrimPrefix r3 (leaf393 kn).1 &&
    isZeroTrimPrefix r1 (leaf391 kn).1 &&
    (mr3 ≤ 10) && (mr1 ≤ 60) &&
    termZeroOk (min (10 - mr3) (60 - mr1)) (leaf393 kn).2 0 0
  else
    (p3.count 0 == 0) && (p1.count 0 == 0)

def allBelow330 (p : Fin 330 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 330 then p ⟨n, h⟩ else true) && allBelow330 p n

theorem of_allBelow330 {p : Fin 330 → Bool} (h : allBelow330 p 330 = true) (k : Fin 330) :
    p k = true := by
  have aux : ∀ m, allBelow330 p m = true → ∀ j : Fin 330, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow330, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 330 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 330 h k k.isLt

set_option maxHeartbeats 0 in
-- Exhaustive kernel verification over all 330 `main()` leaves and their 36 terminal sub-DAGs.
theorem checkLeaf330_all : allBelow330 checkLeaf330 330 = true := by
  rfl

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

/-- Lockstep relation between `zf393` stacks and `zf391` stacks. -/
def IpRel (ip3 ip1 : List (Fin 2)) : Prop :=
  ∃ k : Fin 330,
    (∃ sub : List (Fin 2), ip3 = (leaf393 k).1 ++ sub ∧ ip1 = (leaf391 k).1 ++ sub) ∨
    (∃ m3 m1 : ℕ,
      ip3 ++ List.replicate m3 0 = (leaf393 k).1 ∧
      ip1 ++ List.replicate m1 0 = (leaf391 k).1 ∧
      m3 ≤ 10 ∧ m1 ≤ 60 ∧
      termZeroOk (min (10 - m3) (60 - m1)) (leaf393 k).2 0 0 = true)

theorem ipRel_init : IpRel [] [] := by
  refine ⟨0, Or.inr ⟨(leaf393 0).1.length, (leaf391 0).1.length, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide

theorem ipRel_of_retStack (k : Fin 330) :
    IpRel (retStack (leaf393 k).1) (retStack (leaf391 k).1) := by
  have hchk := of_allBelow330 checkLeaf330_all k
  unfold checkLeaf330 at hchk
  simp only [Bool.and_eq_true] at hchk
  by_cases hlt : k.val < 329
  · simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨_, ⟨⟨⟨⟨hp3, hp1⟩, hm3⟩, hm1⟩, htz⟩⟩ := hchk
    obtain ⟨m3, hm3_eq⟩ := isZeroTrimPrefix_spec hp3
    obtain ⟨m1, hm1_eq⟩ := isZeroTrimPrefix_spec hp1
    have hlen3 : m3 = (leaf393 ⟨k.val + 1, by omega⟩).1.length - (retStack (leaf393 k).1).length := by
      have := congrArg List.length hm3_eq; simp at this; omega
    have hlen1 : m1 = (leaf391 ⟨k.val + 1, by omega⟩).1.length - (retStack (leaf391 k).1).length := by
      have := congrArg List.length hm1_eq; simp at this; omega
    subst hlen3; subst hlen1
    exact ⟨⟨k.val + 1, by omega⟩, Or.inr ⟨_, _, hm3_eq, hm1_eq, hm3, hm1, htz⟩⟩
  · simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    have h0_3 : retStack (leaf393 k).1 = [] := by
      unfold retStack
      have hcnt : (leaf393 k).1.reverse.count 0 = 0 := by rw [List.count_reverse]; exact hchk.2.1
      have hpop : popBreakRev 0 (leaf393 k).1.reverse = [] :=
        (popBreakRev_overflow 0 (leaf393 k).1.reverse (by omega)).1
      rw [hpop]; rfl
    have h0_1 : retStack (leaf391 k).1 = [] := by
      unfold retStack
      have hcnt : (leaf391 k).1.reverse.count 0 = 0 := by rw [List.count_reverse]; exact hchk.2.2
      have hpop : popBreakRev 0 (leaf391 k).1.reverse = [] :=
        (popBreakRev_overflow 0 (leaf391 k).1.reverse (by omega)).1
      rw [hpop]; rfl
    rw [h0_3, h0_1]
    exact ipRel_init

theorem ipRel_of_trim0 (k : Fin 330) :
    IpRel (popContinueRev 0 (leaf393 k).1.reverse).reverse
          (popContinueRev 0 (leaf391 k).1.reverse).reverse := by
  have hchk := of_allBelow330 checkLeaf330_all k
  unfold checkLeaf330 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hm3⟩, hm1⟩, htz⟩ := hchk.1
  have hp3 : (popContinueRev 0 (leaf393 k).1.reverse).reverse ++
      List.replicate
        ((leaf393 k).1.length - (popContinueRev 0 (leaf393 k).1.reverse).reverse.length) 0 =
      (leaf393 k).1 := by
    have h := popContinueRev_zero_pad (leaf393 k).1.reverse
    rw [List.reverse_reverse] at h
    have hlen : (leaf393 k).1.reverse.length - (popContinueRev 0 (leaf393 k).1.reverse).length =
        (leaf393 k).1.length - (popContinueRev 0 (leaf393 k).1.reverse).reverse.length := by simp
    rw [hlen] at h
    exact h.symm
  have hp1 : (popContinueRev 0 (leaf391 k).1.reverse).reverse ++
      List.replicate
        ((leaf391 k).1.length - (popContinueRev 0 (leaf391 k).1.reverse).reverse.length) 0 =
      (leaf391 k).1 := by
    have h := popContinueRev_zero_pad (leaf391 k).1.reverse
    rw [List.reverse_reverse] at h
    have hlen : (leaf391 k).1.reverse.length - (popContinueRev 0 (leaf391 k).1.reverse).length =
        (leaf391 k).1.length - (popContinueRev 0 (leaf391 k).1.reverse).reverse.length := by simp
    rw [hlen] at h
    exact h.symm
  exact ⟨k, Or.inr ⟨_, _, hp3, hp1, hm3, hm1, htz⟩⟩

def TermWalkMatch (p3 p1 : List (Fin 2)) (r3 : TreeOutcome) (r1 : WalkRes391) : Prop :=
  match r3, r1 with
  | .halt _ _ _, .halt _ _ _ => True
  | .jumpLeft q3 w3 _, .jumpLeft q1 w1 _ =>
    q1 = iota391 q3 ∧
    ∃ ws, w3 = p3 ++ ws ∧ w1 = p1 ++ ws ∧
      ((61 ≤ q3.val ∧ q3.val ≤ 63 ∧ q3.val - 61 ≤ ws.count 0) ∨
       (64 ≤ q3.val ∧ q3.val ≤ 68 ∧ q3.val - 64 ≤ ws.count 1))
  | .regLeaf q3 w3 _, .regLeaf q1 w1 _ =>
    isLeafInc q3 = isLeafInc391 q1 ∧ leafReg q3 = leafReg391 q1 ∧
    ∃ ws, w3 = p3 ++ ws ∧ w1 = p1 ++ ws ∧ (isLeafInc q3 = true ∨ 1 ≤ ws.count 0)
  | _, _ => False

theorem termZeroOk_step (zfuel : ℕ) (q : Fin 393) (p3 p1 wsub : List (Fin 2)) (m3 m1 : ℕ)
    (hm : termZeroOk zfuel q (wsub.count 0) (wsub.count 1) = true)
    (hm3 : zfuel ≤ m3) (hm1 : zfuel ≤ m1) :
    TermWalkMatch p3 p1
      (walkTape q (p3 ++ wsub) (List.replicate m3 0))
      (walkTape391 (iota391 q) (p1 ++ wsub) (List.replicate m1 0)) := by
  induction zfuel generalizing q wsub m3 m1 with
  | zero => simp [termZeroOk] at hm
  | succ zfuel ih =>
    cases m3 with
    | zero => exfalso; omega
    | succ m3' =>
      cases m1 with
      | zero => exfalso; omega
      | succ m1' =>
        simp only [termZeroOk] at hm
        simp only [TermWalkMatch, List.replicate_succ, walkTape, walkTape391]
        rcases htr3 : zf393Trans q 0 with _ | ⟨w3, d3, q3'⟩ <;>
        rcases htr1 : zf391Trans (iota391 q) 0 with _ | ⟨w1, d1, q1'⟩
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
              obtain ⟨hnl1, htz'⟩ := hrest
              simp only [hnl1, Bool.false_eq_true, ↓reduceIte]
              rw [← hz', ← ho'] at htz'
              have hih := ih q3' (wsub ++ [0]) m3' m1' htz' (by omega) (by omega)
              simpa only [TermWalkMatch, List.append_assoc] using hih

theorem termMatchOk_sub (fuel : ℕ) (q : Fin 393) (p3 p1 wsub sub : List (Fin 2)) (m3 m1 : ℕ)
    (hm : termMatchOk fuel q (wsub.count 0) (wsub.count 1) = true)
    (hm3 : 7 ≤ m3) (hm1 : 7 ≤ m1) :
    TermWalkMatch p3 p1
      (walkTape q (p3 ++ wsub) (sub ++ List.replicate m3 0))
      (walkTape391 (iota391 q) (p1 ++ wsub) (sub ++ List.replicate m1 0)) := by
  induction fuel generalizing q wsub sub with
  | zero => simp [termMatchOk] at hm
  | succ fuel ih =>
    simp only [termMatchOk, Bool.and_eq_true] at hm
    obtain ⟨⟨htz, hb0⟩, hb1⟩ := hm
    cases sub with
    | nil =>
      simp only [List.nil_append]
      exact termZeroOk_step 7 q p3 p1 wsub m3 m1 htz hm3 hm1
    | cons b sub' =>
      have hb : (match zf393Trans q b, zf391Trans (iota391 q) b with
        | none, none => true
        | some (w, .left, q'), some (w1, .left, q1') =>
          w == 0 && w1 == 0 && q1' == iota391 q' &&
          ((61 ≤ q'.val && q'.val ≤ 63 && q'.val - 61 ≤ wsub.count 0) ||
           (64 ≤ q'.val && q'.val ≤ 68 && q'.val - 64 ≤ wsub.count 1))
        | some (w, .right, q'), some (w1, .right, q1') =>
          w == b && w1 == b && q1' == iota391 q' &&
          let nz := if w == 0 then wsub.count 0 + 1 else wsub.count 0
          let no := if w == 1 then wsub.count 1 + 1 else wsub.count 1
          if isLeafState q' then
            isLeafState391 q1' && (isLeafInc q' == isLeafInc391 q1') &&
            (leafReg q' == leafReg391 q1') && (isLeafInc q' || (1 ≤ nz))
          else
            (!isLeafState391 q1') && termMatchOk fuel q' nz no
        | _, _ => false) = true := by
        rcases fin2_cases b with rfl | rfl
        · exact hb0
        · exact hb1
      simp only [TermWalkMatch, List.cons_append, walkTape, walkTape391]
      rcases htr3 : zf393Trans q b with _ | ⟨w3, d3, q3'⟩ <;>
      rcases htr1 : zf391Trans (iota391 q) b with _ | ⟨w1, d1, q1'⟩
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
            obtain ⟨hnl1, htm'⟩ := hrest
            simp only [hnl1, Bool.false_eq_true, ↓reduceIte]
            rw [← hz', ← ho'] at htm'
            have hih := ih q3' (wsub ++ [b]) sub' htm'
            simpa only [TermWalkMatch, List.append_assoc] using hih

theorem ipRel_popBreak (k : Fin 330) (j : ℕ) (ws : List (Fin 2)) (hj : j ≤ ws.count 0) :
    IpRel (popBreakRev j ((leaf393 k).1 ++ ws).reverse).reverse
          (popBreakRev j ((leaf391 k).1 ++ ws).reverse).reverse := by
  rw [List.reverse_append, List.reverse_append]
  have hcnt : ws.reverse.count 0 = ws.count 0 := List.count_reverse
  by_cases hgt : j + 1 ≤ ws.count 0
  · rw [popBreakRev_append_gt j ws.reverse (leaf393 k).1.reverse (by omega),
        popBreakRev_append_gt j ws.reverse (leaf391 k).1.reverse (by omega),
        List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
    exact ⟨k, Or.inl ⟨(popBreakRev j ws.reverse).reverse, rfl, rfl⟩⟩
  · have heq : ws.reverse.count 0 = j := by omega
    rw [popBreakRev_append_eq j ws.reverse (leaf393 k).1.reverse heq,
        popBreakRev_append_eq j ws.reverse (leaf391 k).1.reverse heq]
    exact ipRel_of_retStack k

theorem ipRel_popContinue (k : Fin 330) (j : ℕ) (ws : List (Fin 2)) (hj : j ≤ ws.count 1) :
    IpRel (popContinueRev j ((leaf393 k).1 ++ ws).reverse).reverse
          (popContinueRev j ((leaf391 k).1 ++ ws).reverse).reverse := by
  rw [List.reverse_append, List.reverse_append]
  have hcnt : ws.reverse.count 1 = ws.count 1 := List.count_reverse
  by_cases hgt : j + 1 ≤ ws.count 1
  · rw [popContinueRev_append_gt j ws.reverse (leaf393 k).1.reverse (by omega),
        popContinueRev_append_gt j ws.reverse (leaf391 k).1.reverse (by omega),
        List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
    exact ⟨k, Or.inl ⟨(popContinueRev j ws.reverse).reverse, rfl, rfl⟩⟩
  · have heq : ws.reverse.count 1 = j := by omega
    rw [popContinueRev_append_eq j ws.reverse (leaf393 k).1.reverse heq,
        popContinueRev_append_eq j ws.reverse (leaf391 k).1.reverse heq]
    exact ipRel_of_trim0 k

theorem zf393_zf391_lockstep {c3 c1 : Zf393RegCfg}
    (hrel : IpRel c3.ip c1.ip) (hregs : c3.regs = c1.regs) :
    match zf393RegStep c3, zf391RegStep c1 with
    | none, none => True
    | some c3', some c1' => IpRel c3'.ip c1'.ip ∧ c3'.regs = c1'.regs
    | _, _ => False := by
  obtain ⟨k, hcase⟩ := hrel
  have hchk := of_allBelow330 checkLeaf330_all k
  unfold checkLeaf330 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hop1, hwp3⟩, hwp1⟩, htm⟩, _⟩, _⟩, _⟩ := hchk.1
  have hmatch : TermWalkMatch (leaf393 k).1 (leaf391 k).1
      (walkTape 99 [] (c3.ip ++ List.replicate 10 0))
      (walkTape391 390 [] (c1.ip ++ List.replicate 60 0)) := by
    rcases hcase with ⟨sub, hip3, hip1⟩ | ⟨m3, m1, hip3, hip1, hm3, hm1, htz⟩
    · rw [hip3, hip1, List.append_assoc, List.append_assoc,
          walkTape_of_walkPrefix393 99 (leaf393 k).2 (leaf393 k).1 [] _ hwp3,
          walkTape391_of_walkPrefix391 390 (leaf391 k).2 (leaf391 k).1 [] _ hwp1,
          List.nil_append, List.nil_append, hop1]
      simpa using termMatchOk_sub 15 (leaf393 k).2 (leaf393 k).1 (leaf391 k).1 [] sub 10 60
        htm (by decide) (by decide)
    · have hpad3 : c3.ip ++ List.replicate 10 0 =
          (leaf393 k).1 ++ List.replicate (10 - m3) 0 := by
        rw [← hip3, List.append_assoc, ← List.replicate_add]
        congr 2; omega
      have hpad1 : c1.ip ++ List.replicate 60 0 =
          (leaf391 k).1 ++ List.replicate (60 - m1) 0 := by
        rw [← hip1, List.append_assoc, ← List.replicate_add]
        congr 2; omega
      rw [hpad3, hpad1,
          walkTape_of_walkPrefix393 99 (leaf393 k).2 (leaf393 k).1 [] _ hwp3,
          walkTape391_of_walkPrefix391 390 (leaf391 k).2 (leaf391 k).1 [] _ hwp1,
          List.nil_append, List.nil_append, hop1]
      simpa using termZeroOk_step (min (10 - m3) (60 - m1)) (leaf393 k).2
        (leaf393 k).1 (leaf391 k).1 [] (10 - m3) (60 - m1) htz
        (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  unfold zf393RegStep zf391RegStep
  rcases h3 : walkTape 99 [] (c3.ip ++ List.replicate 10 0) with
    ⟨q3, w3, r3⟩ | ⟨q3, w3, r3⟩ | ⟨q3, w3, r3⟩ | _ <;>
  rcases h1 : walkTape391 390 [] (c1.ip ++ List.replicate 60 0) with
    ⟨q1, w1, r1⟩ | ⟨q1, w1, r1⟩ | ⟨q1, w1, r1⟩ | _ <;>
  rw [h3, h1] at hmatch <;>
  simp only [TermWalkMatch] at hmatch
  · trivial
  · obtain ⟨rfl, ws, rfl, rfl, hq⟩ := hmatch
    rcases hq with ⟨h61, h63, hcnt⟩ | ⟨h64, h68, hcnt⟩
    · have hq3 : q3.val = 61 ∨ q3.val = 62 ∨ q3.val = 63 := by omega
      rcases hq3 with hv | hv | hv
      · have hv1 : (iota391 q3).val = 60 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k 0 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 61 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k 1 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 62 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popBreak k 2 ws (by omega), hregs⟩
    · have hq3 : q3.val = 64 ∨ q3.val = 65 ∨ q3.val = 66 ∨ q3.val = 67 ∨ q3.val = 68 := by omega
      rcases hq3 with hv | hv | hv | hv | hv
      · have hv1 : (iota391 q3).val = 63 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k 0 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 64 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k 1 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 65 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k 2 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 66 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k 3 ws (by omega), hregs⟩
      · have hv1 : (iota391 q3).val = 67 := by simp only [iota391]; split_ifs <;> simp <;> omega
        simp only [hv, hv1]; exact ⟨ipRel_popContinue k 4 ws (by omega), hregs⟩
  · obtain ⟨hinc, hreg, ws, rfl, rfl, hnz⟩ := hmatch
    dsimp only
    rw [← hinc, ← hreg, ← hregs]
    by_cases hi : isLeafInc q3 = true
    · simp only [hi, ↓reduceIte]
      exact ⟨ipRel_popBreak k 0 ws (Nat.zero_le _), trivial⟩
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      have hcnt : 1 ≤ ws.count 0 := by
        rcases hnz with h | h
        · exact False.elim (hi h)
        · exact h
      by_cases hv : c3.regs.getD (leafReg q3).val 0 = 0
      · simp only [hv, BEq.rfl, ↓reduceIte]
        exact ⟨ipRel_popBreak k 1 ws hcnt, trivial⟩
      · have hv' : (c3.regs.getD (leafReg q3).val 0 == 0) = false := beq_false_of_ne hv
        simp only [hv, hv', Bool.false_eq_true, ↓reduceIte]
        exact ⟨ipRel_popBreak k 0 ws (Nat.zero_le _), trivial⟩

theorem zf393_zf391_nSteps (n : ℕ) (c3 c1 : Zf393RegCfg)
    (hrel : IpRel c3.ip c1.ip) (hregs : c3.regs = c1.regs) :
    match zf393RegNSteps n c3, zf391RegNSteps n c1 with
    | none, none => True
    | some c3', some c1' => IpRel c3'.ip c1'.ip ∧ c3'.regs = c1'.regs
    | _, _ => False := by
  induction n generalizing c3 c1 with
  | zero => exact ⟨hrel, hregs⟩
  | succ n ih =>
    have hst := zf393_zf391_lockstep hrel hregs
    simp only [zf393RegNSteps, zf391RegNSteps]
    rcases hs3 : zf393RegStep c3 with _ | c3' <;>
    rcases hs1 : zf391RegStep c1 with _ | c1' <;>
    rw [hs3, hs1] at hst
    · trivial
    · exact False.elim hst
    · exact False.elim hst
    · exact ih c3' c1' hst.1 hst.2

theorem zf391RegHalts_iff_zf393RegHalts : Zf391RegHalts ↔ Zf393RegHalts := by
  constructor
  · rintro ⟨n, c1, hn1, hnone1⟩
    have hn := zf393_zf391_nSteps n zf393RegInit zf393RegInit ipRel_init rfl
    rw [hn1] at hn
    rcases hn3 : zf393RegNSteps n zf393RegInit with _ | c3
    · rw [hn3] at hn; exact False.elim hn
    · rw [hn3] at hn
      have hst := zf393_zf391_lockstep hn.1 hn.2
      rw [hnone1] at hst
      rcases hs3 : zf393RegStep c3 with _ | c3'
      · exact ⟨n, c3, hn3, hs3⟩
      · rw [hs3] at hst; exact False.elim hst
  · rintro ⟨n, c3, hn3, hnone3⟩
    have hn := zf393_zf391_nSteps n zf393RegInit zf393RegInit ipRel_init rfl
    rw [hn3] at hn
    rcases hn1 : zf391RegNSteps n zf393RegInit with _ | c1
    · rw [hn1] at hn; exact False.elim hn
    · rw [hn1] at hn
      have hst := zf393_zf391_lockstep hn.1 hn.2
      rw [hnone3] at hst
      rcases hs1 : zf391RegStep c1 with _ | c1'
      · exact ⟨n, c1, hn1, hs1⟩
      · rw [hs1] at hst; exact False.elim hst

/-- Master theorem: `zf391` started at `main().0` (`State 390`) on any canonical root tape
`rootTape pre 20` (`pre ≠ []`) halts iff `Zf393RegHalts` halts. -/
theorem zf391_halts_from_root20_iff_zf393RegHalts (pre : List ℕ) [Fact (pre ≠ [])] :
    (eval (step zf391) ⟨390, ZfRootEntry.rootTape pre 20⟩).Dom ↔ Zf393RegHalts := by
  have hcfg : (⟨390, ZfRootEntry.rootTape pre 20⟩ : Cfg 391 2) =
      @rootCfg391 pre 20 [] (List.replicate 11 0) := rfl
  rw [hcfg, zf391_halts_from_root20_iff_zf391RegHalts (pre := pre), zf391RegHalts_iff_zf393RegHalts]

end ConjectureMachines.Zf391
