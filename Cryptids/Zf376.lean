/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf391
public import Cryptids.Zf379

/-!
# Zf376

376-state Turing machine halting-equivalent to the 379-state ZF consistency machine `zf_379`
(and hence to `zf_380`, Andrew Wade's 393-state machine `zf_393`, and ZF inconsistency).

## Mechanism

`zf_376` is obtained from `zf_393` via the 391-state intermediate machine `Zf391.zf391` in four
layers:
1. Associative SLP DAG compression of `main()` (`185 -> 184` states) preserving the exact 330-leaf
   flattening and reducing maximum consecutive zeros along walked paths from 9 to 8 (`Zf391`).
2. Eliminating `4.dispatch.9`, redirecting `(4.dispatch.8, 0)` directly to `5.root` (`Zf391`).
3. Replacing `zf_393`'s 9 bootstrap/continue states (`0..4`, `65..68`) with a 6-state bootstrap
   (`0..5`) that reaches `main().0` (`State 375`) at step `2,291` on `rootTape prefix17 20`.
4. Applying 14 local tape-bounce state merges (all 13 post-boot bounce merges of `zf_380` plus a
   new 3-step `LR` bounce merge combining the compressed SLP node `(wal, wal)` with `wex().1`),
   verified via an exact 3,376-window `(3, 1)` sliding-window bisimulation (`Respects`).
-/

@[expose] public section

namespace ConjectureMachines.Zf376

open Turing (Dir)
open StateTransition Machines
open Zf380 (nSteps nSteps_eval_dom cfgOfFast stepFast runFast nSteps_of_runFast
  init_eq_cfgOfFast default_cons_zero)
open Zf393 (bitOfBool LB01)
open ZfRootEntry (rootTape rootTape_eq)
open Zf379 (prefix17 bootR2293 append_replicate_zero_default listGetD_eq_getElem_of_lt)
open Zf391 (zf391 zf391Trans zf391_halts_from_root20_iff_zf393RegHalts)

/-- 379-state ZF consistency reference machine (`zf_379`). -/
abbrev reference : BundledMachine 2 := Machines.zf379.bundle

/-- 376-state ZF consistency candidate machine (`zf_376`). -/
abbrev candidate : BundledMachine 2 := Machines.zf376.bundle

/-- Unbundled 379-state reference machine. -/
abbrev refM : Machine 379 2 := Machines.zf379

/-- Unbundled 376-state candidate machine. -/
abbrev candM : Machine 376 2 := Machines.zf376

theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

set_option maxRecDepth 200000

/-! ## 1. Fast Transition Lookup for `zf_376` -/

def zf376Trans_0 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 8 then
    if q.val < 4 then
      if q.val < 2 then
        if q.val < 1 then
          if a == 0 then some (1, .right, 1) else some (1, .left, 2)
        else
          if a == 0 then some (1, .left, 3) else some (1, .right, 1)
      else
        if q.val < 3 then
          if a == 0 then some (1, .left, 0) else some (0, .right, 2)
        else
          if a == 0 then some (0, .left, 4) else some (0, .left, 3)
    else
      if q.val < 6 then
        if q.val < 5 then
          if a == 0 then some (0, .left, 5) else some (0, .left, 61)
        else
          if a == 0 then some (1, .right, 5) else some (1, .right, 2)
      else
        if q.val < 7 then
          if a == 0 then some (1, .right, 7) else some (1, .left, 11)
        else
          if a == 0 then some (0, .right, 7) else some (0, .right, 8)
  else
    if q.val < 12 then
      if q.val < 10 then
        if q.val < 9 then
          if a == 0 then some (1, .right, 9) else some (1, .right, 8)
        else
          if a == 0 then some (0, .right, 10) else some (0, .right, 8)
      else
        if q.val < 11 then
          if a == 0 then some (0, .left, 6) else some (1, .right, 10)
        else
          if a == 0 then some (0, .left, 27) else some (1, .right, 12)
    else
      if q.val < 14 then
        if q.val < 13 then
          if a == 0 then some (1, .right, 13) else some (0, .right, 12)
        else
          if a == 0 then some (0, .left, 18) else some (1, .right, 10)
      else
        if q.val < 15 then
          if a == 0 then some (1, .right, 15) else none
        else
          if a == 0 then some (0, .right, 15) else some (1, .right, 16)

def zf376Trans_1 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 24 then
    if q.val < 20 then
      if q.val < 18 then
        if q.val < 17 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 16)
        else
          if a == 0 then some (1, .left, 24) else some (1, .right, 16)
      else
        if q.val < 19 then
          if a == 0 then some (1, .right, 19) else some (0, .left, 24)
        else
          if a == 0 then some (0, .right, 19) else some (1, .right, 20)
    else
      if q.val < 22 then
        if q.val < 21 then
          if a == 0 then some (0, .right, 21) else some (1, .right, 20)
        else
          if a == 0 then some (0, .left, 22) else some (1, .right, 20)
      else
        if q.val < 23 then
          if a == 0 then some (1, .left, 23) else some (1, .right, 146)
        else
          if a == 0 then some (0, .right, 18) else some (1, .left, 23)
  else
    if q.val < 28 then
      if q.val < 26 then
        if q.val < 25 then
          if a == 0 then some (0, .left, 25) else some (1, .left, 24)
        else
          if a == 0 then some (0, .left, 26) else some (1, .left, 24)
      else
        if q.val < 27 then
          if a == 0 then some (0, .left, 26) else some (0, .left, 61)
        else
          if a == 0 then some (0, .left, 28) else some (1, .left, 27)
    else
      if q.val < 30 then
        if q.val < 29 then
          if a == 0 then some (0, .left, 29) else some (1, .left, 27)
        else
          if a == 0 then some (0, .left, 29) else some (0, .left, 62)
      else
        if q.val < 31 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 50)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 51)

def zf376Trans_2 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 40)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 41)
      else
        if q.val < 35 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 30)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 31)
    else
      if q.val < 38 then
        if q.val < 37 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 34)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 35)
      else
        if q.val < 39 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 36)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 37)
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 6)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 14)
      else
        if q.val < 43 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 38)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 39)
    else
      if q.val < 46 then
        if q.val < 45 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 43)
      else
        if q.val < 47 then
          if a == 0 then some (0, .left, 150) else some (1, .right, 44)
        else
          if a == 0 then some (0, .left, 152) else some (1, .right, 45)

def zf376Trans_3 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 33)
      else
        if q.val < 51 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 49)
    else
      if q.val < 54 then
        if q.val < 53 then
          if a == 0 then some (0, .left, 53) else some (1, .left, 64)
        else
          if a == 0 then some (0, .left, 54) else some (1, .left, 64)
      else
        if q.val < 55 then
          if a == 0 then some (0, .left, 55) else some (1, .left, 64)
        else
          if a == 0 then some (0, .left, 56) else some (1, .left, 64)
  else
    if q.val < 60 then
      if q.val < 58 then
        if q.val < 57 then
          if a == 0 then some (0, .left, 57) else some (1, .left, 64)
        else
          if a == 0 then some (0, .left, 58) else some (1, .left, 64)
      else
        if q.val < 59 then
          if a == 0 then some (0, .left, 59) else some (1, .left, 64)
        else
          if a == 0 then some (0, .right, 60) else some (1, .left, 64)
    else
      if q.val < 62 then
        if q.val < 61 then
          if a == 0 then some (0, .right, 60) else some (1, .right, 375)
        else
          if a == 0 then some (1, .left, 64) else some (0, .left, 61)
      else
        if q.val < 63 then
          if a == 0 then some (0, .left, 61) else some (0, .left, 62)
        else
          if a == 0 then some (0, .left, 62) else some (0, .left, 63)

def zf376Trans_4 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if a == 0 then some (0, .left, 52) else some (1, .left, 64)
        else
          if a == 0 then some (0, .right, 100) else some (1, .right, 66)
      else
        if q.val < 67 then
          if a == 0 then some (0, .right, 105) else some (1, .right, 181)
        else
          if a == 0 then some (0, .right, 68) else some (0, .left, 62)
    else
      if q.val < 70 then
        if q.val < 69 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 69)
        else
          if a == 0 then some (0, .right, 70) else some (1, .right, 73)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 71)
        else
          if a == 0 then some (0, .right, 72) else some (0, .left, 62)
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          if a == 0 then some (0, .right, 31) else some (1, .left, 170)
        else
          if a == 0 then some (0, .right, 74) else some (0, .left, 62)
      else
        if q.val < 75 then
          if a == 0 then some (0, .right, 31) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 67) else some (1, .right, 76)
    else
      if q.val < 78 then
        if q.val < 77 then
          if a == 0 then some (0, .left, 373) else some (1, .left, 155)
        else
          if a == 0 then some (0, .right, 67) else some (1, .right, 78)
      else
        if q.val < 79 then
          if a == 0 then some (0, .left, 372) else some (1, .left, 155)
        else
          if a == 0 then some (0, .right, 30) else some (1, .right, 80)

def zf376Trans_5 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 176)
        else
          if a == 0 then some (0, .right, 82) else some (1, .right, 86)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 44) else some (1, .right, 83)
        else
          if a == 0 then some (0, .right, 84) else some (1, .right, 85)
    else
      if q.val < 86 then
        if q.val < 85 then
          if a == 0 then some (0, .right, 46) else some (0, .left, 46)
        else
          if a == 0 then some (0, .right, 181) else some (0, .left, 63)
      else
        if q.val < 87 then
          if a == 0 then some (0, .right, 46) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 185) else some (0, .left, 62)
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          if a == 0 then some (0, .right, 81) else some (1, .right, 186)
        else
          if a == 0 then some (0, .right, 81) else some (1, .right, 90)
      else
        if q.val < 91 then
          if a == 0 then some (0, .right, 156) else some (1, .right, 169)
        else
          if a == 0 then some (0, .right, 92) else some (1, .right, 93)
    else
      if q.val < 94 then
        if q.val < 93 then
          if a == 0 then some (0, .right, 40) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 151) else some (1, .right, 94)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 167) else some (1, .right, 33)
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 96)

def zf376Trans_6 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          if a == 0 then some (0, .right, 97) else none
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 98)
      else
        if q.val < 99 then
          if a == 0 then some (0, .right, 99) else some (0, .left, 62)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 49)
    else
      if q.val < 102 then
        if q.val < 101 then
          if a == 0 then some (0, .right, 125) else some (1, .right, 184)
        else
          if a == 0 then some (0, .right, 187) else some (1, .right, 102)
      else
        if q.val < 103 then
          if a == 0 then some (0, .right, 50) else some (1, .right, 103)
        else
          if a == 0 then some (0, .right, 104) else some (0, .left, 147)
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 191)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 106)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 107)
        else
          if a == 0 then some (0, .right, 108) else some (0, .left, 147)
    else
      if q.val < 110 then
        if q.val < 109 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 190)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 110)
      else
        if q.val < 111 then
          if a == 0 then some (0, .right, 76) else some (1, .right, 169)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 112)

def zf376Trans_7 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          if a == 0 then some (0, .right, 78) else some (1, .right, 171)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 114)
      else
        if q.val < 115 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 101) else some (1, .right, 177)
    else
      if q.val < 118 then
        if q.val < 117 then
          if a == 0 then some (0, .right, 190) else some (1, .right, 117)
        else
          if a == 0 then some (0, .right, 126) else some (1, .right, 118)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 184) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 79) else some (1, .right, 163)
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          if a == 0 then some (0, .right, 44) else some (0, .left, 158)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 122)
      else
        if q.val < 123 then
          if a == 0 then some (0, .right, 120) else some (1, .right, 123)
        else
          if a == 0 then some (0, .right, 176) else some (0, .left, 103)
    else
      if q.val < 126 then
        if q.val < 125 then
          if a == 0 then some (0, .right, 40) else some (1, .right, 121)
        else
          if a == 0 then some (0, .right, 50) else some (1, .right, 121)
      else
        if q.val < 127 then
          if a == 0 then some (0, .right, 50) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 49) else some (1, .right, 128)

def zf376Trans_8 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          if a == 0 then some (0, .right, 120) else some (1, .right, 129)
        else
          if a == 0 then some (0, .right, 191) else some (0, .left, 103)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 115) else some (1, .right, 49)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 99)
    else
      if q.val < 134 then
        if q.val < 133 then
          if a == 0 then some (0, .right, 130) else some (1, .right, 99)
        else
          if a == 0 then some (0, .right, 194) else some (1, .right, 134)
      else
        if q.val < 135 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 65) else some (1, .right, 136)
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          if a == 0 then some (0, .right, 208) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 65) else some (1, .right, 138)
      else
        if q.val < 139 then
          if a == 0 then some (0, .right, 130) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 65) else some (1, .right, 140)
    else
      if q.val < 142 then
        if q.val < 141 then
          if a == 0 then some (0, .right, 115) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 194) else some (1, .right, 142)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 135) else some (1, .left, 233)
        else
          if a == 0 then some (0, .right, 45) else some (0, .left, 150)

def zf376Trans_9 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          if a == 0 then some (0, .right, 45) else some (1, .right, 143)
        else
          if a == 0 then some (0, .right, 146) else some (0, .left, 150)
      else
        if q.val < 147 then
          if a == 0 then some (0, .right, 49) else some (1, .left, 144)
        else
          if a == 0 then some (0, .right, 148) else some (0, .left, 150)
    else
      if q.val < 150 then
        if q.val < 149 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 47)
        else
          if a == 0 then some (0, .right, 47) else some (0, .left, 150)
      else
        if q.val < 151 then
          if a == 0 then some (0, .right, 30) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 32) else some (1, .right, 152)
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          if a == 0 then some (0, .right, 153) else some (1, .left, 144)
        else
          if a == 0 then some (0, .right, 43) else some (1, .left, 161)
      else
        if q.val < 155 then
          if a == 0 then some (0, .left, 358) else some (1, .left, 374)
        else
          if a == 0 then some (0, .right, 164) else some (1, .left, 254)
    else
      if q.val < 158 then
        if q.val < 157 then
          if a == 0 then some (0, .right, 34) else some (1, .right, 157)
        else
          if a == 0 then some (0, .right, 158) else some (0, .left, 150)
      else
        if q.val < 159 then
          if a == 0 then some (0, .left, 147) else some (1, .right, 49)
        else
          if a == 0 then some (0, .right, 34) else some (1, .right, 149)

def zf376Trans_10 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          if a == 0 then some (0, .right, 36) else some (0, .left, 64)
        else
          if a == 0 then some (0, .left, 167) else some (1, .right, 147)
      else
        if q.val < 163 then
          if a == 0 then some (0, .left, 344) else some (1, .right, 149)
        else
          if a == 0 then some (0, .left, 114) else some (0, .left, 64)
    else
      if q.val < 166 then
        if q.val < 165 then
          if a == 0 then some (0, .right, 38) else some (1, .right, 145)
        else
          if a == 0 then some (0, .right, 38) else some (1, .right, 147)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 72)
        else
          if a == 0 then some (0, .left, 154) else some (1, .right, 168)
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          if a == 0 then some (0, .right, 33) else some (0, .left, 150)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 170)
      else
        if q.val < 171 then
          if a == 0 then some (0, .right, 35) else some (1, .left, 162)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 172)
    else
      if q.val < 174 then
        if q.val < 173 then
          if a == 0 then some (0, .right, 37) else some (0, .left, 150)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 174)
      else
        if q.val < 175 then
          if a == 0 then some (0, .right, 39) else some (0, .left, 150)
        else
          if a == 0 then some (0, .right, 144) else some (1, .right, 22)

def zf376Trans_11 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          if a == 0 then some (0, .right, 42) else some (1, .left, 175)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 189)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 179)
        else
          if a == 0 then some (0, .right, 180) else some (0, .left, 150)
    else
      if q.val < 182 then
        if q.val < 181 then
          if a == 0 then some (0, .right, 49) else some (1, .right, 45)
        else
          if a == 0 then some (0, .right, 44) else some (1, .left, 80)
      else
        if q.val < 183 then
          if a == 0 then some (0, .right, 44) else some (1, .right, 183)
        else
          if a == 0 then some (0, .right, 41) else some (0, .left, 150)
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          if a == 0 then some (0, .right, 44) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 46) else some (0, .left, 64)
      else
        if q.val < 187 then
          if a == 0 then some (0, .right, 48) else some (0, .left, 64)
        else
          if a == 0 then some (0, .right, 48) else some (1, .right, 188)
    else
      if q.val < 190 then
        if q.val < 189 then
          if a == 0 then some (0, .right, 189) else some (0, .left, 150)
        else
          if a == 0 then some (0, .right, 51) else some (1, .left, 144)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 153)
        else
          if a == 0 then some (0, .left, 101) else some (1, .left, 175)

def zf376Trans_12 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          if a == 0 then some (0, .right, 65) else some (1, .right, 193)
        else
          if a == 0 then some (0, .right, 131) else some (1, .right, 65)
      else
        if q.val < 195 then
          if a == 0 then some (0, .right, 132) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 124) else some (1, .right, 182)
    else
      if q.val < 198 then
        if q.val < 197 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 195)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 115)
      else
        if q.val < 199 then
          if a == 0 then some (0, .right, 197) else some (1, .right, 132)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 198)
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 199)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 131)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 200) else some (1, .right, 201)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 227)
    else
      if q.val < 206 then
        if q.val < 205 then
          if a == 0 then some (0, .right, 203) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 139) else some (1, .right, 192)
      else
        if q.val < 207 then
          if a == 0 then some (0, .right, 130) else some (1, .right, 205)
        else
          if a == 0 then some (0, .left, 360) else some (1, .right, 141)

def zf376Trans_13 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          if a == 0 then some (0, .left, 340) else some (1, .left, 211)
        else
          if a == 0 then some (0, .right, 131) else some (1, .right, 208)
      else
        if q.val < 211 then
          if a == 0 then some (0, .right, 115) else some (1, .right, 137)
        else
          if a == 0 then some (0, .right, 132) else some (1, .right, 210)
    else
      if q.val < 214 then
        if q.val < 213 then
          if a == 0 then some (0, .right, 203) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 212)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 132) else some (1, .right, 213)
        else
          if a == 0 then some (0, .right, 209) else some (1, .right, 214)
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 214)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 133)
      else
        if q.val < 219 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 218) else some (1, .right, 130)
    else
      if q.val < 222 then
        if q.val < 221 then
          if a == 0 then some (0, .right, 131) else some (1, .right, 132)
        else
          if a == 0 then some (0, .right, 219) else some (1, .right, 220)
      else
        if q.val < 223 then
          if a == 0 then some (0, .right, 132) else some (1, .right, 131)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 211)

def zf376Trans_14 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          if a == 0 then some (0, .right, 222) else some (1, .right, 223)
        else
          if a == 0 then some (0, .right, 221) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 225)
        else
          if a == 0 then some (0, .left, 250) else some (1, .right, 135)
    else
      if q.val < 230 then
        if q.val < 229 then
          if a == 0 then some (0, .right, 209) else some (1, .right, 192)
        else
          if a == 0 then some (0, .right, 116) else some (1, .right, 109)
      else
        if q.val < 231 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 229)
        else
          if a == 0 then some (0, .right, 228) else some (1, .right, 230)
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          if a == 0 then some (0, .right, 231) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 232)
      else
        if q.val < 235 then
          if a == 0 then some (0, .right, 226) else some (1, .right, 233)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 109)
    else
      if q.val < 238 then
        if q.val < 237 then
          if a == 0 then some (0, .right, 223) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 220) else some (1, .right, 236)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 221) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 235) else some (1, .right, 238)

def zf376Trans_15 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          if a == 0 then some (0, .right, 109) else some (1, .right, 239)
        else
          if a == 0 then some (0, .right, 240) else some (1, .right, 231)
      else
        if q.val < 243 then
          if a == 0 then some (0, .right, 234) else some (1, .right, 241)
        else
          if a == 0 then some (0, .right, 217) else some (1, .right, 242)
    else
      if q.val < 246 then
        if q.val < 245 then
          if a == 0 then some (0, .right, 109) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 244) else some (1, .right, 111)
      else
        if q.val < 247 then
          if a == 0 then some (0, .right, 243) else some (1, .right, 245)
        else
          if a == 0 then some (0, .right, 209) else some (1, .right, 246)
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 218)
        else
          if a == 0 then some (0, .right, 109) else some (1, .right, 111)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 109) else some (1, .right, 113)
    else
      if q.val < 254 then
        if q.val < 253 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 251)
        else
          if a == 0 then some (0, .right, 250) else some (1, .right, 252)
      else
        if q.val < 255 then
          if a == 0 then some (0, .right, 111) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 250)

def zf376Trans_16 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          if a == 0 then some (0, .right, 254) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 256)
      else
        if q.val < 259 then
          if a == 0 then some (0, .right, 257) else some (1, .right, 139)
        else
          if a == 0 then some (0, .right, 113) else some (1, .right, 109)
    else
      if q.val < 262 then
        if q.val < 261 then
          if a == 0 then some (0, .right, 258) else some (1, .right, 259)
        else
          if a == 0 then some (0, .right, 253) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 247) else some (1, .right, 261)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 192)
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 264)
      else
        if q.val < 267 then
          if a == 0 then some (0, .right, 262) else some (1, .right, 265)
        else
          if a == 0 then some (0, .right, 216) else some (1, .right, 266)
    else
      if q.val < 270 then
        if q.val < 269 then
          if a == 0 then some (0, .right, 137) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 268) else some (1, .right, 249)
      else
        if q.val < 271 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 269)
        else
          if a == 0 then some (0, .right, 270) else some (1, .right, 137)

def zf376Trans_17 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          if a == 0 then some (0, .right, 267) else some (1, .right, 271)
        else
          if a == 0 then some (0, .right, 215) else some (1, .right, 272)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 201) else some (1, .right, 273)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 88)
    else
      if q.val < 278 then
        if q.val < 277 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 275)
        else
          if a == 0 then some (0, .right, 229) else some (1, .right, 254)
      else
        if q.val < 279 then
          if a == 0 then some (0, .right, 251) else some (1, .right, 135)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 278)
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          if a == 0 then some (0, .right, 279) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 229) else some (1, .right, 249)
      else
        if q.val < 283 then
          if a == 0 then some (0, .right, 280) else some (1, .right, 281)
        else
          if a == 0 then some (0, .right, 142) else some (1, .right, 282)
    else
      if q.val < 286 then
        if q.val < 285 then
          if a == 0 then some (0, .right, 277) else some (1, .right, 283)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 277)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 249)

def zf376Trans_18 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          if a == 0 then some (0, .right, 286) else some (1, .right, 287)
        else
          if a == 0 then some (0, .right, 135) else some (1, .right, 278)
      else
        if q.val < 291 then
          if a == 0 then some (0, .right, 253) else some (1, .right, 139)
        else
          if a == 0 then some (0, .right, 289) else some (1, .right, 290)
    else
      if q.val < 294 then
        if q.val < 293 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 261)
        else
          if a == 0 then some (0, .right, 255) else some (1, .right, 192)
      else
        if q.val < 295 then
          if a == 0 then some (0, .right, 293) else some (1, .right, 254)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 294)
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          if a == 0 then some (0, .right, 268) else some (1, .right, 295)
        else
          if a == 0 then some (0, .right, 296) else some (1, .right, 235)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 292) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 254) else some (1, .right, 298)
    else
      if q.val < 302 then
        if q.val < 301 then
          if a == 0 then some (0, .right, 113) else some (1, .right, 192)
        else
          if a == 0 then some (0, .right, 299) else some (1, .right, 300)
      else
        if q.val < 303 then
          if a == 0 then some (0, .right, 291) else some (1, .right, 301)
        else
          if a == 0 then some (0, .right, 288) else some (1, .right, 302)

def zf376Trans_19 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          if a == 0 then some (0, .right, 284) else some (1, .right, 303)
        else
          if a == 0 then some (0, .right, 131) else some (1, .right, 210)
      else
        if q.val < 307 then
          if a == 0 then some (0, .right, 131) else some (1, .right, 305)
        else
          if a == 0 then some (0, .right, 306) else some (1, .right, 228)
    else
      if q.val < 310 then
        if q.val < 309 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 307)
        else
          if a == 0 then some (0, .right, 217) else some (1, .right, 135)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 305) else some (1, .right, 309)
        else
          if a == 0 then some (0, .right, 209) else some (1, .right, 310)
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          if a == 0 then some (0, .right, 308) else some (1, .right, 311)
        else
          if a == 0 then some (0, .right, 116) else some (1, .right, 77)
      else
        if q.val < 315 then
          if a == 0 then some (0, .right, 75) else some (1, .right, 347)
        else
          if a == 0 then some (0, .right, 89) else some (1, .right, 313)
    else
      if q.val < 318 then
        if q.val < 317 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 319)
        else
          if a == 0 then some (0, .right, 284) else some (1, .right, 316)
      else
        if q.val < 319 then
          if a == 0 then some (0, .right, 278) else some (1, .right, 317)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 219)

def zf376Trans_20 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          if a == 0 then some (0, .right, 315) else some (1, .right, 318)
        else
          if a == 0 then some (0, .right, 115) else some (1, .right, 208)
      else
        if q.val < 323 then
          if a == 0 then some (0, .right, 321) else some (1, .right, 115)
        else
          if a == 0 then some (0, .right, 320) else some (1, .right, 322)
    else
      if q.val < 326 then
        if q.val < 325 then
          if a == 0 then some (0, .right, 131) else some (1, .right, 209)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 115)
      else
        if q.val < 327 then
          if a == 0 then some (0, .right, 137) else some (1, .right, 325)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 325)
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 201)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 309)
      else
        if q.val < 331 then
          if a == 0 then some (0, .right, 328) else some (1, .right, 329)
        else
          if a == 0 then some (0, .right, 330) else some (1, .right, 207)
    else
      if q.val < 334 then
        if q.val < 333 then
          if a == 0 then some (0, .right, 227) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 116) else some (1, .right, 95)
      else
        if q.val < 335 then
          if a == 0 then some (0, .right, 327) else some (1, .right, 331)
        else
          if a == 0 then some (0, .right, 326) else some (1, .right, 334)

def zf376Trans_21 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 344 then
    if q.val < 340 then
      if q.val < 338 then
        if q.val < 337 then
          if a == 0 then some (0, .right, 335) else some (1, .right, 332)
        else
          if a == 0 then some (0, .right, 336) else some (1, .right, 333)
      else
        if q.val < 339 then
          if a == 0 then some (0, .right, 201) else some (1, .right, 337)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 338)
    else
      if q.val < 342 then
        if q.val < 341 then
          if a == 0 then some (0, .right, 324) else some (1, .right, 339)
        else
          if a == 0 then some (0, .right, 321) else some (1, .right, 340)
      else
        if q.val < 343 then
          if a == 0 then some (0, .right, 323) else some (1, .right, 341)
        else
          if a == 0 then some (0, .right, 171) else some (1, .right, 342)
  else
    if q.val < 348 then
      if q.val < 346 then
        if q.val < 345 then
          if a == 0 then some (0, .right, 161) else some (1, .right, 343)
        else
          if a == 0 then some (0, .right, 191) else some (1, .right, 344)
      else
        if q.val < 347 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 345)
        else
          if a == 0 then some (0, .right, 259) else some (1, .right, 346)
    else
      if q.val < 350 then
        if q.val < 349 then
          if a == 0 then some (0, .right, 313) else some (1, .right, 314)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 348)
      else
        if q.val < 351 then
          if a == 0 then some (0, .right, 115) else some (1, .right, 349)
        else
          if a == 0 then some (0, .right, 312) else some (1, .right, 350)

def zf376Trans_22 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 360 then
    if q.val < 356 then
      if q.val < 354 then
        if q.val < 353 then
          if a == 0 then some (0, .right, 304) else some (1, .right, 351)
        else
          if a == 0 then some (0, .right, 276) else some (1, .right, 352)
      else
        if q.val < 355 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 353)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 354)
    else
      if q.val < 358 then
        if q.val < 357 then
          if a == 0 then some (0, .right, 276) else some (1, .right, 355)
        else
          if a == 0 then some (0, .right, 169) else some (1, .right, 356)
      else
        if q.val < 359 then
          if a == 0 then some (0, .right, 159) else some (1, .right, 357)
        else
          if a == 0 then some (0, .right, 133) else some (1, .right, 358)
  else
    if q.val < 364 then
      if q.val < 362 then
        if q.val < 361 then
          if a == 0 then some (0, .right, 263) else some (1, .right, 359)
        else
          if a == 0 then some (0, .right, 274) else some (1, .right, 360)
      else
        if q.val < 363 then
          if a == 0 then some (0, .right, 135) else some (1, .right, 361)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 362)
    else
      if q.val < 366 then
        if q.val < 365 then
          if a == 0 then some (0, .right, 206) else some (1, .right, 363)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 364)
      else
        if q.val < 367 then
          if a == 0 then some (0, .right, 202) else some (1, .right, 365)
        else
          if a == 0 then some (0, .right, 169) else some (1, .right, 366)

def zf376Trans_23 (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 372 then
    if q.val < 370 then
      if q.val < 369 then
        if a == 0 then some (0, .right, 195) else some (1, .right, 367)
      else
        if a == 0 then some (0, .right, 166) else some (1, .right, 368)
    else
      if q.val < 371 then
        if a == 0 then some (0, .right, 195) else some (1, .right, 369)
      else
        if a == 0 then some (0, .right, 163) else some (1, .right, 370)
  else
    if q.val < 374 then
      if q.val < 373 then
        if a == 0 then some (0, .right, 160) else some (1, .right, 371)
      else
        if a == 0 then some (0, .right, 154) else some (1, .right, 372)
    else
      if q.val < 375 then
        if a == 0 then some (0, .right, 150) else some (1, .right, 373)
      else
        if a == 0 then some (0, .right, 91) else some (1, .right, 374)

def zf376Trans (q : Fin 376) (a : Fin 2) : Option (Fin 2 × Dir × Fin 376) :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 16 then
          zf376Trans_0 q a
        else
          if q.val < 32 then
            zf376Trans_1 q a
          else
            zf376Trans_2 q a
      else
        if q.val < 64 then
          zf376Trans_3 q a
        else
          if q.val < 80 then
            zf376Trans_4 q a
          else
            zf376Trans_5 q a
    else
      if q.val < 144 then
        if q.val < 112 then
          zf376Trans_6 q a
        else
          if q.val < 128 then
            zf376Trans_7 q a
          else
            zf376Trans_8 q a
      else
        if q.val < 160 then
          zf376Trans_9 q a
        else
          if q.val < 176 then
            zf376Trans_10 q a
          else
            zf376Trans_11 q a
  else
    if q.val < 288 then
      if q.val < 240 then
        if q.val < 208 then
          zf376Trans_12 q a
        else
          if q.val < 224 then
            zf376Trans_13 q a
          else
            zf376Trans_14 q a
      else
        if q.val < 256 then
          zf376Trans_15 q a
        else
          if q.val < 272 then
            zf376Trans_16 q a
          else
            zf376Trans_17 q a
    else
      if q.val < 336 then
        if q.val < 304 then
          zf376Trans_18 q a
        else
          if q.val < 320 then
            zf376Trans_19 q a
          else
            zf376Trans_20 q a
      else
        if q.val < 352 then
          zf376Trans_21 q a
        else
          if q.val < 368 then
            zf376Trans_22 q a
          else
            zf376Trans_23 q a


set_option maxHeartbeats 0 in
-- Exhaustive linear verification matching `zf376Rows` against the binary-tree dispatcher.
theorem zf376Rows_eq :
    zf376Rows = (List.finRange 376).map (fun q => [zf376Trans q 0, zf376Trans q 1]) := by
  decide

@[simp] theorem zf376Trans_eq (q : Fin 376) (a : Fin 2) :
    candM.transition q a = zf376Trans q a := by
  change listGetD (listGetD zf376Rows q.val []) a.val none = zf376Trans q a
  have hlen : q.val < zf376Rows.length := by
    rw [zf376Rows_eq]; simp
  rw [listGetD_eq_getElem_of_lt zf376Rows q.val [] hlen]
  have hrow : zf376Rows[q.val]'hlen = [zf376Trans q 0, zf376Trans q 1] := by
    simp [zf376Rows_eq]
  rw [hrow]
  rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases a with rfl | rfl <;> rfl

/-! ## 2. Fast 2,291-Step Bootstrap Verification -/

/-- The 18 states visited during the 2,291-step bootstrap (`0..5`, `52..61`, `64`, `375`). -/
inductive BootState where
  | b0 | b1 | b2 | b3 | b4 | b5
  | b52 | b53 | b54 | b55 | b56 | b57 | b58 | b59 | b60 | b61 | b64 | b375
  deriving DecidableEq, Repr

/-- Embedding of `BootState` into `Fin 376`. -/
def stateOfBoot : BootState → Fin 376
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3 | .b4 => 4 | .b5 => 5
  | .b52 => 52 | .b53 => 53 | .b54 => 54 | .b55 => 55 | .b56 => 56
  | .b57 => 57 | .b58 => 58 | .b59 => 59 | .b60 => 60 | .b61 => 61
  | .b64 => 64 | .b375 => 375

def stepBootR (q' : BootState) (w : Bool) (L R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match R with
  | [] => some (q', w :: L, false, [])
  | r :: rs => some (q', w :: L, r, rs)

def stepBootL (q' : BootState) (w : Bool) (L R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match L with
  | [] => some (q', [], false, w :: R)
  | l :: ls => some (q', ls, l, w :: R)

def stepBoot (q : BootState) (L : List Bool) (h : Bool) (R : List Bool) :
    Option (BootState × List Bool × Bool × List Bool) :=
  match q, h with
  | .b0, false => stepBootR .b1 true L R
  | .b0, true => stepBootL .b2 true L R
  | .b1, false => stepBootL .b3 true L R
  | .b1, true => stepBootR .b1 true L R
  | .b2, false => stepBootL .b0 true L R
  | .b2, true => stepBootR .b2 false L R
  | .b3, false => stepBootL .b4 false L R
  | .b3, true => stepBootL .b3 false L R
  | .b4, false => stepBootL .b5 false L R
  | .b4, true => stepBootL .b61 false L R
  | .b5, false => stepBootR .b5 true L R
  | .b5, true => stepBootR .b2 true L R
  | .b52, false => stepBootL .b53 false L R
  | .b52, true => stepBootL .b64 true L R
  | .b53, false => stepBootL .b54 false L R
  | .b53, true => stepBootL .b64 true L R
  | .b54, false => stepBootL .b55 false L R
  | .b54, true => stepBootL .b64 true L R
  | .b55, false => stepBootL .b56 false L R
  | .b55, true => stepBootL .b64 true L R
  | .b56, false => stepBootL .b57 false L R
  | .b56, true => stepBootL .b64 true L R
  | .b57, false => stepBootL .b58 false L R
  | .b57, true => stepBootL .b64 true L R
  | .b58, false => stepBootL .b59 false L R
  | .b58, true => stepBootL .b64 true L R
  | .b59, false => stepBootR .b60 false L R
  | .b59, true => stepBootL .b64 true L R
  | .b60, false => stepBootR .b60 false L R
  | .b60, true => stepBootR .b375 true L R
  | .b61, false => stepBootL .b64 true L R
  | .b61, true => stepBootL .b61 false L R
  | .b64, false => stepBootL .b52 false L R
  | .b64, true => stepBootL .b64 true L R
  | .b375, _ => none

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
    simp [stepFast, stateOfBoot, bitOfBool, zf376Trans_eq, zf376Trans, zf376Trans_0,
      zf376Trans_3, zf376Trans_4]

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

/-- Tape left-half at `t = 2291` (`1` followed by nine `0`s). -/
def bootL2291 : List Bool :=
  true :: List.replicate 9 false

theorem boot_2291 :
    runBoot 2291 .b0 [] false [] = some (.b375, bootL2291, false, bootR2293) := by
  rfl

theorem bootCfg_eq_rootTape :
    cfgOfFast (375 : Fin 376) (bootL2291.map bitOfBool) 0 (bootR2293.map bitOfBool) =
      ⟨375, rootTape prefix17 20⟩ := by
  have hL : ListBlank.append (bootL2291.map bitOfBool) default = LB01 := by
    have hmap : bootL2291.map bitOfBool = 1 :: List.replicate 9 0 := by decide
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
    nSteps candM 2291 init = some ⟨375, rootTape prefix17 20⟩ := by
  rw [init_eq_cfgOfFast, nSteps_of_runFast]
  have h0 : (0 : Fin 376) = stateOfBoot .b0 := rfl
  have hL : ([] : List (Fin 2)) = [].map bitOfBool := rfl
  have hh : (0 : Fin 2) = bitOfBool false := rfl
  have hrun := runFast_of_runBoot 2291 (q := .b0) (L := []) (h := false) (R := []) boot_2291
  rw [h0, hL, hh, hrun, Option.map_some]
  exact congrArg some bootCfg_eq_rootTape

/-! ## 3. Exact `(3, 1)` Sliding-Window Bounce Bisimulation (`zf391` ↔ `zf_376`) -/

def validMask391_0 (q : Fin 391) : Nat :=
  if q.val < 8 then
    if q.val < 4 then
      if q.val < 2 then
        if q.val < 1 then
          0
        else
          0
      else
        if q.val < 3 then
          0
        else
          0
    else
      if q.val < 6 then
        if q.val < 5 then
          0
        else
          4098946288
      else
        if q.val < 7 then
          4279234575
        else
          4294967295
  else
    if q.val < 12 then
      if q.val < 10 then
        if q.val < 9 then
          4042322160
        else
          4293984000
      else
        if q.val < 11 then
          2829625512
        else
          3486502863
    else
      if q.val < 14 then
        if q.val < 13 then
          15728880
        else
          4042321920
      else
        if q.val < 15 then
          4279234575
        else
          4042322160

def validMask391_1 (q : Fin 391) : Nat :=
  if q.val < 24 then
    if q.val < 20 then
      if q.val < 18 then
        if q.val < 17 then
          251662080
        else
          252645135
      else
        if q.val < 19 then
          16715775
        else
          4042322160
    else
      if q.val < 22 then
        if q.val < 21 then
          251662080
        else
          471604252
      else
        if q.val < 23 then
          2863311530
        else
          3149642683
  else
    if q.val < 28 then
      if q.val < 26 then
        if q.val < 25 then
          1431655765
        else
          1431655765
      else
        if q.val < 27 then
          4008636142
        else
          1431655765
    else
      if q.val < 30 then
        if q.val < 29 then
          1431655765
        else
          4027576575
      else
        if q.val < 31 then
          4043308800
        else
          4043305200

def validMask391_2 (q : Fin 391) : Nat :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          4042326000
        else
          4027576560
      else
        if q.val < 35 then
          4293984000
        else
          4027576560
    else
      if q.val < 38 then
        if q.val < 37 then
          4293984000
        else
          4043305215
      else
        if q.val < 39 then
          4293984240
        else
          4027576575
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          4293980160
        else
          268435455
      else
        if q.val < 43 then
          4294967280
        else
          268374015
    else
      if q.val < 46 then
        if q.val < 45 then
          16776960
        else
          986880
      else
        if q.val < 47 then
          15728640
        else
          4294967295

def validMask391_3 (q : Fin 391) : Nat :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          4294967280
        else
          4027580415
      else
        if q.val < 51 then
          4294967280
        else
          1431655765
    else
      if q.val < 54 then
        if q.val < 53 then
          1431655765
        else
          1431655765
      else
        if q.val < 55 then
          1431655765
        else
          1431655765
  else
    if q.val < 60 then
      if q.val < 58 then
        if q.val < 57 then
          1431655765
        else
          1431655765
      else
        if q.val < 59 then
          1431655765
        else
          51315471
    else
      if q.val < 62 then
        if q.val < 61 then
          1431655765
        else
          1431655765
      else
        if q.val < 63 then
          357897557
        else
          4294967295

def validMask391_4 (q : Fin 391) : Nat :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          1146373204
        else
          1346392128
      else
        if q.val < 67 then
          1073758208
        else
          0
    else
      if q.val < 70 then
        if q.val < 69 then
          4294967295
        else
          4042322160
      else
        if q.val < 71 then
          252645120
        else
          983055
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          240
        else
          3840
      else
        if q.val < 75 then
          15728640
        else
          3840
    else
      if q.val < 78 then
        if q.val < 77 then
          61440
        else
          251658240
      else
        if q.val < 79 then
          251658240
        else
          15728640

def validMask391_5 (q : Fin 391) : Nat :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          15790080
        else
          4026593280
      else
        if q.val < 83 then
          251658240
        else
          15728640
    else
      if q.val < 86 then
        if q.val < 85 then
          251658255
        else
          983055
      else
        if q.val < 87 then
          240
        else
          3840
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          61440
        else
          15728880
      else
        if q.val < 91 then
          61440
        else
          61440
    else
      if q.val < 94 then
        if q.val < 93 then
          15
        else
          240
      else
        if q.val < 95 then
          3840
        else
          983040

def validMask391_6 (q : Fin 391) : Nat :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          15728640
        else
          61440
      else
        if q.val < 99 then
          4026531840
        else
          4026531840
    else
      if q.val < 102 then
        if q.val < 101 then
          251658240
        else
          15728640
      else
        if q.val < 103 then
          4042326000
        else
          268373775
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          252645135
        else
          15728880
      else
        if q.val < 107 then
          61440
        else
          251658240
    else
      if q.val < 110 then
        if q.val < 109 then
          251662080
        else
          15728640
      else
        if q.val < 111 then
          61440
        else
          251658240

def validMask391_7 (q : Fin 391) : Nat :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          4294905855
        else
          4042322160
      else
        if q.val < 115 then
          4279238655
        else
          4042322160
    else
      if q.val < 118 then
        if q.val < 117 then
          4294963440
        else
          4042322160
      else
        if q.val < 119 then
          268435215
        else
          268435455
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          4042322160
        else
          4026593280
      else
        if q.val < 123 then
          4026531840
        else
          251658240
    else
      if q.val < 126 then
        if q.val < 125 then
          15728880
        else
          61440
      else
        if q.val < 127 then
          4026531840
        else
          986895

def validMask391_8 (q : Fin 391) : Nat :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          986895
        else
          251662080
      else
        if q.val < 131 then
          15728640
        else
          61440
    else
      if q.val < 134 then
        if q.val < 133 then
          4026531840
        else
          4279177215
      else
        if q.val < 135 then
          268435455
        else
          4294967055
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          251662080
        else
          267387120
      else
        if q.val < 139 then
          15790080
        else
          4294967055
    else
      if q.val < 142 then
        if q.val < 141 then
          4042322160
        else
          4279238415
      else
        if q.val < 143 then
          4042260720
        else
          268435215

def validMask391_9 (q : Fin 391) : Nat :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          4042322160
        else
          4042264560
      else
        if q.val < 147 then
          4042321920
        else
          15728640
    else
      if q.val < 150 then
        if q.val < 149 then
          4042321920
        else
          4026593280
      else
        if q.val < 151 then
          15728640
        else
          3840
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          15728880
        else
          3840
      else
        if q.val < 155 then
          15728640
        else
          3840
    else
      if q.val < 158 then
        if q.val < 157 then
          251658240
        else
          3840
      else
        if q.val < 159 then
          15728640
        else
          3840

def validMask391_10 (q : Fin 391) : Nat :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          251658240
        else
          251662080
      else
        if q.val < 163 then
          3840
        else
          15728640
    else
      if q.val < 166 then
        if q.val < 165 then
          3840
        else
          251658240
      else
        if q.val < 167 then
          251662080
        else
          251662080
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          251658240
        else
          251658240
      else
        if q.val < 171 then
          251658240
        else
          251662080
    else
      if q.val < 174 then
        if q.val < 173 then
          983040
        else
          4026531840
      else
        if q.val < 175 then
          251658240
        else
          15728640

def validMask391_11 (q : Fin 391) : Nat :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          251658240
        else
          15728640
      else
        if q.val < 179 then
          4278251520
        else
          4042260480
    else
      if q.val < 182 then
        if q.val < 181 then
          4279234560
        else
          4042260720
      else
        if q.val < 183 then
          4027580160
        else
          4042260720
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          251658240
        else
          61440
      else
        if q.val < 187 then
          4042322160
        else
          983040
    else
      if q.val < 190 then
        if q.val < 189 then
          240
        else
          3840
      else
        if q.val < 191 then
          251658240
        else
          15790320

def validMask391_12 (q : Fin 391) : Nat :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          4026593280
        else
          4026593280
      else
        if q.val < 195 then
          267448560
        else
          251658240
    else
      if q.val < 198 then
        if q.val < 197 then
          4026535680
        else
          983055
      else
        if q.val < 199 then
          240
        else
          3840
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          268373775
        else
          15790320
      else
        if q.val < 203 then
          251658240
        else
          15728640
    else
      if q.val < 206 then
        if q.val < 205 then
          4294967295
        else
          4042322160
      else
        if q.val < 207 then
          4294967040
        else
          267386895

def validMask391_13 (q : Fin 391) : Nat :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          3840
        else
          251658240
      else
        if q.val < 211 then
          61440
        else
          240
    else
      if q.val < 214 then
        if q.val < 213 then
          983040
        else
          268370160
      else
        if q.val < 215 then
          251658240
        else
          15728880
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          252641280
        else
          251658240
      else
        if q.val < 219 then
          16711680
        else
          251658240
    else
      if q.val < 222 then
        if q.val < 221 then
          251662095
        else
          15790320
      else
        if q.val < 223 then
          268373775
        else
          4042321920

def validMask391_14 (q : Fin 391) : Nat :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          4293918720
        else
          4026593280
      else
        if q.val < 227 then
          4026531840
        else
          61440
    else
      if q.val < 230 then
        if q.val < 229 then
          15728880
        else
          3840
      else
        if q.val < 231 then
          983040
        else
          252641280
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          267387135
        else
          4027514880
      else
        if q.val < 235 then
          267386880
        else
          251662080
    else
      if q.val < 238 then
        if q.val < 237 then
          251658240
        else
          4278190080
      else
        if q.val < 239 then
          61440
        else
          240

def validMask391_15 (q : Fin 391) : Nat :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          983040
        else
          3840
      else
        if q.val < 243 then
          252702720
        else
          4278251535
    else
      if q.val < 246 then
        if q.val < 245 then
          4042260480
        else
          4278190080
      else
        if q.val < 247 then
          61440
        else
          15728640
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          3840
        else
          4026535680
      else
        if q.val < 251 then
          4026531840
        else
          4026531840
    else
      if q.val < 254 then
        if q.val < 253 then
          61440
        else
          15728640
      else
        if q.val < 255 then
          251658240
        else
          61440

def validMask391_16 (q : Fin 391) : Nat :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          15728640
        else
          3840
      else
        if q.val < 259 then
          251658240
        else
          61440
    else
      if q.val < 262 then
        if q.val < 261 then
          240
        else
          983040
      else
        if q.val < 263 then
          251662095
        else
          4027576560
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          4027515120
        else
          1048320
      else
        if q.val < 267 then
          15728640
        else
          3840
    else
      if q.val < 270 then
        if q.val < 269 then
          4027518960
        else
          1044480
      else
        if q.val < 271 then
          240
        else
          983040

def validMask391_17 (q : Fin 391) : Nat :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          251658240
        else
          4278190080
      else
        if q.val < 275 then
          61440
        else
          15728640
    else
      if q.val < 278 then
        if q.val < 277 then
          3840
        else
          4293918720
      else
        if q.val < 279 then
          4026531840
        else
          61440
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          15728640
        else
          251658240
      else
        if q.val < 283 then
          986880
        else
          15728640
    else
      if q.val < 286 then
        if q.val < 285 then
          251658240
        else
          4026531840
      else
        if q.val < 287 then
          61440
        else
          15728640

def validMask391_18 (q : Fin 391) : Nat :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          251658240
        else
          15728640
      else
        if q.val < 291 then
          251658240
        else
          1044495
    else
      if q.val < 294 then
        if q.val < 293 then
          3840
        else
          4080
      else
        if q.val < 295 then
          983040
        else
          251658240
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          4026531840
        else
          61440
      else
        if q.val < 299 then
          15728880
        else
          252641280
    else
      if q.val < 302 then
        if q.val < 301 then
          240
        else
          983040
      else
        if q.val < 303 then
          15728640
        else
          3840

def validMask391_19 (q : Fin 391) : Nat :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          983040
        else
          15728640
      else
        if q.val < 307 then
          251658240
        else
          3840
    else
      if q.val < 310 then
        if q.val < 309 then
          251658240
        else
          61440
      else
        if q.val < 311 then
          15728640
        else
          251658240
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          61440
        else
          15728640
      else
        if q.val < 315 then
          251658240
        else
          4026531840
    else
      if q.val < 318 then
        if q.val < 317 then
          4026531840
        else
          61440
      else
        if q.val < 319 then
          15728640
        else
          251658240

def validMask391_20 (q : Fin 391) : Nat :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          267386880
        else
          3840
      else
        if q.val < 323 then
          240
        else
          983040
    else
      if q.val < 326 then
        if q.val < 325 then
          4026593280
        else
          61440
      else
        if q.val < 327 then
          15728640
        else
          251658240
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          251658480
        else
          4026531840
      else
        if q.val < 331 then
          15
        else
          4026531840
    else
      if q.val < 334 then
        if q.val < 333 then
          61440
        else
          240
      else
        if q.val < 335 then
          4026531840
        else
          983040

def validMask391_21 (q : Fin 391) : Nat :=
  if q.val < 344 then
    if q.val < 340 then
      if q.val < 338 then
        if q.val < 337 then
          251662080
        else
          15728640
      else
        if q.val < 339 then
          251658240
        else
          251658240
    else
      if q.val < 342 then
        if q.val < 341 then
          15728880
        else
          15
      else
        if q.val < 343 then
          3840
        else
          983040
  else
    if q.val < 348 then
      if q.val < 346 then
        if q.val < 345 then
          15728640
        else
          251658240
      else
        if q.val < 347 then
          61440
        else
          15728640
    else
      if q.val < 350 then
        if q.val < 349 then
          4026531840
        else
          240
      else
        if q.val < 351 then
          983040
        else
          251658240

def validMask391_22 (q : Fin 391) : Nat :=
  if q.val < 360 then
    if q.val < 356 then
      if q.val < 354 then
        if q.val < 353 then
          4026531840
        else
          4026531840
      else
        if q.val < 355 then
          4026531840
        else
          4026531840
    else
      if q.val < 358 then
        if q.val < 357 then
          4026531840
        else
          4026531840
      else
        if q.val < 359 then
          4026531840
        else
          4026531840
  else
    if q.val < 364 then
      if q.val < 362 then
        if q.val < 361 then
          4026531840
        else
          4026531840
      else
        if q.val < 363 then
          4026531840
        else
          4026531840
    else
      if q.val < 366 then
        if q.val < 365 then
          4026531840
        else
          4026531840
      else
        if q.val < 367 then
          4026531840
        else
          4026531840

def validMask391_23 (q : Fin 391) : Nat :=
  if q.val < 376 then
    if q.val < 372 then
      if q.val < 370 then
        if q.val < 369 then
          4026531840
        else
          4026531840
      else
        if q.val < 371 then
          4026531840
        else
          4026531840
    else
      if q.val < 374 then
        if q.val < 373 then
          4026531840
        else
          4026531840
      else
        if q.val < 375 then
          4026531840
        else
          4026531840
  else
    if q.val < 380 then
      if q.val < 378 then
        if q.val < 377 then
          4026531840
        else
          4026531840
      else
        if q.val < 379 then
          4026531840
        else
          4026531840
    else
      if q.val < 382 then
        if q.val < 381 then
          4026531840
        else
          4026531840
      else
        if q.val < 383 then
          4026531840
        else
          4026531840

def validMask391_24 (q : Fin 391) : Nat :=
  if q.val < 387 then
    if q.val < 385 then
      4026531840
    else
      if q.val < 386 then
        4026531840
      else
        4026531840
  else
    if q.val < 389 then
      if q.val < 388 then
        4026531840
      else
        4026531840
    else
      if q.val < 390 then
        61440
      else
        240

def validMask391 (q : Fin 391) : Nat :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 16 then
          validMask391_0 q
        else
          if q.val < 32 then
            validMask391_1 q
          else
            validMask391_2 q
      else
        if q.val < 64 then
          validMask391_3 q
        else
          if q.val < 80 then
            validMask391_4 q
          else
            validMask391_5 q
    else
      if q.val < 144 then
        if q.val < 112 then
          validMask391_6 q
        else
          if q.val < 128 then
            validMask391_7 q
          else
            validMask391_8 q
      else
        if q.val < 160 then
          validMask391_9 q
        else
          if q.val < 176 then
            validMask391_10 q
          else
            validMask391_11 q
  else
    if q.val < 288 then
      if q.val < 240 then
        if q.val < 208 then
          validMask391_12 q
        else
          if q.val < 224 then
            validMask391_13 q
          else
            validMask391_14 q
      else
        if q.val < 256 then
          validMask391_15 q
        else
          if q.val < 272 then
            validMask391_16 q
          else
            validMask391_17 q
    else
      if q.val < 336 then
        if q.val < 304 then
          validMask391_18 q
        else
          if q.val < 320 then
            validMask391_19 q
          else
            validMask391_20 q
      else
        if q.val < 368 then
          if q.val < 352 then
            validMask391_21 q
          else
            validMask391_22 q
        else
          if q.val < 384 then
            validMask391_23 q
          else
            validMask391_24 q

def mapState391_0 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 8 then
    if q.val < 4 then
      if q.val < 2 then
        if q.val < 1 then
          0
        else
          0
      else
        if q.val < 3 then
          0
        else
          0
    else
      if q.val < 6 then
        if q.val < 5 then
          0
        else
          6
      else
        if q.val < 7 then
          7
        else
          8
  else
    if q.val < 12 then
      if q.val < 10 then
        if q.val < 9 then
          9
        else
          10
      else
        if q.val < 11 then
          11
        else
          12
    else
      if q.val < 14 then
        if q.val < 13 then
          13
        else
          14
      else
        if q.val < 15 then
          15
        else
          16

def mapState391_1 (q : Fin 391) (h : Fin 2) : Fin 376 :=
  if q.val < 24 then
    if q.val < 20 then
      if q.val < 18 then
        if q.val < 17 then
          17
        else
          18
      else
        if q.val < 19 then
          19
        else
          20
    else
      if q.val < 22 then
        if q.val < 21 then
          21
        else
          if h == 0 then 22 else 18
      else
        if q.val < 23 then
          23
        else
          24
  else
    if q.val < 28 then
      if q.val < 26 then
        if q.val < 25 then
          25
        else
          26
      else
        if q.val < 27 then
          27
        else
          28
    else
      if q.val < 30 then
        if q.val < 29 then
          29
        else
          30
      else
        if q.val < 31 then
          31
        else
          32

def mapState391_2 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          33
        else
          34
      else
        if q.val < 35 then
          35
        else
          36
    else
      if q.val < 38 then
        if q.val < 37 then
          37
        else
          38
      else
        if q.val < 39 then
          39
        else
          40
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          41
        else
          42
      else
        if q.val < 43 then
          43
        else
          44
    else
      if q.val < 46 then
        if q.val < 45 then
          45
        else
          46
      else
        if q.val < 47 then
          47
        else
          48

def mapState391_3 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          49
        else
          50
      else
        if q.val < 51 then
          51
        else
          52
    else
      if q.val < 54 then
        if q.val < 53 then
          53
        else
          54
      else
        if q.val < 55 then
          55
        else
          56
  else
    if q.val < 60 then
      if q.val < 58 then
        if q.val < 57 then
          57
        else
          58
      else
        if q.val < 59 then
          59
        else
          60
    else
      if q.val < 62 then
        if q.val < 61 then
          61
        else
          62
      else
        if q.val < 63 then
          63
        else
          64

def mapState391_4 (q : Fin 391) (h : Fin 2) : Fin 376 :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if h == 0 then 46 else 150
        else
          if h == 0 then 158 else 147
      else
        if q.val < 67 then
          103
        else
          0
    else
      if q.val < 70 then
        if q.val < 69 then
          65
        else
          66
      else
        if q.val < 71 then
          67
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

def mapState391_5 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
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

def mapState391_6 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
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
          96
    else
      if q.val < 102 then
        if q.val < 101 then
          97
        else
          98
      else
        if q.val < 103 then
          99
        else
          100
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          101
        else
          102
      else
        if q.val < 107 then
          103
        else
          104
    else
      if q.val < 110 then
        if q.val < 109 then
          105
        else
          106
      else
        if q.val < 111 then
          107
        else
          108

def mapState391_7 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          109
        else
          110
      else
        if q.val < 115 then
          111
        else
          112
    else
      if q.val < 118 then
        if q.val < 117 then
          113
        else
          114
      else
        if q.val < 119 then
          115
        else
          116
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          117
        else
          118
      else
        if q.val < 123 then
          119
        else
          120
    else
      if q.val < 126 then
        if q.val < 125 then
          121
        else
          122
      else
        if q.val < 127 then
          123
        else
          124

def mapState391_8 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          125
        else
          126
      else
        if q.val < 131 then
          127
        else
          128
    else
      if q.val < 134 then
        if q.val < 133 then
          129
        else
          130
      else
        if q.val < 135 then
          131
        else
          132
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          208
        else
          133
      else
        if q.val < 139 then
          134
        else
          135
    else
      if q.val < 142 then
        if q.val < 141 then
          136
        else
          137
      else
        if q.val < 143 then
          138
        else
          139

def mapState391_9 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          140
        else
          141
      else
        if q.val < 147 then
          142
        else
          143
    else
      if q.val < 150 then
        if q.val < 149 then
          189
        else
          146
      else
        if q.val < 151 then
          145
        else
          146
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          147
        else
          148
      else
        if q.val < 155 then
          149
        else
          47
    else
      if q.val < 158 then
        if q.val < 157 then
          150
        else
          151
      else
        if q.val < 159 then
          152
        else
          153

def mapState391_10 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          154
        else
          76
      else
        if q.val < 163 then
          156
        else
          157
    else
      if q.val < 166 then
        if q.val < 165 then
          158
        else
          159
      else
        if q.val < 167 then
          160
        else
          78
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          161
        else
          162
      else
        if q.val < 171 then
          163
        else
          164
    else
      if q.val < 174 then
        if q.val < 173 then
          165
        else
          163
      else
        if q.val < 175 then
          166
        else
          72

def mapState391_11 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          167
        else
          168
      else
        if q.val < 179 then
          169
        else
          170
    else
      if q.val < 182 then
        if q.val < 181 then
          171
        else
          172
      else
        if q.val < 183 then
          173
        else
          174
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          176
        else
          176
      else
        if q.val < 187 then
          177
        else
          178
    else
      if q.val < 190 then
        if q.val < 189 then
          179
        else
          180
      else
        if q.val < 191 then
          181
        else
          182

def mapState391_12 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          183
        else
          181
      else
        if q.val < 195 then
          184
        else
          185
    else
      if q.val < 198 then
        if q.val < 197 then
          186
        else
          187
      else
        if q.val < 199 then
          188
        else
          189
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          190
        else
          153
      else
        if q.val < 203 then
          191
        else
          191
    else
      if q.val < 206 then
        if q.val < 205 then
          192
        else
          193
      else
        if q.val < 207 then
          194
        else
          195

def mapState391_13 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          196
        else
          197
      else
        if q.val < 211 then
          198
        else
          199
    else
      if q.val < 214 then
        if q.val < 213 then
          200
        else
          201
      else
        if q.val < 215 then
          202
        else
          227
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          203
        else
          204
      else
        if q.val < 219 then
          205
        else
          206
    else
      if q.val < 222 then
        if q.val < 221 then
          207
        else
          208
      else
        if q.val < 223 then
          209
        else
          210

def mapState391_14 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          211
        else
          207
      else
        if q.val < 227 then
          212
        else
          213
    else
      if q.val < 230 then
        if q.val < 229 then
          214
        else
          215
      else
        if q.val < 231 then
          216
        else
          217
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          218
        else
          219
      else
        if q.val < 235 then
          220
        else
          221
    else
      if q.val < 238 then
        if q.val < 237 then
          222
        else
          223
      else
        if q.val < 239 then
          224
        else
          225

def mapState391_15 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          226
        else
          227
      else
        if q.val < 243 then
          228
        else
          229
    else
      if q.val < 246 then
        if q.val < 245 then
          230
        else
          231
      else
        if q.val < 247 then
          232
        else
          233
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          234
        else
          235
      else
        if q.val < 251 then
          236
        else
          237
    else
      if q.val < 254 then
        if q.val < 253 then
          238
        else
          239
      else
        if q.val < 255 then
          240
        else
          241

def mapState391_16 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          242
        else
          243
      else
        if q.val < 259 then
          244
        else
          245
    else
      if q.val < 262 then
        if q.val < 261 then
          246
        else
          247
      else
        if q.val < 263 then
          248
        else
          249
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          250
        else
          251
      else
        if q.val < 267 then
          252
        else
          253
    else
      if q.val < 270 then
        if q.val < 269 then
          254
        else
          255
      else
        if q.val < 271 then
          256
        else
          257

def mapState391_17 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          258
        else
          259
      else
        if q.val < 275 then
          260
        else
          261
    else
      if q.val < 278 then
        if q.val < 277 then
          262
        else
          263
      else
        if q.val < 279 then
          264
        else
          265
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          266
        else
          267
      else
        if q.val < 283 then
          268
        else
          269
    else
      if q.val < 286 then
        if q.val < 285 then
          270
        else
          271
      else
        if q.val < 287 then
          272
        else
          273

def mapState391_18 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          274
        else
          275
      else
        if q.val < 291 then
          276
        else
          277
    else
      if q.val < 294 then
        if q.val < 293 then
          142
        else
          278
      else
        if q.val < 295 then
          279
        else
          280
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          281
        else
          282
      else
        if q.val < 299 then
          283
        else
          284
    else
      if q.val < 302 then
        if q.val < 301 then
          285
        else
          286
      else
        if q.val < 303 then
          287
        else
          288

def mapState391_19 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          289
        else
          290
      else
        if q.val < 307 then
          291
        else
          292
    else
      if q.val < 310 then
        if q.val < 309 then
          293
        else
          294
      else
        if q.val < 311 then
          295
        else
          296
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          297
        else
          298
      else
        if q.val < 315 then
          299
        else
          300
    else
      if q.val < 318 then
        if q.val < 317 then
          301
        else
          302
      else
        if q.val < 319 then
          303
        else
          304

def mapState391_20 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          305
        else
          306
      else
        if q.val < 323 then
          307
        else
          308
    else
      if q.val < 326 then
        if q.val < 325 then
          309
        else
          310
      else
        if q.val < 327 then
          311
        else
          312
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          313
        else
          314
      else
        if q.val < 331 then
          315
        else
          316
    else
      if q.val < 334 then
        if q.val < 333 then
          317
        else
          318
      else
        if q.val < 335 then
          319
        else
          320

def mapState391_21 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 344 then
    if q.val < 340 then
      if q.val < 338 then
        if q.val < 337 then
          321
        else
          322
      else
        if q.val < 339 then
          323
        else
          324
    else
      if q.val < 342 then
        if q.val < 341 then
          325
        else
          326
      else
        if q.val < 343 then
          327
        else
          328
  else
    if q.val < 348 then
      if q.val < 346 then
        if q.val < 345 then
          329
        else
          330
      else
        if q.val < 347 then
          331
        else
          332
    else
      if q.val < 350 then
        if q.val < 349 then
          333
        else
          334
      else
        if q.val < 351 then
          335
        else
          336

def mapState391_22 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 360 then
    if q.val < 356 then
      if q.val < 354 then
        if q.val < 353 then
          337
        else
          338
      else
        if q.val < 355 then
          339
        else
          340
    else
      if q.val < 358 then
        if q.val < 357 then
          341
        else
          342
      else
        if q.val < 359 then
          343
        else
          344
  else
    if q.val < 364 then
      if q.val < 362 then
        if q.val < 361 then
          345
        else
          346
      else
        if q.val < 363 then
          347
        else
          348
    else
      if q.val < 366 then
        if q.val < 365 then
          349
        else
          350
      else
        if q.val < 367 then
          351
        else
          352

def mapState391_23 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 376 then
    if q.val < 372 then
      if q.val < 370 then
        if q.val < 369 then
          353
        else
          354
      else
        if q.val < 371 then
          355
        else
          356
    else
      if q.val < 374 then
        if q.val < 373 then
          357
        else
          358
      else
        if q.val < 375 then
          359
        else
          360
  else
    if q.val < 380 then
      if q.val < 378 then
        if q.val < 377 then
          361
        else
          362
      else
        if q.val < 379 then
          363
        else
          364
    else
      if q.val < 382 then
        if q.val < 381 then
          365
        else
          366
      else
        if q.val < 383 then
          367
        else
          368

def mapState391_24 (q : Fin 391) (_h : Fin 2) : Fin 376 :=
  if q.val < 387 then
    if q.val < 385 then
      369
    else
      if q.val < 386 then
        370
      else
        371
  else
    if q.val < 389 then
      if q.val < 388 then
        372
      else
        373
    else
      if q.val < 390 then
        374
      else
        375

def mapState391 (q : Fin 391) (h : Fin 2) : Fin 376 :=
  if q.val < 192 then
    if q.val < 96 then
      if q.val < 48 then
        if q.val < 16 then
          mapState391_0 q h
        else
          if q.val < 32 then
            mapState391_1 q h
          else
            mapState391_2 q h
      else
        if q.val < 64 then
          mapState391_3 q h
        else
          if q.val < 80 then
            mapState391_4 q h
          else
            mapState391_5 q h
    else
      if q.val < 144 then
        if q.val < 112 then
          mapState391_6 q h
        else
          if q.val < 128 then
            mapState391_7 q h
          else
            mapState391_8 q h
      else
        if q.val < 160 then
          mapState391_9 q h
        else
          if q.val < 176 then
            mapState391_10 q h
          else
            mapState391_11 q h
  else
    if q.val < 288 then
      if q.val < 240 then
        if q.val < 208 then
          mapState391_12 q h
        else
          if q.val < 224 then
            mapState391_13 q h
          else
            mapState391_14 q h
      else
        if q.val < 256 then
          mapState391_15 q h
        else
          if q.val < 272 then
            mapState391_16 q h
          else
            mapState391_17 q h
    else
      if q.val < 336 then
        if q.val < 304 then
          mapState391_18 q h
        else
          if q.val < 320 then
            mapState391_19 q h
          else
            mapState391_20 q h
      else
        if q.val < 368 then
          if q.val < 352 then
            mapState391_21 q h
          else
            mapState391_22 q h
        else
          if q.val < 384 then
            mapState391_23 q h
          else
            mapState391_24 q h


def validWin391 (q : Fin 391) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  let idx := l2.val * 16 + l1.val * 8 + l0.val * 4 + h.val * 2 + r0.val
  ((validMask391 q >>> idx) &&& 1) == 1

/-- Local 5-cell window configuration `(q, pos, c0, c1, c2, c3, c4)` for simulating 1..9-step
local bounces of `zf_376` without ever reading outside `{l2, l1, l0, h, r0}`. -/
abbrev WinCfg := Fin 376 × Fin 5 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

def mkWinTape (L3 R1 : ListBlank (Fin 2)) (pos : Fin 5)
    (c0 c1 c2 c3 c4 : Fin 2) : Tape (Fin 2) :=
  match pos.val with
  | 0 => ⟨c0, L3, (((R1.cons c4).cons c3).cons c2).cons c1⟩
  | 1 => ⟨c1, L3.cons c0, ((R1.cons c4).cons c3).cons c2⟩
  | 2 => ⟨c2, (L3.cons c0).cons c1, (R1.cons c4).cons c3⟩
  | 3 => ⟨c3, ((L3.cons c0).cons c1).cons c2, R1.cons c4⟩
  | _ => ⟨c4, (((L3.cons c0).cons c1).cons c2).cons c3, R1⟩

def cfgOfWin (L3 R1 : ListBlank (Fin 2)) (cfg : WinCfg) : Cfg 376 2 :=
  let (q, pos, c0, c1, c2, c3, c4) := cfg
  ⟨q, mkWinTape L3 R1 pos c0 c1 c2 c3 c4⟩

theorem tape_eq_mkWinTape (T : Tape (Fin 2)) :
    T = mkWinTape T.left.tail.tail.tail T.right.tail 3
      T.left.tail.tail.head T.left.tail.head T.left.head T.head T.right.head := by
  rcases T with ⟨h, L, R⟩
  simp only [mkWinTape]
  congr 1
  · rw [ListBlank.cons_head_tail, ListBlank.cons_head_tail, ListBlank.cons_head_tail]
  · exact (ListBlank.cons_head_tail R).symm

def stepWin376 (cfg : WinCfg) : Option WinCfg :=
  let (q, pos, c0, c1, c2, c3, c4) := cfg
  match pos.val with
  | 0 =>
    match zf376Trans q c0 with
    | some (w, .right, q') => some (q', 1, w, c1, c2, c3, c4)
    | _ => none
  | 1 =>
    match zf376Trans q c1 with
    | some (w, .left, q') => some (q', 0, c0, w, c2, c3, c4)
    | some (w, .right, q') => some (q', 2, c0, w, c2, c3, c4)
    | none => none
  | 2 =>
    match zf376Trans q c2 with
    | some (w, .left, q') => some (q', 1, c0, c1, w, c3, c4)
    | some (w, .right, q') => some (q', 3, c0, c1, w, c3, c4)
    | none => none
  | 3 =>
    match zf376Trans q c3 with
    | some (w, .left, q') => some (q', 2, c0, c1, c2, w, c4)
    | some (w, .right, q') => some (q', 4, c0, c1, c2, w, c4)
    | none => none
  | _ =>
    match zf376Trans q c4 with
    | some (w, .left, q') => some (q', 3, c0, c1, c2, c3, w)
    | _ => none

theorem stepWin376_sound (L3 R1 : ListBlank (Fin 2)) (cfg cfg' : WinCfg)
    (hs : stepWin376 cfg = some cfg') :
    step candM (cfgOfWin L3 R1 cfg) = some (cfgOfWin L3 R1 cfg') := by
  rcases cfg with ⟨q, ⟨p, hp⟩, c0, c1, c2, c3, c4⟩
  match p with
  | 0 =>
    simp only [stepWin376] at hs
    rcases htr : zf376Trans q c0 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left => cases hs
      | right =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf376Trans_eq, htr, Tape.write, Tape.move]
  | 1 =>
    simp only [stepWin376] at hs
    rcases htr : zf376Trans q c1 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf376Trans_eq, htr, Tape.write, Tape.move]
  | 2 =>
    simp only [stepWin376] at hs
    rcases htr : zf376Trans q c2 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf376Trans_eq, htr, Tape.write, Tape.move]
  | 3 =>
    simp only [stepWin376] at hs
    rcases htr : zf376Trans q c3 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf376Trans_eq, htr, Tape.write, Tape.move]
  | 4 =>
    simp only [stepWin376] at hs
    rcases htr : zf376Trans q c4 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf376Trans_eq, htr, Tape.write, Tape.move]
      | right => cases hs
  | _ + 5 => exfalso; omega

def reachesWin376 : ℕ → WinCfg → WinCfg → Bool
  | 0, _, _ => false
  | fuel + 1, cur, tgt =>
    match stepWin376 cur with
    | none => false
    | some nxt => if nxt == tgt then true else reachesWin376 fuel nxt tgt

theorem reachesWin376_sound (L3 R1 : ListBlank (Fin 2)) (fuel : ℕ) (cur tgt : WinCfg)
    (hr : reachesWin376 fuel cur tgt = true) :
    Relation.TransGen (fun a b => step candM a = some b)
      (cfgOfWin L3 R1 cur) (cfgOfWin L3 R1 tgt) := by
  induction fuel generalizing cur with
  | zero => simp [reachesWin376] at hr
  | succ fuel ih =>
    simp only [reachesWin376] at hr
    rcases hs : stepWin376 cur with _ | nxt
    · rw [hs] at hr; cases hr
    · rw [hs] at hr
      have hstep := stepWin376_sound L3 R1 cur nxt hs
      by_cases heq : nxt = tgt
      · subst heq; exact Relation.TransGen.single hstep
      · have hne : (nxt == tgt) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
        exact Relation.TransGen.head hstep (ih nxt hr)

def checkWin391 (q : Fin 391) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  if !validWin391 q l2 l1 l0 h r0 then true
  else
    let q76 := mapState391 q h
    match zf391Trans q h with
    | none => (zf376Trans q76 h).isNone
    | some (w, .left, q') =>
      validWin391 q' 0 l2 l1 l0 w &&
      validWin391 q' 1 l2 l1 l0 w &&
      reachesWin376 9 (q76, 3, l2, l1, l0, h, r0) (mapState391 q' l0, 2, l2, l1, l0, w, r0)
    | some (w, .right, q') =>
      validWin391 q' l1 l0 w r0 0 &&
      validWin391 q' l1 l0 w r0 1 &&
      reachesWin376 9 (q76, 3, l2, l1, l0, h, r0) (mapState391 q' r0, 4, l2, l1, l0, w, r0)

def checkState391 (q : Fin 391) : Bool :=
  let chkB (f : Fin 2 → Bool) := f 0 && f 1
  chkB fun l2 => chkB fun l1 => chkB fun l0 => chkB fun h => chkB fun r0 =>
    checkWin391 q l2 l1 l0 h r0

def allBelow391 (p : Fin 391 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 391 then p ⟨n, h⟩ else true) && allBelow391 p n

theorem of_allBelow391 {p : Fin 391 → Bool} (h : allBelow391 p 391 = true) (q : Fin 391) :
    p q = true := by
  have aux : ∀ m, allBelow391 p m = true → ∀ j : Fin 391, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow391, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 391 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 391 h q q.isLt

set_option maxHeartbeats 0 in
-- Exhaustive kernel verification over all 391 states and 32 local `(3, 1)` tape windows.
theorem checkState391_all : allBelow391 checkState391 391 = true := by
  rfl

theorem checkWin391_true (q : Fin 391) (l2 l1 l0 h r0 : Fin 2) :
    checkWin391 q l2 l1 l0 h r0 = true := by
  have hq := of_allBelow391 checkState391_all q
  dsimp only [checkState391] at hq
  have h01 : ∀ {f : Fin 2 → Bool}, (f 0 && f 1) = true → ∀ b : Fin 2, f b = true := by
    intro f hf b
    simp only [Bool.and_eq_true] at hf
    rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases b with rfl | rfl
    · exact hf.1
    · exact hf.2
  have h1 := h01 (f := fun l2 =>
    (((checkWin391 q l2 0 0 0 0 && checkWin391 q l2 0 0 0 1) &&
      (checkWin391 q l2 0 0 1 0 && checkWin391 q l2 0 0 1 1)) &&
     ((checkWin391 q l2 0 1 0 0 && checkWin391 q l2 0 1 0 1) &&
      (checkWin391 q l2 0 1 1 0 && checkWin391 q l2 0 1 1 1))) &&
    (((checkWin391 q l2 1 0 0 0 && checkWin391 q l2 1 0 0 1) &&
      (checkWin391 q l2 1 0 1 0 && checkWin391 q l2 1 0 1 1)) &&
     ((checkWin391 q l2 1 1 0 0 && checkWin391 q l2 1 1 0 1) &&
      (checkWin391 q l2 1 1 1 0 && checkWin391 q l2 1 1 1 1)))) hq l2
  have h2 := h01 (f := fun l1 =>
    ((checkWin391 q l2 l1 0 0 0 && checkWin391 q l2 l1 0 0 1) &&
     (checkWin391 q l2 l1 0 1 0 && checkWin391 q l2 l1 0 1 1)) &&
    ((checkWin391 q l2 l1 1 0 0 && checkWin391 q l2 l1 1 0 1) &&
     (checkWin391 q l2 l1 1 1 0 && checkWin391 q l2 l1 1 1 1))) h1 l1
  have h3 := h01 (f := fun l0 =>
    (checkWin391 q l2 l1 l0 0 0 && checkWin391 q l2 l1 l0 0 1) &&
    (checkWin391 q l2 l1 l0 1 0 && checkWin391 q l2 l1 l0 1 1)) h2 l0
  have h4 := h01 (f := fun h => checkWin391 q l2 l1 l0 h 0 && checkWin391 q l2 l1 l0 h 1) h3 h
  exact h01 (f := fun r0 => checkWin391 q l2 l1 l0 h r0) h4 r0

def Rel376 (c₁ : Cfg 391 2) (c₂ : Cfg 376 2) : Prop :=
  validWin391 c₁.state c₁.tape.left.tail.tail.head c₁.tape.left.tail.head
    c₁.tape.left.head c₁.tape.head c₁.tape.right.head = true ∧
  c₂ = ⟨mapState391 c₁.state c₁.tape.head, c₁.tape⟩

theorem respects376 : Respects (step zf391) (step candM) Rel376 := by
  intro c₁ c₂ ⟨hv, hEq⟩
  subst hEq
  obtain ⟨q, T⟩ := c₁
  set L3 := T.left.tail.tail.tail
  set R1 := T.right.tail
  set l2 := T.left.tail.tail.head
  set l1 := T.left.tail.head
  set l0 := T.left.head
  set h := T.head
  set r0 := T.right.head
  have hT : T = mkWinTape L3 R1 3 l2 l1 l0 h r0 := tape_eq_mkWinTape T
  have hchk := checkWin391_true q l2 l1 l0 h r0
  simp only [checkWin391, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [step, zf391]
  rcases htr : zf391Trans q h with _ | ⟨w, d, q'⟩
  · rw [htr] at hchk
    simp only [Option.isNone_iff_eq_none] at hchk
    change (candM.transition (mapState391 q h) h).map _ = none
    rw [zf376Trans_eq, hchk]
    rfl
  · rw [htr] at hchk
    cases d with
    | left =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hv0, hv1⟩, hreach⟩ := hchk
      have hreach' := reachesWin376_sound L3 R1 9 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState391 q h, 3, l2, l1, l0, h, r0) =
          ⟨mapState391 q h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .left = mkWinTape L3 R1 2 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState391 q' l0, 2, l2, l1, l0, w, r0) =
          ⟨mapState391 q' ((T.write w).move .left).head, (T.write w).move .left⟩ := by
        simp only [cfgOfWin, htgt_tape]; rfl
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState391 q' ((T.write w).move .left).head, (T.write w).move .left⟩,
        ⟨?_, rfl⟩, hreach'⟩
      dsimp only
      rw [htgt_tape]
      simp only [mkWinTape, Fin.val_two, ListBlank.head_cons, ListBlank.tail_cons]
      rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases L3.head with hL3 | hL3
      · rw [hL3]; exact hv0
      · rw [hL3]; exact hv1
    | right =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hv0, hv1⟩, hreach⟩ := hchk
      have hreach' := reachesWin376_sound L3 R1 9 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState391 q h, 3, l2, l1, l0, h, r0) =
          ⟨mapState391 q h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .right = mkWinTape L3 R1 4 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState391 q' r0, 4, l2, l1, l0, w, r0) =
          ⟨mapState391 q' ((T.write w).move .right).head, (T.write w).move .right⟩ := by
        simp only [cfgOfWin, htgt_tape]; rfl
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState391 q' ((T.write w).move .right).head, (T.write w).move .right⟩,
        ⟨?_, rfl⟩, hreach'⟩
      dsimp only
      rw [htgt_tape]
      simp only [mkWinTape, ListBlank.head_cons, ListBlank.tail_cons]
      rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases R1.head with hR1 | hR1
      · rw [hR1]; exact hv0
      · rw [hR1]; exact hv1

/-! ## 4. Halting Equivalence (`Halts zf_376 ↔ Halts zf_379`) -/

theorem rel_root : Rel376 ⟨390, rootTape prefix17 20⟩ ⟨375, rootTape prefix17 20⟩ := by
  have htape := rootTape_eq prefix17 18
  refine ⟨?_, ?_⟩
  · rw [htape]
    simp only [Tape.mk', LB01, ListBlank.head_cons, ListBlank.tail_cons]
    decide
  · rw [htape]
    rfl

theorem candidate_equivalent : Halts candidate ↔ Halts reference := by
  change (eval (step candM) init).Dom ↔ (eval (step refM) init).Dom
  rw [nSteps_eval_dom boot_cand]
  rw [tr_eval_dom' respects376 rel_root]
  rw [zf391_halts_from_root20_iff_zf393RegHalts prefix17]
  rw [← ConjectureMachines.Zf393.Layer1.halts_zf393_iff_zf393RegHalts]
  exact (Zf379.candidate_equivalent.trans Zf380.candidate_equivalent).symm

end ConjectureMachines.Zf376
