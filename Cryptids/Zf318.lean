/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf343
public import Cryptids.Zf320

/-!
# Zf318

318-state Turing machine halting-equivalent to the 320-state ZF consistency machine `zf_320`
(and hence to Andrew Wade's 393-state machine `zf_393` and ZF inconsistency).

## Mechanism

`zf_318` is obtained from `zf_393` via the 343-state intermediate machine `Zf343.zf343` in three
layers:
1. Register-level and program-level algebraic reductions in `Zf343`: building on `Zf344`'s
   10-register, 18-clause RPN architecture, collapsing `cparam_pop_if_ac` to a single state
   (`0 -> 3.axiomcode.decnz | 1 -> node_166.0`, deleting `cparam_inc_pop`), rotating the left
   spine of `A_root` to depth `1` (`A_root.0 = if_not_decnz(prooflist, 110).0`), and permuting
   the 10 physical registers to minimize the initial register-slot requirement to `slot = 9`
   (`min_slot = 9`, reaching `MNEED = 55` at abstract step `83`).
2. Replacing the 6-state bootstrap with a **5-state bootstrap** (`0..4`, exiting into
   `6.continue.0`) that reaches `main().0` (`State 317`) at step `436` on the
   canonical root tape `rootTape [] 9` (`1 0^9 (10)^11`, i.e., `pre = [0]` + 10 zero registers).
3. Applying post-boot local tape-bounce state merges and eliminating both `6.continue.1`
   (absorbed into the hop-10 register `3.param2.decnz`) and `6.continue.2` via a
   `(q, l0, h)`-indexed state map `mapState343`, verified via an exact `3072`-window `(3, 1)`
   sliding-window bisimulation (`Respects`, maximum bounce length `3`).
-/

@[expose] public section

namespace ConjectureMachines.Zf318

open Turing (Dir)
open StateTransition Machines
open Zf380 (nSteps nSteps_eval_dom cfgOfFast stepFast runFast nSteps_of_runFast
  init_eq_cfgOfFast default_cons_zero)
open Zf393 (bitOfBool LB01)
open ZfRootEntry (rootTape rootTape_eq)
open Zf379 (append_replicate_zero_default listGetD_eq_getElem_of_lt)
open Zf343 (zf343 zf343Trans zf343_halts_from_root9_iff_zf393RegHalts)

/-- 320-state ZF consistency reference machine (`zf_320`). -/
abbrev reference : BundledMachine 2 := Machines.zf320.bundle

/-- 318-state ZF consistency candidate machine (`zf_318`). -/
abbrev candidate : BundledMachine 2 := Machines.zf318.bundle

/-- Unbundled 320-state reference machine. -/
abbrev refM : Machine 320 2 := Machines.zf320

/-- Unbundled 318-state candidate machine. -/
abbrev candM : Machine 318 2 := Machines.zf318

theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

set_option maxRecDepth 200000

/-! ## 1. Fast Transition Lookup for `zf_318` -/

def zf318Trans_0 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 8 then
    if q.val < 4 then
      if q.val < 2 then
        if q.val < 1 then
          if a == 0 then some (1, .right, 1) else some (1, .right, 2)
        else
          if a == 0 then some (0, .left, 2) else some (1, .right, 0)
      else
        if q.val < 3 then
          if a == 0 then some (1, .left, 0) else some (0, .right, 3)
        else
          if a == 0 then some (1, .left, 1) else some (0, .right, 4)
    else
      if q.val < 6 then
        if q.val < 5 then
          if a == 0 then some (1, .left, 60) else some (1, .right, 3)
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

def zf318Trans_1 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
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
          if a == 0 then some (0, .right, 17) else some (1, .left, 22)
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
          if a == 0 then some (0, .right, 17) else some (1, .right, 43)
      else
        if q.val < 31 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 44)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 39)

def zf318Trans_2 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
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
          if a == 0 then some (0, .left, 102) else some (1, .right, 37)
    else
      if q.val < 38 then
        if q.val < 37 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 38)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 47)
      else
        if q.val < 39 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 41)
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 5)
      else
        if q.val < 43 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 13)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 31)
    else
      if q.val < 46 then
        if q.val < 45 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 33)
      else
        if q.val < 47 then
          if a == 0 then some (0, .right, 17) else some (1, .right, 34)
        else
          if a == 0 then some (0, .right, 17) else some (1, .right, 45)

def zf318Trans_3 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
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
          if a == 0 then some (0, .right, 57) else some (1, .right, 317)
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
          if a == 0 then some (0, .right, 42) else some (0, .left, 97)
      else
        if q.val < 63 then
          if a == 0 then some (0, .right, 29) else some (1, .right, 82)
        else
          if a == 0 then some (0, .right, 128) else some (1, .right, 123)

def zf318Trans_4 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if a == 0 then some (0, .right, 65) else some (1, .right, 69)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 66)
      else
        if q.val < 67 then
          if a == 0 then some (0, .right, 67) else some (1, .right, 68)
        else
          if a == 0 then some (0, .right, 35) else some (0, .left, 35)
    else
      if q.val < 70 then
        if q.val < 69 then
          if a == 0 then some (0, .right, 124) else some (1, .right, 36)
        else
          if a == 0 then some (0, .right, 35) else some (1, .right, 70)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 107) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 64) else some (1, .right, 128)
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          if a == 0 then some (0, .right, 64) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 74) else some (1, .right, 75)
      else
        if q.val < 75 then
          if a == 0 then some (0, .right, 39) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 103) else some (1, .right, 76)
    else
      if q.val < 78 then
        if q.val < 77 then
          if a == 0 then some (0, .right, 114) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 78)
      else
        if q.val < 79 then
          if a == 0 then some (0, .right, 79) else none
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 80)

def zf318Trans_5 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          if a == 0 then some (0, .right, 81) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 46)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 96) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 129) else some (1, .right, 84)
    else
      if q.val < 86 then
        if q.val < 85 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 85)
        else
          if a == 0 then some (0, .right, 86) else some (0, .left, 97)
      else
        if q.val < 87 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 132)
        else
          if a == 0 then some (0, .right, 105) else some (1, .right, 116)
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          if a == 0 then some (0, .right, 89) else some (1, .right, 63)
        else
          if a == 0 then some (0, .right, 29) else some (1, .right, 90)
      else
        if q.val < 91 then
          if a == 0 then some (0, .right, 111) else some (0, .left, 59)
        else
          if a == 0 then some (0, .right, 43) else some (0, .left, 67)
    else
      if q.val < 94 then
        if q.val < 93 then
          if a == 0 then some (0, .right, 93) else some (1, .right, 94)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 91)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 122) else some (0, .left, 97)
        else
          if a == 0 then some (0, .right, 39) else some (1, .right, 92)

def zf318Trans_6 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 92)
        else
          if a == 0 then some (0, .right, 44) else some (0, .left, 102)
      else
        if q.val < 99 then
          if a == 0 then some (0, .right, 48) else some (0, .left, 102)
        else
          if a == 0 then some (0, .right, 46) else some (0, .left, 102)
    else
      if q.val < 102 then
        if q.val < 101 then
          if a == 0 then some (0, .right, 46) else some (1, .right, 61)
        else
          if a == 0 then some (0, .right, 44) else some (1, .right, 61)
      else
        if q.val < 103 then
          if a == 0 then some (0, .right, 29) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 31) else some (1, .right, 104)
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          if a == 0 then some (0, .right, 40) else some (1, .right, 61)
        else
          if a == 0 then some (0, .right, 33) else some (1, .right, 100)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 33) else some (1, .right, 101)
        else
          if a == 0 then some (0, .right, 35) else some (0, .left, 60)
    else
      if q.val < 110 then
        if q.val < 109 then
          if a == 0 then some (0, .right, 35) else some (1, .right, 100)
        else
          if a == 0 then some (0, .right, 37) else some (1, .right, 100)
      else
        if q.val < 111 then
          if a == 0 then some (0, .right, 37) else some (1, .right, 101)
        else
          if a == 0 then some (0, .left, 292) else some (0, .left, 60)

def zf318Trans_7 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 30) else some (0, .left, 102)
      else
        if q.val < 115 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 115)
        else
          if a == 0 then some (0, .right, 32) else some (0, .left, 102)
    else
      if q.val < 118 then
        if q.val < 117 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 117)
        else
          if a == 0 then some (0, .right, 34) else some (0, .left, 102)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 36) else some (0, .left, 102)
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 121)
        else
          if a == 0 then some (0, .right, 38) else some (0, .left, 102)
      else
        if q.val < 123 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 97)
        else
          if a == 0 then some (0, .right, 41) else some (1, .right, 99)
    else
      if q.val < 126 then
        if q.val < 125 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 126)
      else
        if q.val < 127 then
          if a == 0 then some (0, .right, 40) else some (0, .left, 102)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 98)

def zf318Trans_8 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          if a == 0 then some (0, .right, 45) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 130)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 61)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 97)
    else
      if q.val < 134 then
        if q.val < 133 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 99)
        else
          if a == 0 then some (0, .left, 63) else some (1, .right, 98)
      else
        if q.val < 135 then
          if a == 0 then some (0, .right, 102) else some (1, .right, 111)
        else
          if a == 0 then some (0, .right, 134) else some (1, .right, 316)
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          if a == 0 then some (0, .right, 95) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 136) else some (1, .right, 116)
      else
        if q.val < 139 then
          if a == 0 then some (0, .right, 137) else some (1, .right, 140)
        else
          if a == 0 then some (0, .right, 112) else some (1, .right, 138)
    else
      if q.val < 142 then
        if q.val < 141 then
          if a == 0 then some (0, .right, 136) else some (1, .left, 204)
        else
          if a == 0 then some (0, .right, 83) else some (1, .right, 133)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 140) else some (1, .right, 141)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 81)

def zf318Trans_9 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          if a == 0 then some (0, .right, 133) else some (1, .right, 123)
        else
          if a == 0 then some (0, .right, 83) else some (1, .right, 123)
      else
        if q.val < 147 then
          if a == 0 then some (0, .right, 144) else some (1, .right, 145)
        else
          if a == 0 then some (0, .right, 146) else some (1, .right, 127)
    else
      if q.val < 150 then
        if q.val < 149 then
          if a == 0 then some (0, .right, 96) else some (1, .right, 147)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 46)
      else
        if q.val < 151 then
          if a == 0 then some (0, .right, 149) else some (1, .left, 165)
        else
          if a == 0 then some (0, .right, 148) else some (1, .right, 150)
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          if a == 0 then some (0, .left, 245) else some (1, .right, 153)
        else
          if a == 0 then some (0, .right, 143) else some (1, .left, 237)
      else
        if q.val < 155 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 150)
        else
          if a == 0 then some (0, .left, 237) else some (1, .right, 143)
    else
      if q.val < 158 then
        if q.val < 157 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 148)
        else
          if a == 0 then some (0, .right, 152) else some (1, .right, 251)
      else
        if q.val < 159 then
          if a == 0 then some (0, .right, 142) else some (1, .right, 157)
        else
          if a == 0 then some (0, .right, 158) else some (1, .right, 152)

def zf318Trans_10 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          if a == 0 then some (0, .right, 81) else some (1, .right, 148)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 160)
      else
        if q.val < 163 then
          if a == 0 then some (0, .left, 272) else some (1, .right, 156)
        else
          if a == 0 then some (0, .right, 162) else some (1, .right, 161)
    else
      if q.val < 166 then
        if q.val < 165 then
          if a == 0 then some (0, .right, 156) else some (1, .right, 163)
        else
          if a == 0 then some (0, .right, 155) else some (1, .right, 160)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 164) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 159) else some (1, .right, 166)
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          if a == 0 then some (0, .right, 141) else some (1, .left, 248)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 198)
      else
        if q.val < 171 then
          if a == 0 then some (0, .right, 167) else some (1, .right, 169)
        else
          if a == 0 then some (0, .right, 139) else some (1, .right, 170)
    else
      if q.val < 174 then
        if q.val < 173 then
          if a == 0 then some (0, .right, 82) else some (1, .right, 88)
        else
          if a == 0 then some (0, .right, 156) else some (1, .right, 172)
      else
        if q.val < 175 then
          if a == 0 then some (0, .right, 141) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 108)

def zf318Trans_11 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          if a == 0 then some (0, .right, 175) else some (1, .right, 118)
        else
          if a == 0 then some (0, .right, 174) else some (1, .right, 176)
      else
        if q.val < 179 then
          if a == 0 then some (0, .left, 233) else some (1, .left, 200)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 109)
    else
      if q.val < 182 then
        if q.val < 181 then
          if a == 0 then some (0, .right, 179) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 180)
      else
        if q.val < 183 then
          if a == 0 then some (0, .right, 165) else some (1, .left, 268)
        else
          if a == 0 then some (0, .right, 174) else some (1, .left, 187)
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 184) else some (1, .left, 265)
      else
        if q.val < 187 then
          if a == 0 then some (0, .right, 156) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 181) else some (1, .right, 186)
    else
      if q.val < 190 then
        if q.val < 189 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 187)
        else
          if a == 0 then some (0, .right, 176) else some (1, .right, 188)
      else
        if q.val < 191 then
          if a == 0 then some (0, .left, 221) else some (1, .right, 173)
        else
          if a == 0 then some (0, .right, 190) else some (1, .right, 174)

def zf318Trans_12 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          if a == 0 then some (0, .left, 298) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 161) else some (1, .right, 182)
      else
        if q.val < 195 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 172)
        else
          if a == 0 then some (0, .right, 194) else some (1, .right, 180)
    else
      if q.val < 198 then
        if q.val < 197 then
          if a == 0 then some (0, .right, 191) else some (1, .right, 241)
        else
          if a == 0 then some (0, .right, 184) else some (1, .right, 196)
      else
        if q.val < 199 then
          if a == 0 then some (0, .left, 228) else some (1, .left, 260)
        else
          if a == 0 then some (0, .right, 198) else some (1, .right, 177)
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          if a == 0 then some (0, .right, 199) else some (1, .right, 156)
        else
          if a == 0 then some (0, .right, 197) else some (1, .right, 200)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 165) else some (1, .right, 201)
        else
          if a == 0 then some (0, .right, 177) else some (1, .right, 202)
    else
      if q.val < 206 then
        if q.val < 205 then
          if a == 0 then some (0, .right, 180) else some (1, .right, 176)
        else
          if a == 0 then some (0, .right, 149) else some (1, .right, 81)
      else
        if q.val < 207 then
          if a == 0 then some (0, .right, 149) else some (1, .right, 183)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 254)

def zf318Trans_13 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          if a == 0 then some (0, .right, 150) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 208)
      else
        if q.val < 211 then
          if a == 0 then some (0, .right, 190) else some (1, .right, 209)
        else
          if a == 0 then some (0, .right, 150) else some (1, .right, 154)
    else
      if q.val < 214 then
        if q.val < 213 then
          if a == 0 then some (0, .right, 205) else some (1, .right, 168)
        else
          if a == 0 then some (0, .right, 163) else some (1, .right, 193)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 212) else some (1, .right, 253)
        else
          if a == 0 then some (0, .right, 205) else some (1, .right, 214)
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          if a == 0 then some (0, .right, 215) else some (1, .right, 156)
        else
          if a == 0 then some (0, .right, 211) else some (1, .right, 216)
      else
        if q.val < 219 then
          if a == 0 then some (0, .right, 217) else some (1, .right, 215)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 218)
    else
      if q.val < 222 then
        if q.val < 221 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 219)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 220)
      else
        if q.val < 223 then
          if a == 0 then some (0, .right, 166) else some (1, .right, 190)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 222)

def zf318Trans_14 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          if a == 0 then some (0, .right, 221) else some (1, .right, 223)
        else
          if a == 0 then some (0, .right, 224) else some (1, .right, 192)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 210) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 156) else some (1, .right, 226)
    else
      if q.val < 230 then
        if q.val < 229 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 151)
        else
          if a == 0 then some (0, .right, 228) else some (1, .right, 191)
      else
        if q.val < 231 then
          if a == 0 then some (0, .right, 151) else some (1, .right, 229)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 185)
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          if a == 0 then some (0, .right, 173) else some (1, .right, 149)
        else
          if a == 0 then some (0, .right, 232) else some (1, .right, 143)
      else
        if q.val < 235 then
          if a == 0 then some (0, .right, 233) else some (1, .right, 205)
        else
          if a == 0 then some (0, .right, 180) else some (1, .right, 234)
    else
      if q.val < 238 then
        if q.val < 237 then
          if a == 0 then some (0, .right, 231) else some (1, .right, 235)
        else
          if a == 0 then some (0, .right, 151) else some (1, .right, 212)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 205) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 238) else some (1, .right, 213)

def zf318Trans_15 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 239)
        else
          if a == 0 then some (0, .left, 284) else some (1, .right, 195)
      else
        if q.val < 243 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 198)
        else
          if a == 0 then some (0, .right, 241) else some (1, .right, 242)
    else
      if q.val < 246 then
        if q.val < 245 then
          if a == 0 then some (0, .right, 154) else some (1, .right, 243)
        else
          if a == 0 then some (0, .right, 240) else some (1, .right, 244)
      else
        if q.val < 247 then
          if a == 0 then some (0, .right, 161) else some (1, .right, 162)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 151)
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          if a == 0 then some (0, .right, 232) else some (1, .right, 247)
        else
          if a == 0 then some (0, .right, 248) else some (1, .right, 141)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 246) else some (1, .right, 249)
        else
          if a == 0 then some (0, .left, 245) else some (1, .left, 217)
    else
      if q.val < 254 then
        if q.val < 253 then
          if a == 0 then some (0, .right, 150) else some (1, .right, 151)
        else
          if a == 0 then some (0, .left, 208) else some (1, .left, 266)
      else
        if q.val < 255 then
          if a == 0 then some (0, .left, 211) else some (1, .right, 178)
        else
          if a == 0 then some (0, .right, 254) else some (1, .right, 178)

def zf318Trans_16 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          if a == 0 then some (0, .right, 253) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 251) else some (1, .right, 256)
      else
        if q.val < 259 then
          if a == 0 then some (0, .right, 247) else some (1, .right, 257)
        else
          if a == 0 then some (0, .right, 258) else some (1, .right, 156)
    else
      if q.val < 262 then
        if q.val < 261 then
          if a == 0 then some (0, .right, 259) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 250) else some (1, .right, 260)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 174) else some (1, .right, 261)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 262)
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          if a == 0 then some (0, .right, 263) else some (1, .right, 252)
        else
          if a == 0 then some (0, .right, 166) else some (1, .right, 213)
      else
        if q.val < 267 then
          if a == 0 then some (0, .right, 264) else some (1, .right, 265)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 266)
    else
      if q.val < 270 then
        if q.val < 269 then
          if a == 0 then some (0, .right, 186) else some (1, .right, 163)
        else
          if a == 0 then some (0, .right, 268) else some (1, .right, 195)
      else
        if q.val < 271 then
          if a == 0 then some (0, .right, 267) else some (1, .right, 269)
        else
          if a == 0 then some (0, .right, 245) else some (1, .right, 270)

def zf318Trans_17 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          if a == 0 then some (0, .right, 246) else some (1, .right, 235)
        else
          if a == 0 then some (0, .right, 272) else some (1, .right, 155)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 271) else some (1, .right, 273)
        else
          if a == 0 then some (0, .right, 236) else some (1, .right, 274)
    else
      if q.val < 278 then
        if q.val < 277 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 275)
        else
          if a == 0 then some (0, .right, 227) else some (1, .right, 276)
      else
        if q.val < 279 then
          if a == 0 then some (0, .right, 244) else some (1, .right, 192)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 278)
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          if a == 0 then some (0, .right, 192) else some (1, .left, 187)
        else
          if a == 0 then some (0, .right, 280) else some (1, .right, 280)
      else
        if q.val < 283 then
          if a == 0 then some (0, .right, 190) else some (1, .right, 281)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 282)
    else
      if q.val < 286 then
        if q.val < 285 then
          if a == 0 then some (0, .right, 279) else some (1, .right, 283)
        else
          if a == 0 then some (0, .right, 284) else some (1, .right, 156)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 237) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 228) else some (1, .left, 187)

def zf318Trans_18 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          if a == 0 then some (0, .right, 287) else some (1, .right, 287)
        else
          if a == 0 then some (0, .right, 286) else some (1, .right, 288)
      else
        if q.val < 291 then
          if a == 0 then some (0, .right, 289) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 277) else some (1, .right, 290)
    else
      if q.val < 294 then
        if q.val < 293 then
          if a == 0 then some (0, .right, 118) else some (1, .right, 106)
        else
          if a == 0 then some (0, .right, 71) else some (1, .right, 292)
      else
        if q.val < 295 then
          if a == 0 then some (0, .right, 293) else some (1, .right, 116)
        else
          if a == 0 then some (0, .right, 110) else some (1, .right, 294)
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          if a == 0 then some (0, .right, 291) else some (1, .right, 295)
        else
          if a == 0 then some (0, .right, 204) else some (1, .right, 296)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 203) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 172) else some (1, .right, 62)
    else
      if q.val < 302 then
        if q.val < 301 then
          if a == 0 then some (0, .right, 299) else some (1, .left, 204)
        else
          if a == 0 then some (0, .right, 184) else some (1, .right, 300)
      else
        if q.val < 303 then
          if a == 0 then some (0, .right, 300) else some (1, .right, 301)
        else
          if a == 0 then some (0, .right, 71) else some (1, .right, 302)

def zf318Trans_19 (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 311 then
    if q.val < 307 then
      if q.val < 305 then
        if a == 0 then some (0, .right, 298) else some (1, .right, 303)
      else
        if q.val < 306 then
          if a == 0 then some (0, .right, 189) else some (1, .right, 304)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 305)
    else
      if q.val < 309 then
        if q.val < 308 then
          if a == 0 then some (0, .right, 306) else some (1, .right, 179)
        else
          if a == 0 then some (0, .right, 181) else some (1, .right, 307)
      else
        if q.val < 310 then
          if a == 0 then some (0, .right, 171) else some (1, .right, 308)
        else
          if a == 0 then some (0, .right, 136) else some (1, .right, 309)
  else
    if q.val < 314 then
      if q.val < 312 then
        if a == 0 then some (0, .right, 131) else some (1, .right, 72)
      else
        if q.val < 313 then
          if a == 0 then some (0, .right, 198) else some (1, .right, 311)
        else
          if a == 0 then some (0, .right, 111) else some (1, .right, 312)
    else
      if q.val < 316 then
        if q.val < 315 then
          if a == 0 then some (0, .right, 313) else some (1, .right, 172)
        else
          if a == 0 then some (0, .right, 314) else some (1, .right, 77)
      else
        if q.val < 317 then
          if a == 0 then some (0, .right, 310) else some (1, .right, 315)
        else
          if a == 0 then some (0, .right, 73) else some (1, .right, 135)

def zf318Trans (q : Fin 318) (a : Fin 2) : Option (Fin 2 × Dir × Fin 318) :=
  if q.val < 160 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          zf318Trans_0 q a
        else
          zf318Trans_1 q a
      else
        if q.val < 48 then
          zf318Trans_2 q a
        else
          if q.val < 64 then
            zf318Trans_3 q a
          else
            zf318Trans_4 q a
    else
      if q.val < 112 then
        if q.val < 96 then
          zf318Trans_5 q a
        else
          zf318Trans_6 q a
      else
        if q.val < 128 then
          zf318Trans_7 q a
        else
          if q.val < 144 then
            zf318Trans_8 q a
          else
            zf318Trans_9 q a
  else
    if q.val < 240 then
      if q.val < 192 then
        if q.val < 176 then
          zf318Trans_10 q a
        else
          zf318Trans_11 q a
      else
        if q.val < 208 then
          zf318Trans_12 q a
        else
          if q.val < 224 then
            zf318Trans_13 q a
          else
            zf318Trans_14 q a
    else
      if q.val < 272 then
        if q.val < 256 then
          zf318Trans_15 q a
        else
          zf318Trans_16 q a
      else
        if q.val < 288 then
          zf318Trans_17 q a
        else
          if q.val < 304 then
            zf318Trans_18 q a
          else
            zf318Trans_19 q a


set_option maxHeartbeats 0 in
-- Exhaustive linear verification matching `zf318Rows` against the binary-tree dispatcher.
theorem zf318Rows_eq :
    zf318Rows = (List.finRange 318).map (fun q => [zf318Trans q 0, zf318Trans q 1]) := by
  decide

@[simp] theorem zf318Trans_eq (q : Fin 318) (a : Fin 2) :
    candM.transition q a = zf318Trans q a := by
  change listGetD (listGetD zf318Rows q.val []) a.val none = zf318Trans q a
  have hlen : q.val < zf318Rows.length := by
    rw [zf318Rows_eq]; simp
  rw [listGetD_eq_getElem_of_lt zf318Rows q.val [] hlen]
  have hrow : zf318Rows[q.val]'hlen = [zf318Trans q 0, zf318Trans q 1] := by
    simp [zf318Rows_eq]
  rw [hrow]
  rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases a with rfl | rfl <;> rfl

/-! ## 2. Fast 436-Step 5-State Bootstrap Verification -/

/-- The 26 states visited during the 436-step 5-state bootstrap. -/
inductive BootState where
  | b0 | b1 | b2 | b3 | b4 | b17 | b23 | b24 | b25
  | b45 | b49 | b50 | b51 | b52 | b53 | b54 | b55 | b56
  | b57 | b58 | b60 | b77 | b135 | b315 | b316 | b317
  deriving DecidableEq, Repr

/-- Embedding of `BootState` into `Fin 318`. -/
def stateOfBoot : BootState → Fin 318
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3 | .b4 => 4 | .b17 => 17
  | .b23 => 23 | .b24 => 24 | .b25 => 25 | .b45 => 45 | .b49 => 49 | .b50 => 50
  | .b51 => 51 | .b52 => 52 | .b53 => 53 | .b54 => 54 | .b55 => 55 | .b56 => 56
  | .b57 => 57 | .b58 => 58 | .b60 => 60 | .b77 => 77 | .b135 => 135 | .b315 => 315
  | .b316 => 316 | .b317 => 317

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
  | .b0, true => stepBootR .b2 true L R
  | .b1, false => stepBootL .b2 false L R
  | .b1, true => stepBootR .b0 true L R
  | .b2, false => stepBootL .b0 true L R
  | .b2, true => stepBootR .b3 false L R
  | .b3, false => stepBootL .b1 true L R
  | .b3, true => stepBootR .b4 false L R
  | .b4, false => stepBootL .b60 true L R
  | .b4, true => stepBootR .b3 true L R
  | .b17, false => none
  | .b17, true => stepBootL .b23 false L R
  | .b23, false => stepBootL .b24 false L R
  | .b23, true => none
  | .b24, false => stepBootL .b25 false L R
  | .b24, true => none
  | .b25, false => none
  | .b25, true => stepBootL .b58 false L R
  | .b45, false => stepBootR .b17 false L R
  | .b45, true => none
  | .b49, false => stepBootL .b50 false L R
  | .b49, true => stepBootL .b60 true L R
  | .b50, false => stepBootL .b51 false L R
  | .b50, true => stepBootL .b60 true L R
  | .b51, false => stepBootL .b52 false L R
  | .b51, true => none
  | .b52, false => stepBootL .b53 false L R
  | .b52, true => none
  | .b53, false => stepBootL .b54 false L R
  | .b53, true => none
  | .b54, false => stepBootL .b55 false L R
  | .b54, true => none
  | .b55, false => stepBootL .b56 false L R
  | .b55, true => none
  | .b56, false => stepBootR .b57 false L R
  | .b56, true => none
  | .b57, false => stepBootR .b57 false L R
  | .b57, true => stepBootR .b317 true L R
  | .b58, false => stepBootL .b60 true L R
  | .b58, true => stepBootL .b58 false L R
  | .b60, false => stepBootL .b49 false L R
  | .b60, true => stepBootL .b60 true L R
  | .b77, false => stepBootR .b45 false L R
  | .b77, true => none
  | .b135, false => none
  | .b135, true => stepBootR .b316 true L R
  | .b315, false => none
  | .b315, true => stepBootR .b77 true L R
  | .b316, false => none
  | .b316, true => stepBootR .b315 true L R
  | .b317, false => none
  | .b317, true => stepBootR .b135 true L R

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
    simp [stepFast, stateOfBoot, bitOfBool, zf318Trans_eq, zf318Trans,
      zf318Trans_0, zf318Trans_1, zf318Trans_2, zf318Trans_3, zf318Trans_4,
      zf318Trans_8, zf318Trans_19]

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

/-- Tape left-half at `t = 436` (`1` followed by nine `0`s). -/
def bootL436 : List Bool :=
  true :: List.replicate 9 false

/-- Tape right-half at `t = 436` (`0^8` followed by 11 zero register blocks minus trailing `0`). -/
def bootR436 : List Bool :=
  [false, false, false, false, false, false, false, false,
   true, false, true, false, true, false, true, false, true, false,
   true, false, true, false, true, false, true, false, true, false, true]

theorem boot_436 :
    runBoot 436 .b0 [] false [] = some (.b317, bootL436, false, bootR436) := by
  rfl

theorem bootCfg_eq_rootTape :
    cfgOfFast (317 : Fin 318) (bootL436.map bitOfBool) 0 (bootR436.map bitOfBool) =
      ⟨317, rootTape [] 9⟩ := by
  have hL : ListBlank.append (bootL436.map bitOfBool) default = LB01 := by
    have hmap : bootL436.map bitOfBool = 1 :: List.replicate 9 0 := by decide
    rw [hmap]
    simp only [ListBlank.append, append_replicate_zero_default]
  have hR_bits :
      bootR436.map bitOfBool ++ [0] =
        (List.replicate 8 (0 : Fin 2) ++
          ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs []) ++
          ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs (List.replicate 11 0) := by
    decide
  have hR : ListBlank.append (bootR436.map bitOfBool) default =
      (ListBlank.append (List.replicate 7 (0 : Fin 2) ++
        ConjectureMachines.Semantics.Riemann.Layer1.encodeRegs [])
        (ConjectureMachines.Semantics.Riemann.Layer1.regsTape (List.replicate 11 0))).cons 0 := by
    have h0 : ListBlank.append (bootR436.map bitOfBool) default =
        ListBlank.append (bootR436.map bitOfBool ++ [0]) default := by
      rw [ListBlank.append_assoc]
      simp [ListBlank.append]
    rw [h0, hR_bits]
    simp only [ConjectureMachines.Semantics.Riemann.Layer1.regsTape,
      ← ListBlank.append_assoc, List.append_assoc, List.replicate_succ, List.cons_append]
    rfl
  simp only [cfgOfFast, rootTape_eq (s := 7), hL, hR]

theorem boot_cand :
    nSteps candM 436 init = some ⟨317, rootTape [] 9⟩ := by
  rw [init_eq_cfgOfFast, nSteps_of_runFast]
  have h0 : (0 : Fin 318) = stateOfBoot .b0 := rfl
  have hL : ([] : List (Fin 2)) = [].map bitOfBool := rfl
  have hh : (0 : Fin 2) = bitOfBool false := rfl
  have hrun := runFast_of_runBoot 436 (q := .b0) (L := []) (h := false) (R := []) boot_436
  rw [h0, hL, hh, hrun, Option.map_some]
  exact congrArg some bootCfg_eq_rootTape

/-! ## 3. Exact `(3, 1)` Sliding-Window Bounce Bisimulation (`zf343` ↔ `zf_318`) -/

def validMask343_0 (q : Fin 343) : Nat :=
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
          4109432048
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
          4042322160
      else
        if q.val < 15 then
          4279234575
        else
          4042322160

def validMask343_1 (q : Fin 343) : Nat :=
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
          4043309055
      else
        if q.val < 31 then
          4042325760
        else
          4043305200

def validMask343_2 (q : Fin 343) : Nat :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          4042325760
        else
          4294967280
      else
        if q.val < 35 then
          4293980400
        else
          986880
    else
      if q.val < 38 then
        if q.val < 37 then
          4278193920
        else
          268374000
      else
        if q.val < 39 then
          4293918720
        else
          4026593535
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          4293984000
        else
          4279238655
      else
        if q.val < 43 then
          4294963200
        else
          4294967295
    else
      if q.val < 46 then
        if q.val < 45 then
          4293984000
        else
          4294967295
      else
        if q.val < 47 then
          4294967280
        else
          16777215

def validMask343_3 (q : Fin 343) : Nat :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          4293984000
        else
          1431655765
      else
        if q.val < 51 then
          1431655765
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
          51315471
      else
        if q.val < 59 then
          1431655765
        else
          1431655765
    else
      if q.val < 62 then
        if q.val < 61 then
          4294967295
        else
          1414812756
      else
        if q.val < 63 then
          1145062464
        else
          4026593280

def validMask343_4 (q : Fin 343) : Nat :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          15728880
        else
          4026593280
      else
        if q.val < 67 then
          252641295
        else
          983055
    else
      if q.val < 70 then
        if q.val < 69 then
          240
        else
          3840
      else
        if q.val < 71 then
          61440
        else
          15728880
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          61440
        else
          252641280
      else
        if q.val < 75 then
          4026531840
        else
          3840
    else
      if q.val < 78 then
        if q.val < 77 then
          983040
        else
          15728640
      else
        if q.val < 79 then
          61440
        else
          4026531840

def validMask343_5 (q : Fin 343) : Nat :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          4026531840
        else
          251658240
      else
        if q.val < 83 then
          15728640
        else
          4293984240
    else
      if q.val < 86 then
        if q.val < 85 then
          251723535
        else
          252645135
      else
        if q.val < 87 then
          15728880
        else
          61440
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          251658240
        else
          4042322160
      else
        if q.val < 91 then
          4026593520
        else
          251662080
    else
      if q.val < 94 then
        if q.val < 93 then
          15728640
        else
          15728640
      else
        if q.val < 95 then
          15728880
        else
          3840

def validMask343_6 (q : Fin 343) : Nat :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          61440
        else
          983055
      else
        if q.val < 99 then
          252645135
        else
          15728640
    else
      if q.val < 102 then
        if q.val < 101 then
          4026593520
        else
          4026593280
      else
        if q.val < 103 then
          4042321920
        else
          4042260480
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          983040
        else
          3840
      else
        if q.val < 107 then
          15728640
        else
          15728640
    else
      if q.val < 110 then
        if q.val < 109 then
          251662080
        else
          61440
      else
        if q.val < 111 then
          251658240
        else
          15728880

def validMask343_7 (q : Fin 343) : Nat :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          4042260720
        else
          251658240
      else
        if q.val < 115 then
          3855
        else
          15
    else
      if q.val < 118 then
        if q.val < 117 then
          240
        else
          251658240
      else
        if q.val < 119 then
          15728640
        else
          4042321920
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          4026593280
        else
          4026597360
      else
        if q.val < 123 then
          4042321920
        else
          4042322160
    else
      if q.val < 126 then
        if q.val < 125 then
          4026593280
        else
          251658240
      else
        if q.val < 127 then
          4026593520
        else
          4042322160

def validMask343_8 (q : Fin 343) : Nat :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          251658240
        else
          15728880
      else
        if q.val < 131 then
          61440
        else
          4042322160
    else
      if q.val < 134 then
        if q.val < 133 then
          267387120
        else
          983055
      else
        if q.val < 135 then
          240
        else
          251658240
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          15728640
        else
          15
      else
        if q.val < 139 then
          251658240
        else
          61440
    else
      if q.val < 142 then
        if q.val < 141 then
          252641295
        else
          3840
      else
        if q.val < 143 then
          61440
        else
          240

def validMask343_9 (q : Fin 343) : Nat :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          983040
        else
          15
      else
        if q.val < 147 then
          252706815
        else
          15
    else
      if q.val < 150 then
        if q.val < 149 then
          4294905855
        else
          983040
      else
        if q.val < 151 then
          15728640
        else
          251662080
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          4042322160
        else
          4294967295
      else
        if q.val < 155 then
          268374015
        else
          4042322160
    else
      if q.val < 158 then
        if q.val < 157 then
          4042326015
        else
          4042321920
      else
        if q.val < 159 then
          15790080
        else
          3840

def validMask343_10 (q : Fin 343) : Nat :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          252645135
        else
          268374000
      else
        if q.val < 163 then
          252645135
        else
          4294967295
    else
      if q.val < 166 then
        if q.val < 165 then
          61440
        else
          240
      else
        if q.val < 167 then
          15
        else
          240
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          983040
        else
          4042322160
      else
        if q.val < 171 then
          4294963215
        else
          252645120
    else
      if q.val < 174 then
        if q.val < 173 then
          4293918960
        else
          1048320
      else
        if q.val < 175 then
          4293984255
        else
          267386880

def validMask343_11 (q : Fin 343) : Nat :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          3840
        else
          251662095
      else
        if q.val < 179 then
          4042321920
        else
          4042260720
    else
      if q.val < 182 then
        if q.val < 181 then
          61440
        else
          15728640
      else
        if q.val < 183 then
          3840
        else
          4043305215
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          4042260735
        else
          4294905615
      else
        if q.val < 187 then
          251662095
        else
          16773360
    else
      if q.val < 190 then
        if q.val < 189 then
          16711935
        else
          983040
      else
        if q.val < 191 then
          4279176975
        else
          4043309055

def validMask343_12 (q : Fin 343) : Nat :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          251658240
        else
          983040
      else
        if q.val < 195 then
          986895
        else
          252645120
    else
      if q.val < 198 then
        if q.val < 197 then
          3840
        else
          4027514895
      else
        if q.val < 199 then
          61440
        else
          15728640
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          3840
        else
          252641280
      else
        if q.val < 203 then
          65280
        else
          252645120
    else
      if q.val < 206 then
        if q.val < 205 then
          4042260720
        else
          4279238400
      else
        if q.val < 207 then
          251662080
        else
          4042260480

def validMask343_13 (q : Fin 343) : Nat :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          61440
        else
          15728640
      else
        if q.val < 211 then
          251658240
        else
          986880
    else
      if q.val < 214 then
        if q.val < 213 then
          251658240
        else
          4026531840
      else
        if q.val < 215 then
          61440
        else
          240
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          983040
        else
          252645120
      else
        if q.val < 219 then
          4279176960
        else
          251662095
    else
      if q.val < 222 then
        if q.val < 221 then
          15728640
        else
          251658240
      else
        if q.val < 223 then
          4026531840
        else
          4026531840

def validMask343_14 (q : Fin 343) : Nat :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          61440
        else
          15728640
      else
        if q.val < 227 then
          3840
        else
          983040
    else
      if q.val < 230 then
        if q.val < 229 then
          251723760
        else
          4026593280
      else
        if q.val < 231 then
          4026593280
        else
          4042260480
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          4026535680
        else
          15728640
      else
        if q.val < 235 then
          251658240
        else
          4026531840
    else
      if q.val < 238 then
        if q.val < 237 then
          61440
        else
          240
      else
        if q.val < 239 then
          983040
        else
          4026531840

def validMask343_15 (q : Fin 343) : Nat :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          61440
        else
          15728640
      else
        if q.val < 243 then
          251658240
        else
          4026593280
    else
      if q.val < 246 then
        if q.val < 245 then
          61440
        else
          240
      else
        if q.val < 247 then
          15
        else
          252645120
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          240
        else
          15
      else
        if q.val < 251 then
          240
        else
          983040
    else
      if q.val < 254 then
        if q.val < 253 then
          983040
        else
          251658240
      else
        if q.val < 255 then
          61440
        else
          15728640

def validMask343_16 (q : Fin 343) : Nat :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          251658240
        else
          15728655
      else
        if q.val < 259 then
          3840
        else
          240
    else
      if q.val < 262 then
        if q.val < 261 then
          15
        else
          251662080
      else
        if q.val < 263 then
          4026593280
        else
          15790080
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          4080
        else
          983040
      else
        if q.val < 267 then
          240
        else
          983040
    else
      if q.val < 270 then
        if q.val < 269 then
          15728655
        else
          3840
      else
        if q.val < 271 then
          15728640
        else
          251658240

def validMask343_17 (q : Fin 343) : Nat :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          3840
        else
          15728640
      else
        if q.val < 275 then
          251658240
        else
          251658240
    else
      if q.val < 278 then
        if q.val < 277 then
          4026531840
        else
          61440
      else
        if q.val < 279 then
          240
        else
          983040
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          251658240
        else
          4026531840
      else
        if q.val < 283 then
          61440
        else
          240
    else
      if q.val < 286 then
        if q.val < 285 then
          983040
        else
          3840
      else
        if q.val < 287 then
          61440
        else
          15728640

def validMask343_18 (q : Fin 343) : Nat :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          3840
        else
          251658240
      else
        if q.val < 291 then
          61440
        else
          15728640
    else
      if q.val < 294 then
        if q.val < 293 then
          251658240
        else
          251658240
      else
        if q.val < 295 then
          4026531840
        else
          4026531840
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          4026531840
        else
          61440
      else
        if q.val < 299 then
          240
        else
          983040
    else
      if q.val < 302 then
        if q.val < 301 then
          240
        else
          983040
      else
        if q.val < 303 then
          251658240
        else
          4026531840

def validMask343_19 (q : Fin 343) : Nat :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          4026531840
        else
          61440
      else
        if q.val < 307 then
          15728640
        else
          3840
    else
      if q.val < 310 then
        if q.val < 309 then
          240
        else
          983040
      else
        if q.val < 311 then
          3840
        else
          61440
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          15728640
        else
          3840
      else
        if q.val < 315 then
          15728640
        else
          251658240
    else
      if q.val < 318 then
        if q.val < 317 then
          15728640
        else
          251658240
      else
        if q.val < 319 then
          4026531840
        else
          4026531840

def validMask343_20 (q : Fin 343) : Nat :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          61440
        else
          15728640
      else
        if q.val < 323 then
          251658240
        else
          252641280
    else
      if q.val < 326 then
        if q.val < 325 then
          251658240
        else
          4026531840
      else
        if q.val < 327 then
          4026531840
        else
          4026531840
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          4026531840
        else
          61440
      else
        if q.val < 331 then
          15728640
        else
          251658240
    else
      if q.val < 334 then
        if q.val < 333 then
          4026531840
        else
          61440
      else
        if q.val < 335 then
          15728640
        else
          251658240

def validMask343_21 (q : Fin 343) : Nat :=
  if q.val < 339 then
    if q.val < 337 then
      61440
    else
      if q.val < 338 then
        240
      else
        983040
  else
    if q.val < 341 then
      if q.val < 340 then
        251658240
      else
        4026531840
    else
      if q.val < 342 then
        4026531840
      else
        240

def validMask343 (q : Fin 343) : Nat :=
  if q.val < 176 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          validMask343_0 q
        else
          validMask343_1 q
      else
        if q.val < 48 then
          validMask343_2 q
        else
          if q.val < 64 then
            validMask343_3 q
          else
            validMask343_4 q
    else
      if q.val < 128 then
        if q.val < 96 then
          validMask343_5 q
        else
          if q.val < 112 then
            validMask343_6 q
          else
            validMask343_7 q
      else
        if q.val < 144 then
          validMask343_8 q
        else
          if q.val < 160 then
            validMask343_9 q
          else
            validMask343_10 q
  else
    if q.val < 256 then
      if q.val < 208 then
        if q.val < 192 then
          validMask343_11 q
        else
          validMask343_12 q
      else
        if q.val < 224 then
          validMask343_13 q
        else
          if q.val < 240 then
            validMask343_14 q
          else
            validMask343_15 q
    else
      if q.val < 304 then
        if q.val < 272 then
          validMask343_16 q
        else
          if q.val < 288 then
            validMask343_17 q
          else
            validMask343_18 q
      else
        if q.val < 320 then
          validMask343_19 q
        else
          if q.val < 336 then
            validMask343_20 q
          else
            validMask343_21 q

def mapState343_0 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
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

def mapState343_1 (q : Fin 343) (_l0 h : Fin 2) : Fin 318 :=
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
          if h == 0 then 21 else 17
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

def mapState343_2 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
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

def mapState343_3 (q : Fin 343) (l0 h : Fin 2) : Fin 318 :=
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
          58
        else
          59
    else
      if q.val < 62 then
        if q.val < 61 then
          60
        else
          if h == 0 then 35 else 102
      else
        if q.val < 63 then
          if l0 == 0 then 67 else 97
        else
          61

def mapState343_4 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          62
        else
          63
      else
        if q.val < 67 then
          64
        else
          65
    else
      if q.val < 70 then
        if q.val < 69 then
          66
        else
          67
      else
        if q.val < 71 then
          68
        else
          69
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          70
        else
          71
      else
        if q.val < 75 then
          72
        else
          73
    else
      if q.val < 78 then
        if q.val < 77 then
          74
        else
          75
      else
        if q.val < 79 then
          76
        else
          77

def mapState343_5 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          78
        else
          79
      else
        if q.val < 83 then
          80
        else
          81
    else
      if q.val < 86 then
        if q.val < 85 then
          82
        else
          83
      else
        if q.val < 87 then
          84
        else
          85
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          86
        else
          87
      else
        if q.val < 91 then
          88
        else
          89
    else
      if q.val < 94 then
        if q.val < 93 then
          90
        else
          91
      else
        if q.val < 95 then
          92
        else
          93

def mapState343_6 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          94
        else
          95
      else
        if q.val < 99 then
          96
        else
          97
    else
      if q.val < 102 then
        if q.val < 101 then
          98
        else
          99
      else
        if q.val < 103 then
          100
        else
          101
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          102
        else
          103
      else
        if q.val < 107 then
          104
        else
          111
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

def mapState343_7 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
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
          133

def mapState343_8 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          124
        else
          125
      else
        if q.val < 131 then
          126
        else
          127
    else
      if q.val < 134 then
        if q.val < 133 then
          128
        else
          129
      else
        if q.val < 135 then
          130
        else
          131
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          132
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
          140
        else
          138

def mapState343_9 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          139
        else
          140
      else
        if q.val < 147 then
          141
        else
          142
    else
      if q.val < 150 then
        if q.val < 149 then
          143
        else
          144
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
          150
    else
      if q.val < 158 then
        if q.val < 157 then
          151
        else
          168
      else
        if q.val < 159 then
          153
        else
          152

def mapState343_10 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          153
        else
          154
      else
        if q.val < 163 then
          155
        else
          156
    else
      if q.val < 166 then
        if q.val < 165 then
          251
        else
          157
      else
        if q.val < 167 then
          158
        else
          152
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          159
        else
          160
      else
        if q.val < 171 then
          161
        else
          162
    else
      if q.val < 174 then
        if q.val < 173 then
          163
        else
          164
      else
        if q.val < 175 then
          165
        else
          166

def mapState343_11 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          167
        else
          168
      else
        if q.val < 179 then
          178
        else
          198
    else
      if q.val < 182 then
        if q.val < 181 then
          169
        else
          170
      else
        if q.val < 183 then
          171
        else
          172
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          173
        else
          174
      else
        if q.val < 187 then
          175
        else
          176
    else
      if q.val < 190 then
        if q.val < 189 then
          177
        else
          178
      else
        if q.val < 191 then
          179
        else
          180

def mapState343_12 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          181
        else
          182
      else
        if q.val < 195 then
          183
        else
          184
    else
      if q.val < 198 then
        if q.val < 197 then
          185
        else
          186
      else
        if q.val < 199 then
          187
        else
          188
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          189
        else
          190
      else
        if q.val < 203 then
          191
        else
          192
    else
      if q.val < 206 then
        if q.val < 205 then
          182
        else
          193
      else
        if q.val < 207 then
          194
        else
          195

def mapState343_13 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          241
        else
          196
      else
        if q.val < 211 then
          197
        else
          198
    else
      if q.val < 214 then
        if q.val < 213 then
          199
        else
          200
      else
        if q.val < 215 then
          201
        else
          202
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
          150
    else
      if q.val < 222 then
        if q.val < 221 then
          183
        else
          206
      else
        if q.val < 223 then
          254
        else
          207

def mapState343_14 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          208
        else
          209
      else
        if q.val < 227 then
          210
        else
          211
    else
      if q.val < 230 then
        if q.val < 229 then
          212
        else
          213
      else
        if q.val < 231 then
          253
        else
          214
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          215
        else
          216
      else
        if q.val < 235 then
          217
        else
          218
    else
      if q.val < 238 then
        if q.val < 237 then
          219
        else
          220
      else
        if q.val < 239 then
          221
        else
          190

def mapState343_15 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          222
        else
          223
      else
        if q.val < 243 then
          224
        else
          192
    else
      if q.val < 246 then
        if q.val < 245 then
          225
        else
          226
      else
        if q.val < 247 then
          227
        else
          228
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          229
        else
          230
      else
        if q.val < 251 then
          185
        else
          231
    else
      if q.val < 254 then
        if q.val < 253 then
          232
        else
          233
      else
        if q.val < 255 then
          234
        else
          235

def mapState343_16 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          236
        else
          237
      else
        if q.val < 259 then
          238
        else
          239
    else
      if q.val < 262 then
        if q.val < 261 then
          240
        else
          241
      else
        if q.val < 263 then
          242
        else
          243
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          244
        else
          245
      else
        if q.val < 267 then
          162
        else
          246
    else
      if q.val < 270 then
        if q.val < 269 then
          247
        else
          248
      else
        if q.val < 271 then
          249
        else
          250

def mapState343_17 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          251
        else
          252
      else
        if q.val < 275 then
          253
        else
          254
    else
      if q.val < 278 then
        if q.val < 277 then
          255
        else
          256
      else
        if q.val < 279 then
          257
        else
          258
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          259
        else
          260
      else
        if q.val < 283 then
          261
        else
          262
    else
      if q.val < 286 then
        if q.val < 285 then
          263
        else
          264
      else
        if q.val < 287 then
          265
        else
          266

def mapState343_18 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          267
        else
          268
      else
        if q.val < 291 then
          269
        else
          270
    else
      if q.val < 294 then
        if q.val < 293 then
          271
        else
          272
      else
        if q.val < 295 then
          155
        else
          273
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          274
        else
          275
      else
        if q.val < 299 then
          276
        else
          277
    else
      if q.val < 302 then
        if q.val < 301 then
          278
        else
          279
      else
        if q.val < 303 then
          280
        else
          280

def mapState343_19 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          281
        else
          282
      else
        if q.val < 307 then
          283
        else
          284
    else
      if q.val < 310 then
        if q.val < 309 then
          285
        else
          286
      else
        if q.val < 311 then
          287
        else
          287
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          288
        else
          289
      else
        if q.val < 315 then
          290
        else
          291
    else
      if q.val < 318 then
        if q.val < 317 then
          292
        else
          293
      else
        if q.val < 319 then
          294
        else
          295

def mapState343_20 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          296
        else
          297
      else
        if q.val < 323 then
          298
        else
          299
    else
      if q.val < 326 then
        if q.val < 325 then
          300
        else
          300
      else
        if q.val < 327 then
          301
        else
          302
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          303
        else
          304
      else
        if q.val < 331 then
          305
        else
          306
    else
      if q.val < 334 then
        if q.val < 333 then
          307
        else
          308
      else
        if q.val < 335 then
          309
        else
          310

def mapState343_21 (q : Fin 343) (_l0 _h : Fin 2) : Fin 318 :=
  if q.val < 339 then
    if q.val < 337 then
      311
    else
      if q.val < 338 then
        312
      else
        313
  else
    if q.val < 341 then
      if q.val < 340 then
        314
      else
        315
    else
      if q.val < 342 then
        316
      else
        317

def mapState343 (q : Fin 343) (l0 h : Fin 2) : Fin 318 :=
  if q.val < 176 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          mapState343_0 q l0 h
        else
          mapState343_1 q l0 h
      else
        if q.val < 48 then
          mapState343_2 q l0 h
        else
          if q.val < 64 then
            mapState343_3 q l0 h
          else
            mapState343_4 q l0 h
    else
      if q.val < 128 then
        if q.val < 96 then
          mapState343_5 q l0 h
        else
          if q.val < 112 then
            mapState343_6 q l0 h
          else
            mapState343_7 q l0 h
      else
        if q.val < 144 then
          mapState343_8 q l0 h
        else
          if q.val < 160 then
            mapState343_9 q l0 h
          else
            mapState343_10 q l0 h
  else
    if q.val < 256 then
      if q.val < 208 then
        if q.val < 192 then
          mapState343_11 q l0 h
        else
          mapState343_12 q l0 h
      else
        if q.val < 224 then
          mapState343_13 q l0 h
        else
          if q.val < 240 then
            mapState343_14 q l0 h
          else
            mapState343_15 q l0 h
    else
      if q.val < 304 then
        if q.val < 272 then
          mapState343_16 q l0 h
        else
          if q.val < 288 then
            mapState343_17 q l0 h
          else
            mapState343_18 q l0 h
      else
        if q.val < 320 then
          mapState343_19 q l0 h
        else
          if q.val < 336 then
            mapState343_20 q l0 h
          else
            mapState343_21 q l0 h


def validWin343 (q : Fin 343) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  let idx := l2.val * 16 + l1.val * 8 + l0.val * 4 + h.val * 2 + r0.val
  ((validMask343 q >>> idx) &&& 1) == 1

/-- Local 5-cell window configuration `(q, pos, c0, c1, c2, c3, c4)` for simulating 1..3-step
local bounces of `zf_318` without ever reading outside `{l2, l1, l0, h, r0}`. -/
abbrev WinCfg := Fin 318 × Fin 5 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

def mkWinTape (L3 R1 : ListBlank (Fin 2)) (pos : Fin 5)
    (c0 c1 c2 c3 c4 : Fin 2) : Tape (Fin 2) :=
  match pos.val with
  | 0 => ⟨c0, L3, (((R1.cons c4).cons c3).cons c2).cons c1⟩
  | 1 => ⟨c1, L3.cons c0, ((R1.cons c4).cons c3).cons c2⟩
  | 2 => ⟨c2, (L3.cons c0).cons c1, (R1.cons c4).cons c3⟩
  | 3 => ⟨c3, ((L3.cons c0).cons c1).cons c2, R1.cons c4⟩
  | _ => ⟨c4, (((L3.cons c0).cons c1).cons c2).cons c3, R1⟩

def cfgOfWin (L3 R1 : ListBlank (Fin 2)) (cfg : WinCfg) : Cfg 318 2 :=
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

def stepWin318 (cfg : WinCfg) : Option WinCfg :=
  let (q, pos, c0, c1, c2, c3, c4) := cfg
  match pos.val with
  | 0 =>
    match zf318Trans q c0 with
    | some (w, .right, q') => some (q', 1, w, c1, c2, c3, c4)
    | _ => none
  | 1 =>
    match zf318Trans q c1 with
    | some (w, .left, q') => some (q', 0, c0, w, c2, c3, c4)
    | some (w, .right, q') => some (q', 2, c0, w, c2, c3, c4)
    | none => none
  | 2 =>
    match zf318Trans q c2 with
    | some (w, .left, q') => some (q', 1, c0, c1, w, c3, c4)
    | some (w, .right, q') => some (q', 3, c0, c1, w, c3, c4)
    | none => none
  | 3 =>
    match zf318Trans q c3 with
    | some (w, .left, q') => some (q', 2, c0, c1, c2, w, c4)
    | some (w, .right, q') => some (q', 4, c0, c1, c2, w, c4)
    | none => none
  | _ =>
    match zf318Trans q c4 with
    | some (w, .left, q') => some (q', 3, c0, c1, c2, c3, w)
    | _ => none

theorem stepWin318_sound (L3 R1 : ListBlank (Fin 2)) (cfg cfg' : WinCfg)
    (hs : stepWin318 cfg = some cfg') :
    step candM (cfgOfWin L3 R1 cfg) = some (cfgOfWin L3 R1 cfg') := by
  rcases cfg with ⟨q, ⟨p, hp⟩, c0, c1, c2, c3, c4⟩
  match p with
  | 0 =>
    simp only [stepWin318] at hs
    rcases htr : zf318Trans q c0 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left => cases hs
      | right =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf318Trans_eq, htr, Tape.write, Tape.move]
  | 1 =>
    simp only [stepWin318] at hs
    rcases htr : zf318Trans q c1 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf318Trans_eq, htr, Tape.write, Tape.move]
  | 2 =>
    simp only [stepWin318] at hs
    rcases htr : zf318Trans q c2 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf318Trans_eq, htr, Tape.write, Tape.move]
  | 3 =>
    simp only [stepWin318] at hs
    rcases htr : zf318Trans q c3 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf318Trans_eq, htr, Tape.write, Tape.move]
  | 4 =>
    simp only [stepWin318] at hs
    rcases htr : zf318Trans q c4 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf318Trans_eq, htr, Tape.write, Tape.move]
      | right => cases hs
  | _ + 5 => exfalso; omega

def reachesWin318 : ℕ → WinCfg → WinCfg → Bool
  | 0, _, _ => false
  | fuel + 1, cur, tgt =>
    match stepWin318 cur with
    | none => false
    | some nxt => if nxt == tgt then true else reachesWin318 fuel nxt tgt

theorem reachesWin318_sound (L3 R1 : ListBlank (Fin 2)) (fuel : ℕ) (cur tgt : WinCfg)
    (hr : reachesWin318 fuel cur tgt = true) :
    Relation.TransGen (fun a b => step candM a = some b)
      (cfgOfWin L3 R1 cur) (cfgOfWin L3 R1 tgt) := by
  induction fuel generalizing cur with
  | zero => simp [reachesWin318] at hr
  | succ fuel ih =>
    simp only [reachesWin318] at hr
    rcases hs : stepWin318 cur with _ | nxt
    · rw [hs] at hr; cases hr
    · rw [hs] at hr
      have hstep := stepWin318_sound L3 R1 cur nxt hs
      by_cases heq : nxt = tgt
      · subst heq; exact Relation.TransGen.single hstep
      · have hne : (nxt == tgt) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
        exact Relation.TransGen.head hstep (ih nxt hr)

def checkWin343 (q : Fin 343) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  if !validWin343 q l2 l1 l0 h r0 then true
  else
    let qf := mapState343 q l0 h
    match zf343Trans q h with
    | none => (zf318Trans qf h).isNone
    | some (w, .left, q') =>
      validWin343 q' 0 l2 l1 l0 w &&
      validWin343 q' 1 l2 l1 l0 w &&
      reachesWin318 5 (qf, 3, l2, l1, l0, h, r0) (mapState343 q' l1 l0, 2, l2, l1, l0, w, r0)
    | some (w, .right, q') =>
      validWin343 q' l1 l0 w r0 0 &&
      validWin343 q' l1 l0 w r0 1 &&
      reachesWin318 5 (qf, 3, l2, l1, l0, h, r0) (mapState343 q' w r0, 4, l2, l1, l0, w, r0)

def checkState343 (q : Fin 343) : Bool :=
  let chkB (f : Fin 2 → Bool) := f 0 && f 1
  chkB fun l2 => chkB fun l1 => chkB fun l0 => chkB fun h => chkB fun r0 =>
    checkWin343 q l2 l1 l0 h r0

def allBelow343 (p : Fin 343 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 343 then p ⟨n, h⟩ else true) && allBelow343 p n

theorem of_allBelow343 {p : Fin 343 → Bool} (h : allBelow343 p 343 = true) (q : Fin 343) :
    p q = true := by
  have aux : ∀ m, allBelow343 p m = true → ∀ j : Fin 343, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow343, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 343 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 343 h q q.isLt

set_option maxHeartbeats 0 in
-- Exhaustive kernel verification over all 343 states and 32 local `(3, 1)` tape windows.
theorem checkState343_all : allBelow343 checkState343 343 = true := by
  rfl

theorem checkWin343_true (q : Fin 343) (l2 l1 l0 h r0 : Fin 2) :
    checkWin343 q l2 l1 l0 h r0 = true := by
  have hq := of_allBelow343 checkState343_all q
  dsimp only [checkState343] at hq
  have h01 : ∀ {f : Fin 2 → Bool}, (f 0 && f 1) = true → ∀ b : Fin 2, f b = true := by
    intro f hf b
    simp only [Bool.and_eq_true] at hf
    rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases b with rfl | rfl
    · exact hf.1
    · exact hf.2
  have h1 := h01 (f := fun l2 =>
    (((checkWin343 q l2 0 0 0 0 && checkWin343 q l2 0 0 0 1) &&
      (checkWin343 q l2 0 0 1 0 && checkWin343 q l2 0 0 1 1)) &&
     ((checkWin343 q l2 0 1 0 0 && checkWin343 q l2 0 1 0 1) &&
      (checkWin343 q l2 0 1 1 0 && checkWin343 q l2 0 1 1 1))) &&
    (((checkWin343 q l2 1 0 0 0 && checkWin343 q l2 1 0 0 1) &&
      (checkWin343 q l2 1 0 1 0 && checkWin343 q l2 1 0 1 1)) &&
     ((checkWin343 q l2 1 1 0 0 && checkWin343 q l2 1 1 0 1) &&
      (checkWin343 q l2 1 1 1 0 && checkWin343 q l2 1 1 1 1)))) hq l2
  have h2 := h01 (f := fun l1 =>
    ((checkWin343 q l2 l1 0 0 0 && checkWin343 q l2 l1 0 0 1) &&
     (checkWin343 q l2 l1 0 1 0 && checkWin343 q l2 l1 0 1 1)) &&
    ((checkWin343 q l2 l1 1 0 0 && checkWin343 q l2 l1 1 0 1) &&
     (checkWin343 q l2 l1 1 1 0 && checkWin343 q l2 l1 1 1 1))) h1 l1
  have h3 := h01 (f := fun l0 =>
    (checkWin343 q l2 l1 l0 0 0 && checkWin343 q l2 l1 l0 0 1) &&
    (checkWin343 q l2 l1 l0 1 0 && checkWin343 q l2 l1 l0 1 1)) h2 l0
  have h4 := h01 (f := fun h => checkWin343 q l2 l1 l0 h 0 && checkWin343 q l2 l1 l0 h 1) h3 h
  exact h01 (f := fun r0 => checkWin343 q l2 l1 l0 h r0) h4 r0

def Rel318 (c₁ : Cfg 343 2) (c₂ : Cfg 318 2) : Prop :=
  validWin343 c₁.state c₁.tape.left.tail.tail.head c₁.tape.left.tail.head
    c₁.tape.left.head c₁.tape.head c₁.tape.right.head = true ∧
  c₂ = ⟨mapState343 c₁.state c₁.tape.left.head c₁.tape.head, c₁.tape⟩

theorem respects318 : Respects (step zf343) (step candM) Rel318 := by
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
  have hchk := checkWin343_true q l2 l1 l0 h r0
  simp only [checkWin343, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [step, zf343]
  rcases htr : zf343Trans q h with _ | ⟨w, d, q'⟩
  · rw [htr] at hchk
    simp only [Option.isNone_iff_eq_none] at hchk
    change (candM.transition (mapState343 q l0 h) h).map _ = none
    rw [zf318Trans_eq, hchk]
    rfl
  · rw [htr] at hchk
    cases d with
    | left =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hv0, hv1⟩, hreach⟩ := hchk
      have hreach' := reachesWin318_sound L3 R1 5 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState343 q l0 h, 3, l2, l1, l0, h, r0) =
          ⟨mapState343 q l0 h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .left = mkWinTape L3 R1 2 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState343 q' l1 l0, 2, l2, l1, l0, w, r0) =
          ⟨mapState343 q' ((T.write w).move .left).left.head ((T.write w).move .left).head,
            (T.write w).move .left⟩ := by
        simp only [cfgOfWin, htgt_tape, mkWinTape, Fin.val_two, ListBlank.head_cons]
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState343 q' ((T.write w).move .left).left.head ((T.write w).move .left).head,
        (T.write w).move .left⟩, ⟨?_, rfl⟩, hreach'⟩
      dsimp only
      rw [htgt_tape]
      simp only [mkWinTape, Fin.val_two, ListBlank.head_cons, ListBlank.tail_cons]
      rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases L3.head with hL3 | hL3
      · rw [hL3]; exact hv0
      · rw [hL3]; exact hv1
    | right =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hv0, hv1⟩, hreach⟩ := hchk
      have hreach' := reachesWin318_sound L3 R1 5 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState343 q l0 h, 3, l2, l1, l0, h, r0) =
          ⟨mapState343 q l0 h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .right = mkWinTape L3 R1 4 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState343 q' w r0, 4, l2, l1, l0, w, r0) =
          ⟨mapState343 q' ((T.write w).move .right).left.head ((T.write w).move .right).head,
            (T.write w).move .right⟩ := by
        simp only [cfgOfWin, htgt_tape, mkWinTape, ListBlank.head_cons]
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState343 q' ((T.write w).move .right).left.head ((T.write w).move .right).head,
        (T.write w).move .right⟩, ⟨?_, rfl⟩, hreach'⟩
      dsimp only
      rw [htgt_tape]
      simp only [mkWinTape, ListBlank.head_cons, ListBlank.tail_cons]
      rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases R1.head with hR1 | hR1
      · rw [hR1]; exact hv0
      · rw [hR1]; exact hv1

/-! ## 4. Halting Equivalence (`Halts zf_318 ↔ Halts zf_320`) -/

theorem rel_root : Rel318 ⟨342, rootTape [] 9⟩ ⟨317, rootTape [] 9⟩ := by
  have htape := rootTape_eq [] 7
  refine ⟨?_, ?_⟩
  · rw [htape]
    simp only [Tape.mk', LB01, ListBlank.head_cons, ListBlank.tail_cons]
    decide
  · rw [htape]
    rfl

theorem candidate_equivalent : Halts candidate ↔ Halts reference := by
  change (eval (step candM) init).Dom ↔ (eval (step refM) init).Dom
  rw [nSteps_eval_dom boot_cand]
  rw [tr_eval_dom' respects318 rel_root]
  rw [zf343_halts_from_root9_iff_zf393RegHalts (pre := [])]
  rw [← ConjectureMachines.Zf393.Layer1.halts_zf393_iff_zf393RegHalts]
  exact (Zf320.candidate_equivalent.trans
    (Zf327.candidate_equivalent.trans
      (Zf335.candidate_equivalent.trans
        (Zf341.candidate_equivalent.trans
          (Zf359.candidate_equivalent.trans
            (Zf364.candidate_equivalent.trans
              (Zf376.candidate_equivalent.trans
                (Zf379.candidate_equivalent.trans
                  Zf380.candidate_equivalent)))))))).symm

end ConjectureMachines.Zf318
