/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf344
public import Cryptids.Zf327

/-!
# Zf320

320-state Turing machine halting-equivalent to the 327-state ZF consistency machine `zf_327`
(and hence to `zf_335`, `zf_341`, `zf_359`, `zf_364`, `zf_376`, `zf_379`, `zf_380`, Andrew Wade's
393-state machine `zf_393`, and ZF inconsistency).

## Mechanism

`zf_320` is obtained from `zf_393` via the 344-state intermediate machine `Zf344.zf344` in three
layers:
1. Register-level and program-level algebraic reductions in `Zf344`: building on the 10-register
   architecture of `Zf354`, replacing both `cparam(param3)` and `cparam(param2)` with a shared
   2-state associative gadget `cparam_pop_if_ac` (`-4` states), maintaining both `param3 == 0` and
   `param2 == 0` as loop invariants (`-2` states, replacing `dirtyRem` with a 1-state `param2`
   clear on the `if_eq` fallthrough), removing the duplicate `B6b`/`B8b` clauses (`18` exact
   `ZFProvable` clauses with macro-expanded `wex`/`wa` and RPN-optimized clause/parameter order),
   and compressing the unified `A_set` call tree to `205` internal nodes (`max_z = 8`).
2. Replacing the placeholder boot states with a 6-state bootstrap (`0..5`) that reaches `main().0`
   (`State 319`) at step `2,291` on `rootTape prefix17 20`.
3. Applying 23 post-boot local tape-bounce state merges and eliminating both `6.continue.1`
   (absorbed into `3.scratch2.decnz`) and `6.continue.2` via a `(q, l0, h)`-indexed state map
   `mapState344`, verified via an exact `3,062`-window `(3, 1)` sliding-window bisimulation
   (`Respects`, maximum bounce length `3`).
-/

@[expose] public section

namespace ConjectureMachines.Zf320

open Turing (Dir)
open StateTransition Machines
open Zf380 (nSteps nSteps_eval_dom cfgOfFast stepFast runFast nSteps_of_runFast
  init_eq_cfgOfFast default_cons_zero)
open Zf393 (bitOfBool LB01)
open ZfRootEntry (rootTape rootTape_eq)
open Zf379 (prefix17 bootR2293 append_replicate_zero_default listGetD_eq_getElem_of_lt)
open Zf344 (zf344 zf344Trans zf344_halts_from_root20_iff_zf393RegHalts)

/-- 327-state ZF consistency reference machine (`zf_327`). -/
abbrev reference : BundledMachine 2 := Machines.zf327.bundle

/-- 320-state ZF consistency candidate machine (`zf_320`). -/
abbrev candidate : BundledMachine 2 := Machines.zf320.bundle

/-- Unbundled 327-state reference machine. -/
abbrev refM : Machine 327 2 := Machines.zf327

/-- Unbundled 320-state candidate machine. -/
abbrev candM : Machine 320 2 := Machines.zf320

theorem candidate_fewer_states : candidate.states < reference.states := by
  decide

set_option maxRecDepth 200000

/-! ## 1. Fast Transition Lookup for `zf_320` -/

def zf320Trans_0 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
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
          if a == 0 then some (0, .left, 5) else some (0, .left, 59)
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

def zf320Trans_1 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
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
          if a == 0 then some (1, .left, 23) else some (0, .left, 24)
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
          if a == 0 then some (0, .left, 26) else some (0, .left, 59)
        else
          if a == 0 then some (0, .left, 28) else some (1, .left, 27)
    else
      if q.val < 30 then
        if q.val < 29 then
          if a == 0 then some (0, .left, 29) else some (1, .left, 27)
        else
          if a == 0 then some (0, .left, 29) else some (0, .left, 60)
      else
        if q.val < 31 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 48)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 49)

def zf320Trans_2 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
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
          if a == 0 then some (0, .left, 104) else some (1, .right, 42)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 43)
      else
        if q.val < 47 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 32)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 33)

def zf320Trans_3 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 56 then
    if q.val < 52 then
      if q.val < 50 then
        if q.val < 49 then
          if a == 0 then some (0, .right, 18) else some (1, .right, 46)
        else
          if a == 0 then some (0, .right, 18) else some (1, .right, 47)
      else
        if q.val < 51 then
          if a == 0 then some (0, .left, 51) else some (1, .left, 61)
        else
          if a == 0 then some (0, .left, 52) else some (1, .left, 61)
    else
      if q.val < 54 then
        if q.val < 53 then
          if a == 0 then some (0, .left, 53) else some (1, .left, 61)
        else
          if a == 0 then some (0, .left, 54) else some (1, .left, 61)
      else
        if q.val < 55 then
          if a == 0 then some (0, .left, 55) else some (1, .left, 61)
        else
          if a == 0 then some (0, .left, 56) else some (1, .left, 61)
  else
    if q.val < 60 then
      if q.val < 58 then
        if q.val < 57 then
          if a == 0 then some (0, .left, 57) else some (1, .left, 61)
        else
          if a == 0 then some (0, .right, 58) else some (1, .left, 61)
      else
        if q.val < 59 then
          if a == 0 then some (0, .right, 58) else some (1, .right, 319)
        else
          if a == 0 then some (1, .left, 61) else some (0, .left, 59)
    else
      if q.val < 62 then
        if q.val < 61 then
          if a == 0 then some (0, .left, 59) else some (0, .left, 60)
        else
          if a == 0 then some (0, .left, 50) else some (1, .left, 61)
      else
        if q.val < 63 then
          if a == 0 then some (0, .right, 43) else some (0, .left, 99)
        else
          if a == 0 then some (0, .right, 31) else some (1, .right, 84)

def zf320Trans_4 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          if a == 0 then some (0, .right, 30) else some (1, .right, 63)
        else
          if a == 0 then some (0, .right, 130) else some (1, .right, 125)
      else
        if q.val < 67 then
          if a == 0 then some (0, .right, 67) else some (1, .right, 71)
        else
          if a == 0 then some (0, .right, 44) else some (1, .right, 68)
    else
      if q.val < 70 then
        if q.val < 69 then
          if a == 0 then some (0, .right, 69) else some (1, .right, 70)
        else
          if a == 0 then some (0, .right, 36) else some (0, .left, 44)
      else
        if q.val < 71 then
          if a == 0 then some (0, .right, 126) else some (1, .right, 37)
        else
          if a == 0 then some (0, .right, 36) else some (1, .right, 72)
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          if a == 0 then some (0, .right, 109) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 66) else some (1, .right, 130)
      else
        if q.val < 75 then
          if a == 0 then some (0, .right, 66) else some (1, .right, 89)
        else
          if a == 0 then some (0, .right, 76) else some (1, .right, 77)
    else
      if q.val < 78 then
        if q.val < 77 then
          if a == 0 then some (0, .right, 40) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 105) else some (1, .right, 78)
      else
        if q.val < 79 then
          if a == 0 then some (0, .right, 116) else some (1, .right, 33)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 80)

def zf320Trans_5 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          if a == 0 then some (0, .right, 81) else none
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 82)
      else
        if q.val < 83 then
          if a == 0 then some (0, .right, 83) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 47) else some (1, .right, 47)
    else
      if q.val < 86 then
        if q.val < 85 then
          if a == 0 then some (0, .right, 98) else some (1, .right, 129)
        else
          if a == 0 then some (0, .right, 131) else some (1, .right, 86)
      else
        if q.val < 87 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 87)
        else
          if a == 0 then some (0, .right, 88) else some (0, .left, 99)
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          if a == 0 then some (0, .right, 43) else some (1, .right, 134)
        else
          if a == 0 then some (0, .right, 107) else some (1, .right, 118)
      else
        if q.val < 91 then
          if a == 0 then some (0, .right, 91) else some (1, .right, 65)
        else
          if a == 0 then some (0, .right, 30) else some (1, .right, 92)
    else
      if q.val < 94 then
        if q.val < 93 then
          if a == 0 then some (0, .right, 113) else some (0, .left, 60)
        else
          if a == 0 then some (0, .right, 44) else some (0, .left, 69)
      else
        if q.val < 95 then
          if a == 0 then some (0, .right, 95) else some (1, .right, 96)
        else
          if a == 0 then some (0, .right, 43) else some (1, .right, 93)

def zf320Trans_6 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          if a == 0 then some (0, .right, 124) else some (0, .left, 99)
        else
          if a == 0 then some (0, .right, 40) else some (1, .right, 94)
      else
        if q.val < 99 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 94)
        else
          if a == 0 then some (0, .right, 45) else some (0, .left, 104)
    else
      if q.val < 102 then
        if q.val < 101 then
          if a == 0 then some (0, .right, 49) else some (0, .left, 104)
        else
          if a == 0 then some (0, .right, 47) else some (0, .left, 104)
      else
        if q.val < 103 then
          if a == 0 then some (0, .right, 47) else some (1, .right, 62)
        else
          if a == 0 then some (0, .right, 45) else some (1, .right, 62)
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          if a == 0 then some (0, .right, 30) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 32) else some (1, .right, 106)
      else
        if q.val < 107 then
          if a == 0 then some (0, .right, 41) else some (1, .right, 62)
        else
          if a == 0 then some (0, .right, 34) else some (1, .right, 102)
    else
      if q.val < 110 then
        if q.val < 109 then
          if a == 0 then some (0, .right, 34) else some (1, .right, 103)
        else
          if a == 0 then some (0, .right, 36) else some (0, .left, 61)
      else
        if q.val < 111 then
          if a == 0 then some (0, .right, 36) else some (1, .right, 102)
        else
          if a == 0 then some (0, .right, 38) else some (1, .right, 102)

def zf320Trans_7 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          if a == 0 then some (0, .right, 38) else some (1, .right, 103)
        else
          if a == 0 then some (0, .left, 294) else some (0, .left, 61)
      else
        if q.val < 115 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 115)
        else
          if a == 0 then some (0, .right, 31) else some (0, .left, 104)
    else
      if q.val < 118 then
        if q.val < 117 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 117)
        else
          if a == 0 then some (0, .right, 33) else some (0, .left, 104)
      else
        if q.val < 119 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 119)
        else
          if a == 0 then some (0, .right, 35) else some (0, .left, 104)
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 121)
        else
          if a == 0 then some (0, .right, 37) else some (0, .left, 104)
      else
        if q.val < 123 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 123)
        else
          if a == 0 then some (0, .right, 39) else some (0, .left, 104)
    else
      if q.val < 126 then
        if q.val < 125 then
          if a == 0 then some (0, .right, 42) else some (1, .right, 99)
        else
          if a == 0 then some (0, .right, 42) else some (1, .right, 101)
      else
        if q.val < 127 then
          if a == 0 then some (0, .right, 44) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 44) else some (1, .right, 128)

def zf320Trans_8 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          if a == 0 then some (0, .right, 41) else some (0, .left, 104)
        else
          if a == 0 then some (0, .right, 44) else some (1, .right, 100)
      else
        if q.val < 131 then
          if a == 0 then some (0, .right, 46) else some (0, .left, 61)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 132)
    else
      if q.val < 134 then
        if q.val < 133 then
          if a == 0 then some (0, .right, 49) else some (1, .right, 62)
        else
          if a == 0 then some (0, .right, 46) else some (1, .right, 99)
      else
        if q.val < 135 then
          if a == 0 then some (0, .right, 48) else some (1, .right, 101)
        else
          if a == 0 then some (0, .left, 65) else some (1, .right, 100)
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          if a == 0 then some (0, .right, 104) else some (1, .right, 113)
        else
          if a == 0 then some (0, .right, 75) else some (1, .right, 136)
      else
        if q.val < 139 then
          if a == 0 then some (0, .right, 97) else some (1, .right, 127)
        else
          if a == 0 then some (0, .right, 138) else some (1, .right, 118)
    else
      if q.val < 142 then
        if q.val < 141 then
          if a == 0 then some (0, .right, 139) else some (1, .right, 142)
        else
          if a == 0 then some (0, .right, 114) else some (1, .right, 140)
      else
        if q.val < 143 then
          if a == 0 then some (0, .right, 138) else some (1, .left, 206)
        else
          if a == 0 then some (0, .right, 85) else some (1, .right, 135)

def zf320Trans_9 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          if a == 0 then some (0, .right, 142) else some (1, .right, 143)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 83)
      else
        if q.val < 147 then
          if a == 0 then some (0, .right, 135) else some (1, .right, 125)
        else
          if a == 0 then some (0, .right, 85) else some (1, .right, 125)
    else
      if q.val < 150 then
        if q.val < 149 then
          if a == 0 then some (0, .right, 146) else some (1, .right, 147)
        else
          if a == 0 then some (0, .right, 148) else some (1, .right, 129)
      else
        if q.val < 151 then
          if a == 0 then some (0, .right, 98) else some (1, .right, 149)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 47)
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          if a == 0 then some (0, .right, 151) else some (1, .left, 167)
        else
          if a == 0 then some (0, .right, 150) else some (1, .right, 152)
      else
        if q.val < 155 then
          if a == 0 then some (0, .left, 247) else some (1, .right, 155)
        else
          if a == 0 then some (0, .right, 145) else some (1, .left, 239)
    else
      if q.val < 158 then
        if q.val < 157 then
          if a == 0 then some (0, .right, 155) else some (1, .right, 152)
        else
          if a == 0 then some (0, .left, 239) else some (1, .right, 145)
      else
        if q.val < 159 then
          if a == 0 then some (0, .right, 157) else some (1, .right, 150)
        else
          if a == 0 then some (0, .right, 154) else some (1, .right, 253)

def zf320Trans_10 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          if a == 0 then some (0, .right, 144) else some (1, .right, 159)
        else
          if a == 0 then some (0, .right, 160) else some (1, .right, 154)
      else
        if q.val < 163 then
          if a == 0 then some (0, .right, 83) else some (1, .right, 150)
        else
          if a == 0 then some (0, .right, 151) else some (1, .right, 162)
    else
      if q.val < 166 then
        if q.val < 165 then
          if a == 0 then some (0, .left, 274) else some (1, .right, 158)
        else
          if a == 0 then some (0, .right, 164) else some (1, .right, 163)
      else
        if q.val < 167 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 157) else some (1, .right, 162)
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          if a == 0 then some (0, .right, 166) else some (1, .right, 167)
        else
          if a == 0 then some (0, .right, 161) else some (1, .right, 168)
      else
        if q.val < 171 then
          if a == 0 then some (0, .right, 143) else some (1, .left, 250)
        else
          if a == 0 then some (0, .right, 170) else some (1, .right, 200)
    else
      if q.val < 174 then
        if q.val < 173 then
          if a == 0 then some (0, .right, 169) else some (1, .right, 171)
        else
          if a == 0 then some (0, .right, 141) else some (1, .right, 172)
      else
        if q.val < 175 then
          if a == 0 then some (0, .right, 84) else some (1, .right, 90)
        else
          if a == 0 then some (0, .right, 158) else some (1, .right, 174)

def zf320Trans_11 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          if a == 0 then some (0, .right, 143) else some (1, .right, 89)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 110)
      else
        if q.val < 179 then
          if a == 0 then some (0, .right, 177) else some (1, .right, 120)
        else
          if a == 0 then some (0, .right, 176) else some (1, .right, 178)
    else
      if q.val < 182 then
        if q.val < 181 then
          if a == 0 then some (0, .left, 235) else some (1, .left, 202)
        else
          if a == 0 then some (0, .right, 143) else some (1, .right, 111)
      else
        if q.val < 183 then
          if a == 0 then some (0, .right, 181) else some (1, .right, 122)
        else
          if a == 0 then some (0, .right, 180) else some (1, .right, 182)
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          if a == 0 then some (0, .right, 167) else some (1, .left, 270)
        else
          if a == 0 then some (0, .right, 176) else some (1, .left, 189)
      else
        if q.val < 187 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 167)
        else
          if a == 0 then some (0, .right, 186) else some (1, .left, 267)
    else
      if q.val < 190 then
        if q.val < 189 then
          if a == 0 then some (0, .right, 158) else some (1, .right, 167)
        else
          if a == 0 then some (0, .right, 183) else some (1, .right, 188)
      else
        if q.val < 191 then
          if a == 0 then some (0, .right, 187) else some (1, .right, 189)
        else
          if a == 0 then some (0, .right, 178) else some (1, .right, 190)

def zf320Trans_12 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          if a == 0 then some (0, .left, 223) else some (1, .right, 175)
        else
          if a == 0 then some (0, .right, 192) else some (1, .right, 176)
      else
        if q.val < 195 then
          if a == 0 then some (0, .left, 300) else some (1, .right, 200)
        else
          if a == 0 then some (0, .right, 163) else some (1, .right, 184)
    else
      if q.val < 198 then
        if q.val < 197 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 174)
        else
          if a == 0 then some (0, .right, 196) else some (1, .right, 182)
      else
        if q.val < 199 then
          if a == 0 then some (0, .right, 193) else some (1, .right, 243)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 198)
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          if a == 0 then some (0, .left, 230) else some (1, .left, 262)
        else
          if a == 0 then some (0, .right, 200) else some (1, .right, 179)
      else
        if q.val < 203 then
          if a == 0 then some (0, .right, 201) else some (1, .right, 158)
        else
          if a == 0 then some (0, .right, 199) else some (1, .right, 202)
    else
      if q.val < 206 then
        if q.val < 205 then
          if a == 0 then some (0, .right, 167) else some (1, .right, 203)
        else
          if a == 0 then some (0, .right, 179) else some (1, .right, 204)
      else
        if q.val < 207 then
          if a == 0 then some (0, .right, 182) else some (1, .right, 178)
        else
          if a == 0 then some (0, .right, 151) else some (1, .right, 83)

def zf320Trans_13 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          if a == 0 then some (0, .right, 151) else some (1, .right, 185)
        else
          if a == 0 then some (0, .right, 208) else some (1, .right, 256)
      else
        if q.val < 211 then
          if a == 0 then some (0, .right, 152) else some (1, .right, 209)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 210)
    else
      if q.val < 214 then
        if q.val < 213 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 211)
        else
          if a == 0 then some (0, .right, 152) else some (1, .right, 156)
      else
        if q.val < 215 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 170)
        else
          if a == 0 then some (0, .right, 165) else some (1, .right, 195)
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          if a == 0 then some (0, .right, 214) else some (1, .right, 255)
        else
          if a == 0 then some (0, .right, 207) else some (1, .right, 216)
      else
        if q.val < 219 then
          if a == 0 then some (0, .right, 217) else some (1, .right, 158)
        else
          if a == 0 then some (0, .right, 213) else some (1, .right, 218)
    else
      if q.val < 222 then
        if q.val < 221 then
          if a == 0 then some (0, .right, 219) else some (1, .right, 217)
        else
          if a == 0 then some (0, .right, 167) else some (1, .right, 220)
      else
        if q.val < 223 then
          if a == 0 then some (0, .right, 195) else some (1, .right, 221)
        else
          if a == 0 then some (0, .right, 188) else some (1, .right, 222)

def zf320Trans_14 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          if a == 0 then some (0, .right, 168) else some (1, .right, 192)
        else
          if a == 0 then some (0, .right, 156) else some (1, .right, 224)
      else
        if q.val < 227 then
          if a == 0 then some (0, .right, 223) else some (1, .right, 225)
        else
          if a == 0 then some (0, .right, 226) else some (1, .right, 194)
    else
      if q.val < 230 then
        if q.val < 229 then
          if a == 0 then some (0, .right, 212) else some (1, .right, 227)
        else
          if a == 0 then some (0, .right, 158) else some (1, .right, 228)
      else
        if q.val < 231 then
          if a == 0 then some (0, .right, 179) else some (1, .right, 153)
        else
          if a == 0 then some (0, .right, 230) else some (1, .right, 193)
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          if a == 0 then some (0, .right, 153) else some (1, .right, 231)
        else
          if a == 0 then some (0, .right, 232) else some (1, .right, 187)
      else
        if q.val < 235 then
          if a == 0 then some (0, .right, 175) else some (1, .right, 151)
        else
          if a == 0 then some (0, .right, 234) else some (1, .right, 145)
    else
      if q.val < 238 then
        if q.val < 237 then
          if a == 0 then some (0, .right, 235) else some (1, .right, 207)
        else
          if a == 0 then some (0, .right, 182) else some (1, .right, 236)
      else
        if q.val < 239 then
          if a == 0 then some (0, .right, 233) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 153) else some (1, .right, 214)

def zf320Trans_15 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          if a == 0 then some (0, .right, 207) else some (1, .right, 239)
        else
          if a == 0 then some (0, .right, 240) else some (1, .right, 215)
      else
        if q.val < 243 then
          if a == 0 then some (0, .right, 145) else some (1, .right, 241)
        else
          if a == 0 then some (0, .left, 286) else some (1, .right, 197)
    else
      if q.val < 246 then
        if q.val < 245 then
          if a == 0 then some (0, .right, 176) else some (1, .right, 200)
        else
          if a == 0 then some (0, .right, 243) else some (1, .right, 244)
      else
        if q.val < 247 then
          if a == 0 then some (0, .right, 156) else some (1, .right, 245)
        else
          if a == 0 then some (0, .right, 242) else some (1, .right, 246)
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          if a == 0 then some (0, .right, 163) else some (1, .right, 164)
        else
          if a == 0 then some (0, .right, 170) else some (1, .right, 153)
      else
        if q.val < 251 then
          if a == 0 then some (0, .right, 234) else some (1, .right, 249)
        else
          if a == 0 then some (0, .right, 250) else some (1, .right, 143)
    else
      if q.val < 254 then
        if q.val < 253 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 251)
        else
          if a == 0 then some (0, .left, 247) else some (1, .left, 219)
      else
        if q.val < 255 then
          if a == 0 then some (0, .right, 152) else some (1, .right, 153)
        else
          if a == 0 then some (0, .left, 210) else some (1, .left, 268)

def zf320Trans_16 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          if a == 0 then some (0, .left, 213) else some (1, .right, 180)
        else
          if a == 0 then some (0, .right, 256) else some (1, .right, 180)
      else
        if q.val < 259 then
          if a == 0 then some (0, .right, 255) else some (1, .right, 257)
        else
          if a == 0 then some (0, .right, 253) else some (1, .right, 258)
    else
      if q.val < 262 then
        if q.val < 261 then
          if a == 0 then some (0, .right, 249) else some (1, .right, 259)
        else
          if a == 0 then some (0, .right, 260) else some (1, .right, 158)
      else
        if q.val < 263 then
          if a == 0 then some (0, .right, 261) else some (1, .right, 257)
        else
          if a == 0 then some (0, .right, 252) else some (1, .right, 262)
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          if a == 0 then some (0, .right, 176) else some (1, .right, 263)
        else
          if a == 0 then some (0, .right, 232) else some (1, .right, 264)
      else
        if q.val < 267 then
          if a == 0 then some (0, .right, 265) else some (1, .right, 254)
        else
          if a == 0 then some (0, .right, 168) else some (1, .right, 215)
    else
      if q.val < 270 then
        if q.val < 269 then
          if a == 0 then some (0, .right, 266) else some (1, .right, 267)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 268)
      else
        if q.val < 271 then
          if a == 0 then some (0, .right, 188) else some (1, .right, 165)
        else
          if a == 0 then some (0, .right, 270) else some (1, .right, 197)

def zf320Trans_17 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          if a == 0 then some (0, .right, 269) else some (1, .right, 271)
        else
          if a == 0 then some (0, .right, 247) else some (1, .right, 272)
      else
        if q.val < 275 then
          if a == 0 then some (0, .right, 248) else some (1, .right, 237)
        else
          if a == 0 then some (0, .right, 274) else some (1, .right, 157)
    else
      if q.val < 278 then
        if q.val < 277 then
          if a == 0 then some (0, .right, 273) else some (1, .right, 275)
        else
          if a == 0 then some (0, .right, 238) else some (1, .right, 276)
      else
        if q.val < 279 then
          if a == 0 then some (0, .right, 185) else some (1, .right, 277)
        else
          if a == 0 then some (0, .right, 229) else some (1, .right, 278)
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          if a == 0 then some (0, .right, 246) else some (1, .right, 194)
        else
          if a == 0 then some (0, .right, 188) else some (1, .right, 280)
      else
        if q.val < 283 then
          if a == 0 then some (0, .right, 194) else some (1, .left, 189)
        else
          if a == 0 then some (0, .right, 282) else some (1, .right, 282)
    else
      if q.val < 286 then
        if q.val < 285 then
          if a == 0 then some (0, .right, 192) else some (1, .right, 283)
        else
          if a == 0 then some (0, .right, 194) else some (1, .right, 284)
      else
        if q.val < 287 then
          if a == 0 then some (0, .right, 281) else some (1, .right, 285)
        else
          if a == 0 then some (0, .right, 286) else some (1, .right, 158)

def zf320Trans_18 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          if a == 0 then some (0, .right, 239) else some (1, .right, 287)
        else
          if a == 0 then some (0, .right, 230) else some (1, .left, 189)
      else
        if q.val < 291 then
          if a == 0 then some (0, .right, 289) else some (1, .right, 289)
        else
          if a == 0 then some (0, .right, 288) else some (1, .right, 290)
    else
      if q.val < 294 then
        if q.val < 293 then
          if a == 0 then some (0, .right, 291) else some (1, .right, 166)
        else
          if a == 0 then some (0, .right, 279) else some (1, .right, 292)
      else
        if q.val < 295 then
          if a == 0 then some (0, .right, 120) else some (1, .right, 108)
        else
          if a == 0 then some (0, .right, 73) else some (1, .right, 294)
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          if a == 0 then some (0, .right, 295) else some (1, .right, 118)
        else
          if a == 0 then some (0, .right, 112) else some (1, .right, 296)
      else
        if q.val < 299 then
          if a == 0 then some (0, .right, 293) else some (1, .right, 297)
        else
          if a == 0 then some (0, .right, 206) else some (1, .right, 298)
    else
      if q.val < 302 then
        if q.val < 301 then
          if a == 0 then some (0, .right, 205) else some (1, .right, 299)
        else
          if a == 0 then some (0, .right, 174) else some (1, .right, 64)
      else
        if q.val < 303 then
          if a == 0 then some (0, .right, 301) else some (1, .left, 206)
        else
          if a == 0 then some (0, .right, 186) else some (1, .right, 302)

def zf320Trans_19 (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          if a == 0 then some (0, .right, 302) else some (1, .right, 303)
        else
          if a == 0 then some (0, .right, 73) else some (1, .right, 304)
      else
        if q.val < 307 then
          if a == 0 then some (0, .right, 300) else some (1, .right, 305)
        else
          if a == 0 then some (0, .right, 191) else some (1, .right, 306)
    else
      if q.val < 310 then
        if q.val < 309 then
          if a == 0 then some (0, .right, 184) else some (1, .right, 307)
        else
          if a == 0 then some (0, .right, 308) else some (1, .right, 181)
      else
        if q.val < 311 then
          if a == 0 then some (0, .right, 183) else some (1, .right, 309)
        else
          if a == 0 then some (0, .right, 173) else some (1, .right, 310)
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          if a == 0 then some (0, .right, 138) else some (1, .right, 311)
        else
          if a == 0 then some (0, .right, 133) else some (1, .right, 74)
      else
        if q.val < 315 then
          if a == 0 then some (0, .right, 200) else some (1, .right, 313)
        else
          if a == 0 then some (0, .right, 113) else some (1, .right, 314)
    else
      if q.val < 318 then
        if q.val < 317 then
          if a == 0 then some (0, .right, 315) else some (1, .right, 174)
        else
          if a == 0 then some (0, .right, 316) else some (1, .right, 79)
      else
        if q.val < 319 then
          if a == 0 then some (0, .right, 312) else some (1, .right, 317)
        else
          if a == 0 then some (0, .right, 137) else some (1, .right, 318)

def zf320Trans (q : Fin 320) (a : Fin 2) : Option (Fin 2 × Dir × Fin 320) :=
  if q.val < 160 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          zf320Trans_0 q a
        else
          zf320Trans_1 q a
      else
        if q.val < 48 then
          zf320Trans_2 q a
        else
          if q.val < 64 then
            zf320Trans_3 q a
          else
            zf320Trans_4 q a
    else
      if q.val < 112 then
        if q.val < 96 then
          zf320Trans_5 q a
        else
          zf320Trans_6 q a
      else
        if q.val < 128 then
          zf320Trans_7 q a
        else
          if q.val < 144 then
            zf320Trans_8 q a
          else
            zf320Trans_9 q a
  else
    if q.val < 240 then
      if q.val < 192 then
        if q.val < 176 then
          zf320Trans_10 q a
        else
          zf320Trans_11 q a
      else
        if q.val < 208 then
          zf320Trans_12 q a
        else
          if q.val < 224 then
            zf320Trans_13 q a
          else
            zf320Trans_14 q a
    else
      if q.val < 272 then
        if q.val < 256 then
          zf320Trans_15 q a
        else
          zf320Trans_16 q a
      else
        if q.val < 288 then
          zf320Trans_17 q a
        else
          if q.val < 304 then
            zf320Trans_18 q a
          else
            zf320Trans_19 q a


set_option maxHeartbeats 0 in
-- Exhaustive linear verification matching `zf320Rows` against the binary-tree dispatcher.
theorem zf320Rows_eq :
    zf320Rows = (List.finRange 320).map (fun q => [zf320Trans q 0, zf320Trans q 1]) := by
  decide

@[simp] theorem zf320Trans_eq (q : Fin 320) (a : Fin 2) :
    candM.transition q a = zf320Trans q a := by
  change listGetD (listGetD zf320Rows q.val []) a.val none = zf320Trans q a
  have hlen : q.val < zf320Rows.length := by
    rw [zf320Rows_eq]; simp
  rw [listGetD_eq_getElem_of_lt zf320Rows q.val [] hlen]
  have hrow : zf320Rows[q.val]'hlen = [zf320Trans q 0, zf320Trans q 1] := by
    simp [zf320Rows_eq]
  rw [hrow]
  rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases a with rfl | rfl <;> rfl

/-! ## 2. Fast 2,291-Step Bootstrap Verification -/

/-- The 18 states visited during the 2,291-step bootstrap (`0..5`, `50..59`, `61`, `319`). -/
inductive BootState where
  | b0 | b1 | b2 | b3 | b4 | b5 | b50 | b51 | b52
  | b53 | b54 | b55 | b56 | b57 | b58 | b59 | b61 | b319
  deriving DecidableEq, Repr

/-- Embedding of `BootState` into `Fin 320`. -/
def stateOfBoot : BootState → Fin 320
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3 | .b4 => 4 | .b5 => 5
  | .b50 => 50 | .b51 => 51 | .b52 => 52 | .b53 => 53 | .b54 => 54 | .b55 => 55
  | .b56 => 56 | .b57 => 57 | .b58 => 58 | .b59 => 59 | .b61 => 61 | .b319 => 319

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
  | .b4, true => stepBootL .b59 false L R
  | .b5, false => stepBootR .b5 true L R
  | .b5, true => stepBootR .b2 true L R
  | .b50, false => stepBootL .b51 false L R
  | .b50, true => stepBootL .b61 true L R
  | .b51, false => stepBootL .b52 false L R
  | .b51, true => stepBootL .b61 true L R
  | .b52, false => stepBootL .b53 false L R
  | .b52, true => stepBootL .b61 true L R
  | .b53, false => stepBootL .b54 false L R
  | .b53, true => stepBootL .b61 true L R
  | .b54, false => stepBootL .b55 false L R
  | .b54, true => stepBootL .b61 true L R
  | .b55, false => stepBootL .b56 false L R
  | .b55, true => stepBootL .b61 true L R
  | .b56, false => stepBootL .b57 false L R
  | .b56, true => stepBootL .b61 true L R
  | .b57, false => stepBootR .b58 false L R
  | .b57, true => stepBootL .b61 true L R
  | .b58, false => stepBootR .b58 false L R
  | .b58, true => stepBootR .b319 true L R
  | .b59, false => stepBootL .b61 true L R
  | .b59, true => stepBootL .b59 false L R
  | .b61, false => stepBootL .b50 false L R
  | .b61, true => stepBootL .b61 true L R
  | .b319, _ => none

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
    simp [stepFast, stateOfBoot, bitOfBool, zf320Trans_eq, zf320Trans,
      zf320Trans_0, zf320Trans_3]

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
    runBoot 2291 .b0 [] false [] = some (.b319, bootL2291, false, bootR2293) := by
  rfl

theorem bootCfg_eq_rootTape :
    cfgOfFast (319 : Fin 320) (bootL2291.map bitOfBool) 0 (bootR2293.map bitOfBool) =
      ⟨319, rootTape prefix17 20⟩ := by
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
    nSteps candM 2291 init = some ⟨319, rootTape prefix17 20⟩ := by
  rw [init_eq_cfgOfFast, nSteps_of_runFast]
  have h0 : (0 : Fin 320) = stateOfBoot .b0 := rfl
  have hL : ([] : List (Fin 2)) = [].map bitOfBool := rfl
  have hh : (0 : Fin 2) = bitOfBool false := rfl
  have hrun := runFast_of_runBoot 2291 (q := .b0) (L := []) (h := false) (R := []) boot_2291
  rw [h0, hL, hh, hrun, Option.map_some]
  exact congrArg some bootCfg_eq_rootTape

/-! ## 3. Exact `(3, 1)` Sliding-Window Bounce Bisimulation (`zf344` ↔ `zf_320`) -/

def validMask344_0 (q : Fin 344) : Nat :=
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

def validMask344_1 (q : Fin 344) : Nat :=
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
          4043309040
      else
        if q.val < 31 then
          4293984000
        else
          4043305200

def validMask344_2 (q : Fin 344) : Nat :=
  if q.val < 40 then
    if q.val < 36 then
      if q.val < 34 then
        if q.val < 33 then
          4042326000
        else
          4294963440
      else
        if q.val < 35 then
          4293980160
        else
          4043309040
    else
      if q.val < 38 then
        if q.val < 37 then
          4293984000
        else
          268435440
      else
        if q.val < 39 then
          267448560
        else
          4026593535
  else
    if q.val < 44 then
      if q.val < 42 then
        if q.val < 41 then
          4293984000
        else
          268374015
      else
        if q.val < 43 then
          268369920
        else
          252645135
    else
      if q.val < 46 then
        if q.val < 45 then
          251662080
        else
          4294967295
      else
        if q.val < 47 then
          4294967280
        else
          4043309055

def validMask344_3 (q : Fin 344) : Nat :=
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

def validMask344_4 (q : Fin 344) : Nat :=
  if q.val < 72 then
    if q.val < 68 then
      if q.val < 66 then
        if q.val < 65 then
          61440
        else
          15728880
      else
        if q.val < 67 then
          4026593280
        else
          252641295
    else
      if q.val < 70 then
        if q.val < 69 then
          983055
        else
          240
      else
        if q.val < 71 then
          3840
        else
          61440
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          15728880
        else
          61440
      else
        if q.val < 75 then
          252641280
        else
          4026531840
    else
      if q.val < 78 then
        if q.val < 77 then
          983040
        else
          15
      else
        if q.val < 79 then
          240
        else
          61440

def validMask344_5 (q : Fin 344) : Nat :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          4026531840
        else
          4026531840
      else
        if q.val < 83 then
          251658240
        else
          15728640
    else
      if q.val < 86 then
        if q.val < 85 then
          4293984240
        else
          4278193935
      else
        if q.val < 87 then
          252645135
        else
          15728880
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          61440
        else
          251658240
      else
        if q.val < 91 then
          4042322160
        else
          4026593520
    else
      if q.val < 94 then
        if q.val < 93 then
          251662080
        else
          15728640
      else
        if q.val < 95 then
          15728640
        else
          15728880

def validMask344_6 (q : Fin 344) : Nat :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          3840
        else
          61440
      else
        if q.val < 99 then
          983055
        else
          252645135
    else
      if q.val < 102 then
        if q.val < 101 then
          15728640
        else
          4026593520
      else
        if q.val < 103 then
          4026593280
        else
          4042321920
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          4042260480
        else
          3840
      else
        if q.val < 107 then
          3840
        else
          15728640
    else
      if q.val < 110 then
        if q.val < 109 then
          61440
        else
          251662080
      else
        if q.val < 111 then
          61440
        else
          251658240

def validMask344_7 (q : Fin 344) : Nat :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          15728880
        else
          4042260720
      else
        if q.val < 115 then
          251658240
        else
          3855
    else
      if q.val < 118 then
        if q.val < 117 then
          15
        else
          240
      else
        if q.val < 119 then
          251658240
        else
          15728640
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          4042321920
        else
          4026593280
      else
        if q.val < 123 then
          4026597360
        else
          4042321920
    else
      if q.val < 126 then
        if q.val < 125 then
          4042322160
        else
          4026593280
      else
        if q.val < 127 then
          251658240
        else
          4026593520

def validMask344_8 (q : Fin 344) : Nat :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          4042322160
        else
          251658240
      else
        if q.val < 131 then
          15728880
        else
          61440
    else
      if q.val < 134 then
        if q.val < 133 then
          4042322160
        else
          267387120
      else
        if q.val < 135 then
          983055
        else
          240
  else
    if q.val < 140 then
      if q.val < 138 then
        if q.val < 137 then
          251658240
        else
          15728640
      else
        if q.val < 139 then
          15
        else
          15728640
    else
      if q.val < 142 then
        if q.val < 141 then
          3840
        else
          252641295
      else
        if q.val < 143 then
          3840
        else
          61440

def validMask344_9 (q : Fin 344) : Nat :=
  if q.val < 152 then
    if q.val < 148 then
      if q.val < 146 then
        if q.val < 145 then
          240
        else
          983040
      else
        if q.val < 147 then
          15
        else
          252706815
    else
      if q.val < 150 then
        if q.val < 149 then
          15
        else
          4294905855
      else
        if q.val < 151 then
          983040
        else
          15728640
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          251662080
        else
          4042322160
      else
        if q.val < 155 then
          4294967295
        else
          268374015
    else
      if q.val < 158 then
        if q.val < 157 then
          4042322160
        else
          4042326015
      else
        if q.val < 159 then
          4042321920
        else
          15790080

def validMask344_10 (q : Fin 344) : Nat :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          3840
        else
          252645135
      else
        if q.val < 163 then
          268374000
        else
          252645135
    else
      if q.val < 166 then
        if q.val < 165 then
          4294967295
        else
          61440
      else
        if q.val < 167 then
          240
        else
          15
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          240
        else
          983040
      else
        if q.val < 171 then
          4042322160
        else
          4294963215
    else
      if q.val < 174 then
        if q.val < 173 then
          252645120
        else
          4293918960
      else
        if q.val < 175 then
          1048320
        else
          4293984255

def validMask344_11 (q : Fin 344) : Nat :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          267386880
        else
          3840
      else
        if q.val < 179 then
          251662095
        else
          4042321920
    else
      if q.val < 182 then
        if q.val < 181 then
          4042260720
        else
          61440
      else
        if q.val < 183 then
          15728640
        else
          3840
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          4043305215
        else
          4042260735
      else
        if q.val < 187 then
          4294905615
        else
          251662095
    else
      if q.val < 190 then
        if q.val < 189 then
          16773360
        else
          16711935
      else
        if q.val < 191 then
          983040
        else
          4279176975

def validMask344_12 (q : Fin 344) : Nat :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          4043309055
        else
          251658240
      else
        if q.val < 195 then
          983040
        else
          986895
    else
      if q.val < 198 then
        if q.val < 197 then
          252645120
        else
          3840
      else
        if q.val < 199 then
          4027514895
        else
          61440
  else
    if q.val < 204 then
      if q.val < 202 then
        if q.val < 201 then
          15728640
        else
          3840
      else
        if q.val < 203 then
          252641280
        else
          65280
    else
      if q.val < 206 then
        if q.val < 205 then
          252645120
        else
          4042260720
      else
        if q.val < 207 then
          4279238400
        else
          251662080

def validMask344_13 (q : Fin 344) : Nat :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          4042260480
        else
          61440
      else
        if q.val < 211 then
          15728640
        else
          251658240
    else
      if q.val < 214 then
        if q.val < 213 then
          986880
        else
          251658240
      else
        if q.val < 215 then
          4026531840
        else
          61440
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          240
        else
          983040
      else
        if q.val < 219 then
          252645120
        else
          4279176960
    else
      if q.val < 222 then
        if q.val < 221 then
          251662095
        else
          15728640
      else
        if q.val < 223 then
          251658240
        else
          4026531840

def validMask344_14 (q : Fin 344) : Nat :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          4026531840
        else
          61440
      else
        if q.val < 227 then
          15728640
        else
          3840
    else
      if q.val < 230 then
        if q.val < 229 then
          983040
        else
          251723760
      else
        if q.val < 231 then
          4026593280
        else
          4026593280
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          4042260480
        else
          4026535680
      else
        if q.val < 235 then
          15728640
        else
          251658240
    else
      if q.val < 238 then
        if q.val < 237 then
          4026531840
        else
          61440
      else
        if q.val < 239 then
          240
        else
          983040

def validMask344_15 (q : Fin 344) : Nat :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          4026531840
        else
          61440
      else
        if q.val < 243 then
          15728640
        else
          251658240
    else
      if q.val < 246 then
        if q.val < 245 then
          4026593280
        else
          61440
      else
        if q.val < 247 then
          240
        else
          15
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          252645120
        else
          240
      else
        if q.val < 251 then
          15
        else
          240
    else
      if q.val < 254 then
        if q.val < 253 then
          983040
        else
          983040
      else
        if q.val < 255 then
          251658240
        else
          61440

def validMask344_16 (q : Fin 344) : Nat :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          15728640
        else
          251658240
      else
        if q.val < 259 then
          15728655
        else
          3840
    else
      if q.val < 262 then
        if q.val < 261 then
          240
        else
          15
      else
        if q.val < 263 then
          251662080
        else
          4026593280
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          15790080
        else
          4080
      else
        if q.val < 267 then
          983040
        else
          240
    else
      if q.val < 270 then
        if q.val < 269 then
          983040
        else
          15728655
      else
        if q.val < 271 then
          3840
        else
          15728640

def validMask344_17 (q : Fin 344) : Nat :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          251658240
        else
          3840
      else
        if q.val < 275 then
          15728640
        else
          251658240
    else
      if q.val < 278 then
        if q.val < 277 then
          251658240
        else
          4026531840
      else
        if q.val < 279 then
          61440
        else
          240
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          983040
        else
          251658240
      else
        if q.val < 283 then
          4026531840
        else
          61440
    else
      if q.val < 286 then
        if q.val < 285 then
          240
        else
          983040
      else
        if q.val < 287 then
          3840
        else
          61440

def validMask344_18 (q : Fin 344) : Nat :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          15728640
        else
          3840
      else
        if q.val < 291 then
          251658240
        else
          61440
    else
      if q.val < 294 then
        if q.val < 293 then
          15728640
        else
          251658240
      else
        if q.val < 295 then
          251658240
        else
          4026531840
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          4026531840
        else
          4026531840
      else
        if q.val < 299 then
          61440
        else
          240
    else
      if q.val < 302 then
        if q.val < 301 then
          983040
        else
          240
      else
        if q.val < 303 then
          983040
        else
          251658240

def validMask344_19 (q : Fin 344) : Nat :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          4026531840
        else
          4026531840
      else
        if q.val < 307 then
          61440
        else
          15728640
    else
      if q.val < 310 then
        if q.val < 309 then
          3840
        else
          240
      else
        if q.val < 311 then
          983040
        else
          3840
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          61440
        else
          15728640
      else
        if q.val < 315 then
          3840
        else
          15728640
    else
      if q.val < 318 then
        if q.val < 317 then
          251658240
        else
          15728640
      else
        if q.val < 319 then
          251658240
        else
          4026531840

def validMask344_20 (q : Fin 344) : Nat :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          4026531840
        else
          61440
      else
        if q.val < 323 then
          15728640
        else
          251658240
    else
      if q.val < 326 then
        if q.val < 325 then
          252641280
        else
          251658240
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
          4026531840
      else
        if q.val < 331 then
          61440
        else
          15728640
    else
      if q.val < 334 then
        if q.val < 333 then
          251658240
        else
          4026531840
      else
        if q.val < 335 then
          61440
        else
          15728640

def validMask344_21 (q : Fin 344) : Nat :=
  if q.val < 340 then
    if q.val < 338 then
      if q.val < 337 then
        251658240
      else
        61440
    else
      if q.val < 339 then
        240
      else
        983040
  else
    if q.val < 342 then
      if q.val < 341 then
        251658240
      else
        4026531840
    else
      if q.val < 343 then
        61440
      else
        240

def validMask344 (q : Fin 344) : Nat :=
  if q.val < 176 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          validMask344_0 q
        else
          validMask344_1 q
      else
        if q.val < 48 then
          validMask344_2 q
        else
          if q.val < 64 then
            validMask344_3 q
          else
            validMask344_4 q
    else
      if q.val < 128 then
        if q.val < 96 then
          validMask344_5 q
        else
          if q.val < 112 then
            validMask344_6 q
          else
            validMask344_7 q
      else
        if q.val < 144 then
          validMask344_8 q
        else
          if q.val < 160 then
            validMask344_9 q
          else
            validMask344_10 q
  else
    if q.val < 256 then
      if q.val < 208 then
        if q.val < 192 then
          validMask344_11 q
        else
          validMask344_12 q
      else
        if q.val < 224 then
          validMask344_13 q
        else
          if q.val < 240 then
            validMask344_14 q
          else
            validMask344_15 q
    else
      if q.val < 304 then
        if q.val < 272 then
          validMask344_16 q
        else
          if q.val < 288 then
            validMask344_17 q
          else
            validMask344_18 q
      else
        if q.val < 320 then
          validMask344_19 q
        else
          if q.val < 336 then
            validMask344_20 q
          else
            validMask344_21 q

def mapState344_0 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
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

def mapState344_1 (q : Fin 344) (_l0 h : Fin 2) : Fin 320 :=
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

def mapState344_2 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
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

def mapState344_3 (q : Fin 344) (l0 h : Fin 2) : Fin 320 :=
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
          if h == 0 then 44 else 104
      else
        if q.val < 63 then
          if l0 == 0 then 69 else 99
        else
          62

def mapState344_4 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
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
          68
      else
        if q.val < 71 then
          69
        else
          70
  else
    if q.val < 76 then
      if q.val < 74 then
        if q.val < 73 then
          71
        else
          72
      else
        if q.val < 75 then
          73
        else
          74
    else
      if q.val < 78 then
        if q.val < 77 then
          75
        else
          76
      else
        if q.val < 79 then
          77
        else
          78

def mapState344_5 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 88 then
    if q.val < 84 then
      if q.val < 82 then
        if q.val < 81 then
          79
        else
          80
      else
        if q.val < 83 then
          81
        else
          82
    else
      if q.val < 86 then
        if q.val < 85 then
          83
        else
          84
      else
        if q.val < 87 then
          85
        else
          86
  else
    if q.val < 92 then
      if q.val < 90 then
        if q.val < 89 then
          87
        else
          88
      else
        if q.val < 91 then
          89
        else
          90
    else
      if q.val < 94 then
        if q.val < 93 then
          91
        else
          92
      else
        if q.val < 95 then
          93
        else
          94

def mapState344_6 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 104 then
    if q.val < 100 then
      if q.val < 98 then
        if q.val < 97 then
          95
        else
          96
      else
        if q.val < 99 then
          97
        else
          98
    else
      if q.val < 102 then
        if q.val < 101 then
          99
        else
          100
      else
        if q.val < 103 then
          101
        else
          102
  else
    if q.val < 108 then
      if q.val < 106 then
        if q.val < 105 then
          103
        else
          104
      else
        if q.val < 107 then
          105
        else
          106
    else
      if q.val < 110 then
        if q.val < 109 then
          113
        else
          107
      else
        if q.val < 111 then
          108
        else
          109

def mapState344_7 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 120 then
    if q.val < 116 then
      if q.val < 114 then
        if q.val < 113 then
          110
        else
          111
      else
        if q.val < 115 then
          112
        else
          113
    else
      if q.val < 118 then
        if q.val < 117 then
          114
        else
          115
      else
        if q.val < 119 then
          116
        else
          117
  else
    if q.val < 124 then
      if q.val < 122 then
        if q.val < 121 then
          118
        else
          119
      else
        if q.val < 123 then
          120
        else
          121
    else
      if q.val < 126 then
        if q.val < 125 then
          122
        else
          123
      else
        if q.val < 127 then
          124
        else
          125

def mapState344_8 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 136 then
    if q.val < 132 then
      if q.val < 130 then
        if q.val < 129 then
          135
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
          133
        else
          134
      else
        if q.val < 139 then
          135
        else
          136
    else
      if q.val < 142 then
        if q.val < 141 then
          137
        else
          138
      else
        if q.val < 143 then
          139
        else
          142

def mapState344_9 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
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
          144
        else
          145
      else
        if q.val < 151 then
          146
        else
          147
  else
    if q.val < 156 then
      if q.val < 154 then
        if q.val < 153 then
          148
        else
          149
      else
        if q.val < 155 then
          150
        else
          151
    else
      if q.val < 158 then
        if q.val < 157 then
          152
        else
          153
      else
        if q.val < 159 then
          170
        else
          155

def mapState344_10 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 168 then
    if q.val < 164 then
      if q.val < 162 then
        if q.val < 161 then
          154
        else
          155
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
          253
      else
        if q.val < 167 then
          159
        else
          160
  else
    if q.val < 172 then
      if q.val < 170 then
        if q.val < 169 then
          154
        else
          161
      else
        if q.val < 171 then
          162
        else
          163
    else
      if q.val < 174 then
        if q.val < 173 then
          164
        else
          165
      else
        if q.val < 175 then
          166
        else
          167

def mapState344_11 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 184 then
    if q.val < 180 then
      if q.val < 178 then
        if q.val < 177 then
          168
        else
          169
      else
        if q.val < 179 then
          170
        else
          180
    else
      if q.val < 182 then
        if q.val < 181 then
          200
        else
          171
      else
        if q.val < 183 then
          172
        else
          173
  else
    if q.val < 188 then
      if q.val < 186 then
        if q.val < 185 then
          174
        else
          175
      else
        if q.val < 187 then
          176
        else
          177
    else
      if q.val < 190 then
        if q.val < 189 then
          178
        else
          179
      else
        if q.val < 191 then
          180
        else
          181

def mapState344_12 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 200 then
    if q.val < 196 then
      if q.val < 194 then
        if q.val < 193 then
          182
        else
          183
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
          191
      else
        if q.val < 203 then
          192
        else
          193
    else
      if q.val < 206 then
        if q.val < 205 then
          194
        else
          184
      else
        if q.val < 207 then
          195
        else
          196

def mapState344_13 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 216 then
    if q.val < 212 then
      if q.val < 210 then
        if q.val < 209 then
          197
        else
          243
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
          203
  else
    if q.val < 220 then
      if q.val < 218 then
        if q.val < 217 then
          204
        else
          205
      else
        if q.val < 219 then
          206
        else
          207
    else
      if q.val < 222 then
        if q.val < 221 then
          152
        else
          185
      else
        if q.val < 223 then
          208
        else
          256

def mapState344_14 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 232 then
    if q.val < 228 then
      if q.val < 226 then
        if q.val < 225 then
          209
        else
          210
      else
        if q.val < 227 then
          211
        else
          212
    else
      if q.val < 230 then
        if q.val < 229 then
          213
        else
          214
      else
        if q.val < 231 then
          215
        else
          255
  else
    if q.val < 236 then
      if q.val < 234 then
        if q.val < 233 then
          216
        else
          217
      else
        if q.val < 235 then
          218
        else
          219
    else
      if q.val < 238 then
        if q.val < 237 then
          220
        else
          221
      else
        if q.val < 239 then
          222
        else
          223

def mapState344_15 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 248 then
    if q.val < 244 then
      if q.val < 242 then
        if q.val < 241 then
          192
        else
          224
      else
        if q.val < 243 then
          225
        else
          226
    else
      if q.val < 246 then
        if q.val < 245 then
          194
        else
          227
      else
        if q.val < 247 then
          228
        else
          229
  else
    if q.val < 252 then
      if q.val < 250 then
        if q.val < 249 then
          230
        else
          231
      else
        if q.val < 251 then
          232
        else
          187
    else
      if q.val < 254 then
        if q.val < 253 then
          233
        else
          234
      else
        if q.val < 255 then
          235
        else
          236

def mapState344_16 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 264 then
    if q.val < 260 then
      if q.val < 258 then
        if q.val < 257 then
          237
        else
          238
      else
        if q.val < 259 then
          239
        else
          240
    else
      if q.val < 262 then
        if q.val < 261 then
          241
        else
          242
      else
        if q.val < 263 then
          243
        else
          244
  else
    if q.val < 268 then
      if q.val < 266 then
        if q.val < 265 then
          245
        else
          246
      else
        if q.val < 267 then
          247
        else
          164
    else
      if q.val < 270 then
        if q.val < 269 then
          248
        else
          249
      else
        if q.val < 271 then
          250
        else
          251

def mapState344_17 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 280 then
    if q.val < 276 then
      if q.val < 274 then
        if q.val < 273 then
          252
        else
          253
      else
        if q.val < 275 then
          254
        else
          255
    else
      if q.val < 278 then
        if q.val < 277 then
          256
        else
          257
      else
        if q.val < 279 then
          258
        else
          259
  else
    if q.val < 284 then
      if q.val < 282 then
        if q.val < 281 then
          260
        else
          261
      else
        if q.val < 283 then
          262
        else
          263
    else
      if q.val < 286 then
        if q.val < 285 then
          264
        else
          265
      else
        if q.val < 287 then
          266
        else
          267

def mapState344_18 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 296 then
    if q.val < 292 then
      if q.val < 290 then
        if q.val < 289 then
          268
        else
          269
      else
        if q.val < 291 then
          270
        else
          271
    else
      if q.val < 294 then
        if q.val < 293 then
          272
        else
          273
      else
        if q.val < 295 then
          274
        else
          157
  else
    if q.val < 300 then
      if q.val < 298 then
        if q.val < 297 then
          275
        else
          276
      else
        if q.val < 299 then
          277
        else
          278
    else
      if q.val < 302 then
        if q.val < 301 then
          279
        else
          280
      else
        if q.val < 303 then
          281
        else
          282

def mapState344_19 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 312 then
    if q.val < 308 then
      if q.val < 306 then
        if q.val < 305 then
          282
        else
          283
      else
        if q.val < 307 then
          284
        else
          285
    else
      if q.val < 310 then
        if q.val < 309 then
          286
        else
          287
      else
        if q.val < 311 then
          288
        else
          289
  else
    if q.val < 316 then
      if q.val < 314 then
        if q.val < 313 then
          289
        else
          290
      else
        if q.val < 315 then
          291
        else
          292
    else
      if q.val < 318 then
        if q.val < 317 then
          293
        else
          294
      else
        if q.val < 319 then
          295
        else
          296

def mapState344_20 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 328 then
    if q.val < 324 then
      if q.val < 322 then
        if q.val < 321 then
          297
        else
          298
      else
        if q.val < 323 then
          299
        else
          300
    else
      if q.val < 326 then
        if q.val < 325 then
          301
        else
          302
      else
        if q.val < 327 then
          302
        else
          303
  else
    if q.val < 332 then
      if q.val < 330 then
        if q.val < 329 then
          304
        else
          305
      else
        if q.val < 331 then
          306
        else
          307
    else
      if q.val < 334 then
        if q.val < 333 then
          308
        else
          309
      else
        if q.val < 335 then
          310
        else
          311

def mapState344_21 (q : Fin 344) (_l0 _h : Fin 2) : Fin 320 :=
  if q.val < 340 then
    if q.val < 338 then
      if q.val < 337 then
        312
      else
        313
    else
      if q.val < 339 then
        314
      else
        315
  else
    if q.val < 342 then
      if q.val < 341 then
        316
      else
        317
    else
      if q.val < 343 then
        318
      else
        319

def mapState344 (q : Fin 344) (l0 h : Fin 2) : Fin 320 :=
  if q.val < 176 then
    if q.val < 80 then
      if q.val < 32 then
        if q.val < 16 then
          mapState344_0 q l0 h
        else
          mapState344_1 q l0 h
      else
        if q.val < 48 then
          mapState344_2 q l0 h
        else
          if q.val < 64 then
            mapState344_3 q l0 h
          else
            mapState344_4 q l0 h
    else
      if q.val < 128 then
        if q.val < 96 then
          mapState344_5 q l0 h
        else
          if q.val < 112 then
            mapState344_6 q l0 h
          else
            mapState344_7 q l0 h
      else
        if q.val < 144 then
          mapState344_8 q l0 h
        else
          if q.val < 160 then
            mapState344_9 q l0 h
          else
            mapState344_10 q l0 h
  else
    if q.val < 256 then
      if q.val < 208 then
        if q.val < 192 then
          mapState344_11 q l0 h
        else
          mapState344_12 q l0 h
      else
        if q.val < 224 then
          mapState344_13 q l0 h
        else
          if q.val < 240 then
            mapState344_14 q l0 h
          else
            mapState344_15 q l0 h
    else
      if q.val < 304 then
        if q.val < 272 then
          mapState344_16 q l0 h
        else
          if q.val < 288 then
            mapState344_17 q l0 h
          else
            mapState344_18 q l0 h
      else
        if q.val < 320 then
          mapState344_19 q l0 h
        else
          if q.val < 336 then
            mapState344_20 q l0 h
          else
            mapState344_21 q l0 h


def validWin344 (q : Fin 344) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  let idx := l2.val * 16 + l1.val * 8 + l0.val * 4 + h.val * 2 + r0.val
  ((validMask344 q >>> idx) &&& 1) == 1

/-- Local 5-cell window configuration `(q, pos, c0, c1, c2, c3, c4)` for simulating 1..3-step
local bounces of `zf_320` without ever reading outside `{l2, l1, l0, h, r0}`. -/
abbrev WinCfg := Fin 320 × Fin 5 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

def mkWinTape (L3 R1 : ListBlank (Fin 2)) (pos : Fin 5)
    (c0 c1 c2 c3 c4 : Fin 2) : Tape (Fin 2) :=
  match pos.val with
  | 0 => ⟨c0, L3, (((R1.cons c4).cons c3).cons c2).cons c1⟩
  | 1 => ⟨c1, L3.cons c0, ((R1.cons c4).cons c3).cons c2⟩
  | 2 => ⟨c2, (L3.cons c0).cons c1, (R1.cons c4).cons c3⟩
  | 3 => ⟨c3, ((L3.cons c0).cons c1).cons c2, R1.cons c4⟩
  | _ => ⟨c4, (((L3.cons c0).cons c1).cons c2).cons c3, R1⟩

def cfgOfWin (L3 R1 : ListBlank (Fin 2)) (cfg : WinCfg) : Cfg 320 2 :=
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

def stepWin320 (cfg : WinCfg) : Option WinCfg :=
  let (q, pos, c0, c1, c2, c3, c4) := cfg
  match pos.val with
  | 0 =>
    match zf320Trans q c0 with
    | some (w, .right, q') => some (q', 1, w, c1, c2, c3, c4)
    | _ => none
  | 1 =>
    match zf320Trans q c1 with
    | some (w, .left, q') => some (q', 0, c0, w, c2, c3, c4)
    | some (w, .right, q') => some (q', 2, c0, w, c2, c3, c4)
    | none => none
  | 2 =>
    match zf320Trans q c2 with
    | some (w, .left, q') => some (q', 1, c0, c1, w, c3, c4)
    | some (w, .right, q') => some (q', 3, c0, c1, w, c3, c4)
    | none => none
  | 3 =>
    match zf320Trans q c3 with
    | some (w, .left, q') => some (q', 2, c0, c1, c2, w, c4)
    | some (w, .right, q') => some (q', 4, c0, c1, c2, w, c4)
    | none => none
  | _ =>
    match zf320Trans q c4 with
    | some (w, .left, q') => some (q', 3, c0, c1, c2, c3, w)
    | _ => none

theorem stepWin320_sound (L3 R1 : ListBlank (Fin 2)) (cfg cfg' : WinCfg)
    (hs : stepWin320 cfg = some cfg') :
    step candM (cfgOfWin L3 R1 cfg) = some (cfgOfWin L3 R1 cfg') := by
  rcases cfg with ⟨q, ⟨p, hp⟩, c0, c1, c2, c3, c4⟩
  match p with
  | 0 =>
    simp only [stepWin320] at hs
    rcases htr : zf320Trans q c0 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left => cases hs
      | right =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf320Trans_eq, htr, Tape.write, Tape.move]
  | 1 =>
    simp only [stepWin320] at hs
    rcases htr : zf320Trans q c1 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf320Trans_eq, htr, Tape.write, Tape.move]
  | 2 =>
    simp only [stepWin320] at hs
    rcases htr : zf320Trans q c2 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf320Trans_eq, htr, Tape.write, Tape.move]
  | 3 =>
    simp only [stepWin320] at hs
    rcases htr : zf320Trans q c3 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d <;> cases hs <;>
        simp [cfgOfWin, mkWinTape, step, zf320Trans_eq, htr, Tape.write, Tape.move]
  | 4 =>
    simp only [stepWin320] at hs
    rcases htr : zf320Trans q c4 with _ | ⟨w, d, q'⟩
    · rw [htr] at hs; cases hs
    · rw [htr] at hs
      cases d with
      | left =>
        cases hs
        simp [cfgOfWin, mkWinTape, step, zf320Trans_eq, htr, Tape.write, Tape.move]
      | right => cases hs
  | _ + 5 => exfalso; omega

def reachesWin320 : ℕ → WinCfg → WinCfg → Bool
  | 0, _, _ => false
  | fuel + 1, cur, tgt =>
    match stepWin320 cur with
    | none => false
    | some nxt => if nxt == tgt then true else reachesWin320 fuel nxt tgt

theorem reachesWin320_sound (L3 R1 : ListBlank (Fin 2)) (fuel : ℕ) (cur tgt : WinCfg)
    (hr : reachesWin320 fuel cur tgt = true) :
    Relation.TransGen (fun a b => step candM a = some b)
      (cfgOfWin L3 R1 cur) (cfgOfWin L3 R1 tgt) := by
  induction fuel generalizing cur with
  | zero => simp [reachesWin320] at hr
  | succ fuel ih =>
    simp only [reachesWin320] at hr
    rcases hs : stepWin320 cur with _ | nxt
    · rw [hs] at hr; cases hr
    · rw [hs] at hr
      have hstep := stepWin320_sound L3 R1 cur nxt hs
      by_cases heq : nxt = tgt
      · subst heq; exact Relation.TransGen.single hstep
      · have hne : (nxt == tgt) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
        exact Relation.TransGen.head hstep (ih nxt hr)

def checkWin344 (q : Fin 344) (l2 l1 l0 h r0 : Fin 2) : Bool :=
  if !validWin344 q l2 l1 l0 h r0 then true
  else
    let q20 := mapState344 q l0 h
    match zf344Trans q h with
    | none => (zf320Trans q20 h).isNone
    | some (w, .left, q') =>
      validWin344 q' 0 l2 l1 l0 w &&
      validWin344 q' 1 l2 l1 l0 w &&
      reachesWin320 5 (q20, 3, l2, l1, l0, h, r0) (mapState344 q' l1 l0, 2, l2, l1, l0, w, r0)
    | some (w, .right, q') =>
      validWin344 q' l1 l0 w r0 0 &&
      validWin344 q' l1 l0 w r0 1 &&
      reachesWin320 5 (q20, 3, l2, l1, l0, h, r0) (mapState344 q' w r0, 4, l2, l1, l0, w, r0)

def checkState344 (q : Fin 344) : Bool :=
  let chkB (f : Fin 2 → Bool) := f 0 && f 1
  chkB fun l2 => chkB fun l1 => chkB fun l0 => chkB fun h => chkB fun r0 =>
    checkWin344 q l2 l1 l0 h r0

def allBelow344 (p : Fin 344 → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => (if h : n < 344 then p ⟨n, h⟩ else true) && allBelow344 p n

theorem of_allBelow344 {p : Fin 344 → Bool} (h : allBelow344 p 344 = true) (q : Fin 344) :
    p q = true := by
  have aux : ∀ m, allBelow344 p m = true → ∀ j : Fin 344, j.val < m → p j = true := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      simp only [allBelow344, Bool.and_eq_true] at hm
      by_cases heq : j.val = m
      · have hlt : m < 344 := by omega
        have hjm : j = ⟨m, hlt⟩ := by ext; exact heq
        rw [hjm]
        simpa [hlt] using hm.1
      · exact ih hm.2 j (by omega)
  exact aux 344 h q q.isLt

set_option maxHeartbeats 0 in
-- Exhaustive kernel verification over all 344 states and 32 local `(3, 1)` tape windows.
theorem checkState344_all : allBelow344 checkState344 344 = true := by
  rfl

theorem checkWin344_true (q : Fin 344) (l2 l1 l0 h r0 : Fin 2) :
    checkWin344 q l2 l1 l0 h r0 = true := by
  have hq := of_allBelow344 checkState344_all q
  dsimp only [checkState344] at hq
  have h01 : ∀ {f : Fin 2 → Bool}, (f 0 && f 1) = true → ∀ b : Fin 2, f b = true := by
    intro f hf b
    simp only [Bool.and_eq_true] at hf
    rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases b with rfl | rfl
    · exact hf.1
    · exact hf.2
  have h1 := h01 (f := fun l2 =>
    (((checkWin344 q l2 0 0 0 0 && checkWin344 q l2 0 0 0 1) &&
      (checkWin344 q l2 0 0 1 0 && checkWin344 q l2 0 0 1 1)) &&
     ((checkWin344 q l2 0 1 0 0 && checkWin344 q l2 0 1 0 1) &&
      (checkWin344 q l2 0 1 1 0 && checkWin344 q l2 0 1 1 1))) &&
    (((checkWin344 q l2 1 0 0 0 && checkWin344 q l2 1 0 0 1) &&
      (checkWin344 q l2 1 0 1 0 && checkWin344 q l2 1 0 1 1)) &&
     ((checkWin344 q l2 1 1 0 0 && checkWin344 q l2 1 1 0 1) &&
      (checkWin344 q l2 1 1 1 0 && checkWin344 q l2 1 1 1 1)))) hq l2
  have h2 := h01 (f := fun l1 =>
    ((checkWin344 q l2 l1 0 0 0 && checkWin344 q l2 l1 0 0 1) &&
     (checkWin344 q l2 l1 0 1 0 && checkWin344 q l2 l1 0 1 1)) &&
    ((checkWin344 q l2 l1 1 0 0 && checkWin344 q l2 l1 1 0 1) &&
     (checkWin344 q l2 l1 1 1 0 && checkWin344 q l2 l1 1 1 1))) h1 l1
  have h3 := h01 (f := fun l0 =>
    (checkWin344 q l2 l1 l0 0 0 && checkWin344 q l2 l1 l0 0 1) &&
    (checkWin344 q l2 l1 l0 1 0 && checkWin344 q l2 l1 l0 1 1)) h2 l0
  have h4 := h01 (f := fun h => checkWin344 q l2 l1 l0 h 0 && checkWin344 q l2 l1 l0 h 1) h3 h
  exact h01 (f := fun r0 => checkWin344 q l2 l1 l0 h r0) h4 r0

def Rel320 (c₁ : Cfg 344 2) (c₂ : Cfg 320 2) : Prop :=
  validWin344 c₁.state c₁.tape.left.tail.tail.head c₁.tape.left.tail.head
    c₁.tape.left.head c₁.tape.head c₁.tape.right.head = true ∧
  c₂ = ⟨mapState344 c₁.state c₁.tape.left.head c₁.tape.head, c₁.tape⟩

theorem respects320 : Respects (step zf344) (step candM) Rel320 := by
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
  have hchk := checkWin344_true q l2 l1 l0 h r0
  simp only [checkWin344, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [step, zf344]
  rcases htr : zf344Trans q h with _ | ⟨w, d, q'⟩
  · rw [htr] at hchk
    simp only [Option.isNone_iff_eq_none] at hchk
    change (candM.transition (mapState344 q l0 h) h).map _ = none
    rw [zf320Trans_eq, hchk]
    rfl
  · rw [htr] at hchk
    cases d with
    | left =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hv0, hv1⟩, hreach⟩ := hchk
      have hreach' := reachesWin320_sound L3 R1 5 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState344 q l0 h, 3, l2, l1, l0, h, r0) =
          ⟨mapState344 q l0 h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .left = mkWinTape L3 R1 2 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState344 q' l1 l0, 2, l2, l1, l0, w, r0) =
          ⟨mapState344 q' ((T.write w).move .left).left.head ((T.write w).move .left).head,
            (T.write w).move .left⟩ := by
        simp only [cfgOfWin, htgt_tape, mkWinTape, Fin.val_two, ListBlank.head_cons]
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState344 q' ((T.write w).move .left).left.head ((T.write w).move .left).head,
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
      have hreach' := reachesWin320_sound L3 R1 5 _ _ hreach
      have hsrc : cfgOfWin L3 R1 (mapState344 q l0 h, 3, l2, l1, l0, h, r0) =
          ⟨mapState344 q l0 h, T⟩ := by
        simp only [cfgOfWin, ← hT]
      have htgt_tape : (T.write w).move .right = mkWinTape L3 R1 4 l2 l1 l0 w r0 := by
        conv_lhs => rw [hT]
        simp [mkWinTape, Tape.write, Tape.move]
      have htgt : cfgOfWin L3 R1 (mapState344 q' w r0, 4, l2, l1, l0, w, r0) =
          ⟨mapState344 q' ((T.write w).move .right).left.head ((T.write w).move .right).head,
            (T.write w).move .right⟩ := by
        simp only [cfgOfWin, htgt_tape, mkWinTape, ListBlank.head_cons]
      rw [hsrc, htgt] at hreach'
      refine ⟨⟨mapState344 q' ((T.write w).move .right).left.head ((T.write w).move .right).head,
        (T.write w).move .right⟩, ⟨?_, rfl⟩, hreach'⟩
      dsimp only
      rw [htgt_tape]
      simp only [mkWinTape, ListBlank.head_cons, ListBlank.tail_cons]
      rcases ConjectureMachines.Semantics.Riemann.Layer1.fin2_cases R1.head with hR1 | hR1
      · rw [hR1]; exact hv0
      · rw [hR1]; exact hv1

/-! ## 4. Halting Equivalence (`Halts zf_320 ↔ Halts zf_327`) -/

theorem rel_root : Rel320 ⟨343, rootTape prefix17 20⟩ ⟨319, rootTape prefix17 20⟩ := by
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
  rw [tr_eval_dom' respects320 rel_root]
  rw [zf344_halts_from_root20_iff_zf393RegHalts (pre := prefix17)]
  rw [← ConjectureMachines.Zf393.Layer1.halts_zf393_iff_zf393RegHalts]
  exact (Zf327.candidate_equivalent.trans
    (Zf335.candidate_equivalent.trans
      (Zf341.candidate_equivalent.trans
        (Zf359.candidate_equivalent.trans
          (Zf364.candidate_equivalent.trans
            (Zf376.candidate_equivalent.trans
              (Zf379.candidate_equivalent.trans Zf380.candidate_equivalent))))))).symm

end ConjectureMachines.Zf320
