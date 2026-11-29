/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf380
public import Cryptids.Zf379
public import Cryptids.Zf376
public import Cryptids.Zf364
public import Cryptids.Zf359
public import Cryptids.Zf341
public import Cryptids.Zf335
public import Cryptids.Zf327
public import Cryptids.Zf320
public import Cryptids.Zf318
public import Cryptids.Semantics.Zf393.Backend
public import Cryptids.Semantics.Zf393.Program

/-!
# End-to-End Semantics of `zf_393` through `zf_318`

Combines:
1. [`Cryptids.Zf393`](./../Zf393.lean), [`Cryptids.Zf380`](./../Zf380.lean),
   [`Cryptids.Zf379`](./../Zf379.lean), [`Cryptids.Zf376`](./../Zf376.lean),
   [`Cryptids.Zf364`](./../Zf364.lean), [`Cryptids.Zf359`](./../Zf359.lean),
   [`Cryptids.Zf341`](./../Zf341.lean), [`Cryptids.Zf335`](./../Zf335.lean),
   [`Cryptids.Zf327`](./../Zf327.lean), [`Cryptids.Zf320`](./../Zf320.lean),
   [`Cryptids.Zf318`](./../Zf318.lean), and
   [`Cryptids.Semantics.Zf393.Backend`](./Zf393/Backend.lean): the 39,773-step bootstrap,
   moving `00` register-selection invariant, self-cleaning register gadgets, and exact simulation
   equivalence `ConjectureMachines.Halts zf393 ↔ Zf393RegHalts`; and
2. [`Cryptids.Semantics.Zf393.Program`](./Zf393/Program.lean): evaluation of all 324 control-DAG
   states (`69..392`), the 125-step `main()` spine (`99..223`), and soundness & completeness of
   `zf393MainStep` against O'Rear's `ZFProvable` (`Zf393RegHalts ↔ ZFInconsistent`).

Together with `Cryptids.Semantics.Zf.not_zfInconsistent` (soundness of `ZFProvable` in Mathlib's
`ZFSet.{0}`), `ConjectureMachines.Zf380.candidate_equivalent`,
`ConjectureMachines.Zf379.candidate_equivalent`,
`ConjectureMachines.Zf376.candidate_equivalent`,
`ConjectureMachines.Zf364.candidate_equivalent`,
`ConjectureMachines.Zf359.candidate_equivalent`, and
`ConjectureMachines.Zf341.candidate_equivalent`, this establishes:
- `halts_zf393_iff_zfInconsistent : ConjectureMachines.Halts zf393 ↔ ZFInconsistent`
- `not_halts_zf393 : ¬ ConjectureMachines.Halts zf393`
- `halts_candidate_iff_zfInconsistent` and `not_halts_candidate` for
  `Zf380`, `Zf379`, `Zf376`, `Zf364`, `Zf359`, and `Zf341`.
-/

@[expose] public section

namespace ConjectureMachines.Zf393

open Turing (Dir)
open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- **Main Theorem for `zf_393`**: Andrew Wade's 393-state Turing machine `zf393` halts from the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_zf393_iff_zfInconsistent :
    ConjectureMachines.Halts zf393 ↔ ZFInconsistent :=
  Layer1.halts_zf393_iff_zf393RegHalts.trans Layer2.zf393RegHalts_iff_zfInconsistent

/-- **Unconditional Non-Halting of `zf_393`**: Since `ZFProvable` is sound in Mathlib's
`ZFSet.{0}` (`not_zfInconsistent`), `zf393` never halts on the blank tape. -/
theorem not_halts_zf393 : ¬ ConjectureMachines.Halts zf393 := by
  rw [halts_zf393_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf393

namespace ConjectureMachines.Zf380.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 380-state record machine `zf_380` (`ConjectureMachines.Zf380.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf380.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf380.candidate_equivalent.trans
    ConjectureMachines.Zf393.halts_zf393_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 380-state
record machine `zf_380` (`ConjectureMachines.Zf380.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf380.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf380.Semantics

namespace ConjectureMachines.Zf379.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 379-state record machine `zf_379` (`ConjectureMachines.Zf379.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf379.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf379.candidate_equivalent.trans
    ConjectureMachines.Zf380.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 379-state
record machine `zf_379` (`ConjectureMachines.Zf379.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf379.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf379.Semantics

namespace ConjectureMachines.Zf376.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 376-state record machine `zf_376` (`ConjectureMachines.Zf376.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf376.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf376.candidate_equivalent.trans
    ConjectureMachines.Zf379.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 376-state
record machine `zf_376` (`ConjectureMachines.Zf376.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf376.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf376.Semantics

namespace ConjectureMachines.Zf364.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 364-state record machine `zf_364` (`ConjectureMachines.Zf364.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf364.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf364.candidate_equivalent.trans
    ConjectureMachines.Zf376.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 364-state
record machine `zf_364` (`ConjectureMachines.Zf364.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf364.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf364.Semantics

namespace ConjectureMachines.Zf359.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 359-state record machine `zf_359` (`ConjectureMachines.Zf359.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf359.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf359.candidate_equivalent.trans
    ConjectureMachines.Zf364.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 359-state
record machine `zf_359` (`ConjectureMachines.Zf359.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf359.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf359.Semantics

namespace ConjectureMachines.Zf341.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 341-state record machine `zf_341` (`ConjectureMachines.Zf341.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf341.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf341.candidate_equivalent.trans
    ConjectureMachines.Zf359.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 341-state
record machine `zf_341` (`ConjectureMachines.Zf341.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf341.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf341.Semantics

namespace ConjectureMachines.Zf335.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 335-state record machine `zf_335` (`ConjectureMachines.Zf335.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf335.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf335.candidate_equivalent.trans
    ConjectureMachines.Zf341.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 335-state
record machine `zf_335` (`ConjectureMachines.Zf335.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf335.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf335.Semantics

namespace ConjectureMachines.Zf327.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 327-state record machine `zf_327` (`ConjectureMachines.Zf327.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf327.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf327.candidate_equivalent.trans
    ConjectureMachines.Zf335.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 327-state
record machine `zf_327` (`ConjectureMachines.Zf327.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf327.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf327.Semantics

namespace ConjectureMachines.Zf320.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 320-state record machine `zf_320` (`ConjectureMachines.Zf320.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf320.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf320.candidate_equivalent.trans
    ConjectureMachines.Zf327.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 320-state
record machine `zf_320` (`ConjectureMachines.Zf320.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf320.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf320.Semantics

namespace ConjectureMachines.Zf318.Semantics

open ConjectureMachines ConjectureMachines.Semantics.Zf

/-- The 318-state record machine `zf_318` (`ConjectureMachines.Zf318.candidate`) halts on the
blank tape if and only if O'Rear's `zf2.nql` Hilbert system proves `v₀ ∈ v₀` (`ZFInconsistent`). -/
theorem halts_candidate_iff_zfInconsistent :
    Halts ConjectureMachines.Zf318.candidate ↔ ZFInconsistent :=
  ConjectureMachines.Zf318.candidate_equivalent.trans
    ConjectureMachines.Zf320.Semantics.halts_candidate_iff_zfInconsistent

/-- Since `ZFProvable` is sound in Mathlib's `ZFSet.{0}` (`not_zfInconsistent`), the 318-state
record machine `zf_318` (`ConjectureMachines.Zf318.candidate`) never halts on the blank tape. -/
theorem not_halts_candidate : ¬ Halts ConjectureMachines.Zf318.candidate := by
  rw [halts_candidate_iff_zfInconsistent]
  exact not_zfInconsistent

end ConjectureMachines.Zf318.Semantics

end
