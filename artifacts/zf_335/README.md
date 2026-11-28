# ZF Set Theory Consistency Machine (`341 -> 335` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing [`artifacts/zf_341/machine.txt`](../zf_341/machine.txt), [`artifacts/zf_359/machine.txt`](../zf_359/machine.txt), [`artifacts/zf_364/machine.txt`](../zf_364/machine.txt), [`artifacts/zf_376/machine.txt`](../zf_376/machine.txt), [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `341 -> 335` states (`-6` states over `zf_341`, `-45` states over `zf_380`, `-58` states / `-14.76%` over `zf_393`; reducing `680` non-halting transitions to `668` non-halting transitions)
* **Bootstrap & Runtime:** `2,291`-step bootstrap to `main().0` (`17.4x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`1 :: replicate 16 0`) and maximum register-slot requirement `56` (reached at abstract step `61`)
* **Machine SHA-256:** `2991aaf987e8f6a8422a93214b41702c58fd0d41743d5c3038f5c79df3d68957` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf335.lean`](../../Cryptids/Zf335.lean) & [`Cryptids/Zf361.lean`](../../Cryptids/Zf361.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_335` factors through an intermediate 361-state machine `Zf361.zf361` (`393 -> 361 -> 335`) combining eight register-level algebraic reductions with unified SLP call-tree compression and local tape-bounce merging:

1. **Eight Register-Level Algebraic Reductions (`393 -> 361` intermediate machine `Zf361`):**
   - **Six reductions inherited from `Zf367`:** `cons()` reusing `pair(scratch1, topwff, wffstack)`, `select()` reusing `node_166.0`, commuted right-associated 2-inc `while_decnz` loops sharing `S_sc1`, eliminating `6.break.2`, eliminating `6.continue.3`, and reordering header clears.
   - **Reduction 7 (`if_eq` operand swap in `B6a`, `-2` states):** Swaps `scratch2` and `scratch3` in `main().55..60` (`p1 -> sc3`, `p2 -> sc3` reusing `while_decnz(param2, 82).0`, `p3 -> sc2`), eliminating `while_decnz(param2, 99).0` (`-1` non-`A_set` state) and sharing `(p2 -> sc3, sc1 -> p2)` between `B6a` and `DET` (`-1` `A_set` node).
   - **Reduction 8 (Move `GEN`/`DET` to end of `main()` + 4-state `cparam_ge1`, `-4` states):** Moves `GEN` (`ac = 19`) and `DET` (Modus Ponens, `ac ≥ 20`) after `B6b`, `B6c`, and `INF`. Because `GEN` and `DET` sit at the tail of `main()`, `cparam` only tests `ac > 0` instead of `ac = 1`, shrinking `cparam().n_076` from 8 states to 4 states (`66..69`, `-4` non-`A_set` states), and `DET` drops its redundant leading `cparam(param3)` call since `GEN` already popped `W₀` into `param3` whenever `ac ≥ 20`. Equivalence to `Zf393RegHalts` is proved constructively (`[propext, Quot.sound]`) via soundness and completeness of the reordered clause dispatcher for `ZFInconsistent`.
   - **Unified `A_set` SLP Compression (`210` internal nodes, `max_z = 8`):** Compresses the `2,890`-leaf unified call tree to `210` states with `max_z = 8` (eliminating `4.dispatch.9`), achieving maximum register-slot requirement `56` (reached at abstract step `61`, `sim61_reaches_56`).
2. **6-State Bootstrap (`0..5`, `2,291` steps to `main().0`):**
   - Replaces the 5 placeholder boot states with the 6-state bootstrap (`0..5`), reaching `main().0` (`State 334`) at step `2,291` on the canonical root tape `rootTape (1 :: replicate 16 0) 20`.
3. **26 Post-Boot Local Tape-Bounce & Control Eliminations (`361 -> 335`):**
   - Applies 26 post-boot bounce merges (`1` vertical-horizontal super-merge) and eliminates **both** `6.continue.1` and `6.continue.2` (`-2` states) via a `(q, l0, h)`-indexed state map `mapState361`.
   - Verified in `Cryptids/Zf335.lean` via a unified 5-cell local window executor (`reachesWin335`, maximum bounce length `3` steps) across the exact `3,190`-window `(3, 1)` sliding-window fixpoint (`Respects`).
