# ZF Set Theory Consistency Machine (`376 -> 364` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing [`artifacts/zf_376/machine.txt`](../zf_376/machine.txt), [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `376 -> 364` states (`-12` states over `zf_376`, `-16` states over `zf_380`, `-29` states / `-7.38%` over `zf_393`; reducing `751` non-halting transitions to `727` non-halting transitions)
* **Bootstrap & Runtime:** `2,289`-step bootstrap to `main().0` (`17.4x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`1 :: replicate 16 0`) and maximum register-slot requirement reduced from `150` (`zf_393`) / `73` (`zf_376`) to `48` (reached at abstract step `38`)
* **Machine SHA-256:** `d1453d5f063e57f13c7ab76489c647c9d8afc4d4564caae9feb16bf9adcabc64` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf364.lean`](../../Cryptids/Zf364.lean) & [`Cryptids/Zf394.lean`](../../Cryptids/Zf394.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_364` factors through an intermediate 394-state machine `Zf394.zf394` (`393 -> 394 -> 364`) in four layers:

1. **Zero-Extra-Node WFF Builder Reassociation (`0` extra states):**
   - Replaces unused internal node `322 = (320, 288)` (`v_4`, which has `0` callers in `main()`) with `322 := (288, 69)`, reassociating `wn` (`392 := (319, 322)`) and `wal.1` (`326 := (320, 322)`). This drops the maximum leading-zero run of all external terminals from `7` to `6` with zero extra states while preserving the exact leaf flattening of every WFF builder (`{321..326, 331, 332, 392}`).
2. **Elimination of BOTH `4.dispatch.8` and `4.dispatch.9` (`-2` dispatch states vs. `zf_393`, `-1` vs. `zf_376`):**
   - Bounce-merge-aware associative SLP reassociation of `main()` (`188` internal nodes) keeps the maximum consecutive zero run along every walked call-stack path at `≤ 7` (`max_z = 7`, verified statically by `dagSafe394_root` and `scanZerosOk7`) and maximum register-slot requirement at `48` (reached at abstract step `38`, `sim38_reaches_48`), allowing both `4.dispatch.8` and `4.dispatch.9` to be removed (`(4.dispatch.7, 0)` jumps directly to `5.root`).
   - In `Cryptids/Zf394.lean`, an exact 579-leaf bijection covering `main()` + `{321..326, 331, 332, 392}` establishes `zf394_halts_from_root20_iff_zf393RegHalts`.
3. **6-State Bootstrap (`0..5`, `2,289` steps to `main().0`, net `-3` states vs. `zf_393`):**
   - Replaces `zf_393`'s `9` bootstrap/continue states (`0..4`, `65..68`) with the 6-state bootstrap (`0..5`), reaching `main().0` (`State 363`) at step `2,289` (`2` steps faster than `zf_376` due to the shorter 7-zero return scanner) on the canonical root tape `rootTape (1 :: replicate 16 0) 20`.
4. **30 Disjoint Local Tape-Bounce State Merges (`-30` states vs. `zf394`):**
   - Preserves only the `6` tiny non-main bounce helper patterns (`100, 101, 102, 154, 197, 273`) while sculpting `main()` to create `19` new disjoint bounce merges (including merging `v_3()` (`321`) with `wel().1` (`328`) via `wal().1` (`326`)) on top of the `11` post-boot non-main merges = `30` total merges (`394 - 30 = 364`).
   - Verified in `Cryptids/Zf364.lean` via a unified 5-cell local window executor (`reachesWin364`) across the exact `3,256`-window `(3, 1)` sliding-window fixpoint (`0` failures across `1, 3, 5, 7, 9`-step bounces).
