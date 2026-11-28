# ZF Set Theory Consistency Machine (`379 -> 376` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing the 379-state record machine [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), itself reduced from [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt) and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `379 -> 376` states (`-3` states over `zf_379`, `-4` states over `zf_380`, `-17` states / `-4.33%` over `zf_393`; reducing `757` non-halting transitions to `751` non-halting transitions)
* **Bootstrap & Runtime:** `2,291`-step bootstrap to `main().0` (`17.4x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`1 :: replicate 16 0`) and maximum `main()` call-stack depth reduced from `123` to `48` (max register-slot requirement reduced from `150` to `73`)
* **Machine SHA-256:** `c9b0814a5bcda1469304af244f2816d992f3f73b0de263cfbbe087d3e1db17bf` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf376.lean`](../../Cryptids/Zf376.lean) & [`Cryptids/Zf391.lean`](../../Cryptids/Zf391.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_376` factors cleanly through an intermediate 391-state machine `Zf391.zf391` (`393 -> 391 -> 376`) in four layers:

1. **Associative SLP DAG Compression of `main()` (`185 -> 184` states, `-1` state):**
   - Wade's `main()` binary call-tree (`185` internal nodes) flattens to a fixed sequence of `330` calls into the `36` primitive subroutine sub-DAGs. Re-parenthesizing `main()` as a compressed Straight-Line Program (SLP) DAG with `184` internal nodes preserves the **exact same 330-leaf sequence** while reducing maximum call-stack depth from `123` to `48`, maximum register-slot requirement from `150` to `73`, and maximum consecutive zeros along any walked path from `9` to `8`.
2. **Elimination of `4.dispatch.9` (`-1` state):**
   - Because no walked call-stack path in `zf391` ever contains `9` consecutive zeros (verified statically by `dagSafe391_root`), the 9th zero-counting return-scanner state `4.dispatch.9` is redundant and removed, redirecting `(4.dispatch.8, 0)` directly to `5.root`.
   - In `Cryptids/Zf391.lean`, `zf391` reaches `slot = 73` in `101` abstract steps (`sim101_reaches_73`) and maintains a 1-to-1 lockstep 330-leaf bisimulation with `Zf393RegHalts` (`zf391_halts_from_root20_iff_zf393RegHalts`).
3. **6-State Bootstrap (`0..5`, `2,291` steps to `main().0`, net `-3` states vs. `zf_393`):**
   - Replaces `zf_393`'s `9` bootstrap/continue states (`0..4`, `65..68`) with the 6-state bootstrap (`0..5`), reaching `main().0` (`State 375`) at step `2,291` (`2` steps faster than `zf_379` due to the shorter 8-zero return scanner) on the canonical root tape `rootTape (1 :: replicate 16 0) 20`.
4. **14 Local Tape-Bounce State Merges (`-12` states vs. `zf391`):**
   - Preserves all `13` post-bootstrap local bounce merges of `zf_380` (with simplified single-branch routing on the compressed `main()` nodes) **plus a brand-new 14th 3-step `LR` bounce merge** combining the newly created SLP node `(wal, wal)` (`q391 = 292`) into `wex().1` (`q391 = 146`) via bounce helper `q391 = 247`.
   - Verified in `Cryptids/Zf376.lean` via a unified 5-cell local window executor (`reachesWin376`) across the exact `3,376`-window `(3, 1)` sliding-window fixpoint (`0` failures across `1, 3, 5, 7, 9`-step bounces).
