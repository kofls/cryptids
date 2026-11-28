# ZF Set Theory Consistency Machine (`364 -> 359` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing [`artifacts/zf_364/machine.txt`](../zf_364/machine.txt), [`artifacts/zf_376/machine.txt`](../zf_376/machine.txt), [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `364 -> 359` states (`-5` states over `zf_364`, `-21` states over `zf_380`, `-34` states / `-8.65%` over `zf_393`; reducing `727` non-halting transitions to `717` non-halting transitions)
* **Bootstrap & Runtime:** `2,291`-step bootstrap to `main().0` (`17.4x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`1 :: replicate 16 0`) and maximum register-slot requirement `54` (reached at abstract step `53`)
* **Machine SHA-256:** `e1a0ae4bbf39d7023baab857a061e039387fd6e4a47b6c99ef7ae5a7be596086` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf359.lean`](../../Cryptids/Zf359.lean) & [`Cryptids/Zf390.lean`](../../Cryptids/Zf390.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_359` factors through an intermediate 390-state machine `Zf390.zf390` (`393 -> 390 -> 359`) in four layers:

1. **Unified Associative Top-DAG (`A_set`) Compression (`218 -> 213` internal nodes, `-5` states):**
   - Beyond `main()` (`188` nodes), 30 additional non-main nodes (`push`, `pair`, `unpair`, and all 17 WFF builders `v_1, v_2, v_3, wn, weq, wel, wi, wal, wa, wex`) are 100% self-contained (`esc = (0, 0)`) and exclusively called from `main()`.
   - Inlining all 30 into a single unified associative SLP `A_set` (`218` nodes, `2,106` flat leaves over `36` external terminals) enables bounce-merge-aware SLP compression down to `213` nodes while preserving the exact `2,106`-leaf flattening (`Cryptids/Zf390.lean`, `checkLeaf_all`) with maximum consecutive zero run `max_z = 8` (`dagSafe390_root`, `scanZerosOk8`) and maximum register-slot requirement `54` (reached at abstract step `53`, `sim53_reaches_54`).
2. **Elimination of `4.dispatch.9` (`-1` dispatch state vs. `zf_393`):**
   - Since `max_z = 8`, `4.dispatch.9` (`State 59` in `zf_393`) is eliminated, redirecting `(4.dispatch.8, 0)` directly to `5.root` (`Zf390`).
3. **6-State Bootstrap (`0..5`, `2,291` steps to `main().0`, net `-3` states vs. `zf_393`):**
   - Replaces `zf_393`'s `9` bootstrap/continue states (`0..4`, `65..68`) with the 6-state bootstrap (`0..5`), reaching `main().0` (`State 358`) at step `2,291` on the canonical root tape `rootTape (1 :: replicate 16 0) 20`.
4. **31 Post-Boot Local Tape-Bounce State Merges (`390 -> 359`):**
   - Preserves the `7` tiny non-`A_set` bounce helper patterns (`h116, h233, h234, h235, h354, h358, h284`) while sculpting the unified `A_set` DAG to create `20` disjoint bounce merges across `main()` + WFF + `pair`/`push` on top of the `11` non-`A_set` post-boot merges (`390 - 31 = 359`, including the net `-3` bootstrap savings).
   - Verified in `Cryptids/Zf359.lean` via a unified 5-cell local window executor (`reachesWin359`) across the exact `3,228`-window `(3, 1)` sliding-window fixpoint (`0` failures across `1, 3, 5, 7, 9`-step bounces).
