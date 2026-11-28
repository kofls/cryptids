# ZF Set Theory Consistency Machine (`359 -> 341` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing [`artifacts/zf_359/machine.txt`](../zf_359/machine.txt), [`artifacts/zf_364/machine.txt`](../zf_364/machine.txt), [`artifacts/zf_376/machine.txt`](../zf_376/machine.txt), [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `359 -> 341` states (`-18` states over `zf_359`, `-39` states over `zf_380`, `-52` states / `-13.23%` over `zf_393`; reducing `717` non-halting transitions to `680` non-halting transitions)
* **Bootstrap & Runtime:** `2,291`-step bootstrap to `main().0` (`17.4x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`1 :: replicate 16 0`) and maximum register-slot requirement `49` (reached at abstract step `42`)
* **Machine SHA-256:** `efbcebe039f60e1f07fda851ef866d7a28d78f6ebd744f48e4ff3fa0c349ba40` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf341.lean`](../../Cryptids/Zf341.lean) & [`Cryptids/Zf367.lean`](../../Cryptids/Zf367.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_341` factors through an intermediate 367-state machine `Zf367.zf367` (`393 -> 367 -> 341`) combining six register-level algebraic reductions with unified SLP call-tree compression and local tape-bounce merging:

1. **Six Register-Level Algebraic Reductions (`393 -> 367` intermediate machine `Zf367`):**
   - **`cons()` reuses `pair(scratch1, topwff, wffstack)` (`-6` net states):** Eliminates `pair(scratch2, scratch1, topwff)` and its 10 exclusive helper states by moving `topwff` to `wffstack` via a single new `while_top_to_wff` loop and expanding `cons()` into 6 associative leaves inside `A_set`.
   - **`select()` reuses `node_166.0` (`-5` net states):** Eliminates `unpair(topwff, scratch2, wffstack)` and `if_decnz(axiomcode, 64).0`.
   - **Commuted & Right-Associated 2-Increment `while_decnz` Loops (`-8` net states):** All two-increment `while_decnz` loops share the common tail `S_sc1 = (0R -> 3.scratch1.inc, 1L -> 6.continue.2)`, also merging `while_decnz(param1, 85)` into `while_decnz(param1, 43)` and `if_eq(scratch2, scratch3, 88).1` into `par1().1`.
   - **Elimination of `6.break.2` (`-1` state):** Routes `if_eq().n_097.0.2` through `while_decnz(scratch2, ())` and `3.scratch3.inc` into the shared `6.break.1` exit with identical registers.
   - **Elimination of `6.continue.3` (`-1` state):** Left-associates `unpair().n_005` so both `unpair` back-edges use `6.continue.2`.
   - **Header Reordering + Unified `A_set` SLP Compression (`211` internal nodes, `max_z = 8`):** Reorders `main()` header clears to reuse `cparam(param2).1` and `cparam(param3).1`, compresses the `2,891`-leaf unified call tree to `211` states with `max_z = 8` (eliminating `4.dispatch.9`), and achieves maximum register-slot requirement `49` (reached at abstract step `42`, `sim42_reaches_49`).
2. **6-State Bootstrap (`0..5`, `2,291` steps to `main().0`):**
   - Replaces the 5 placeholder boot states with the 6-state bootstrap (`0..5`), reaching `main().0` (`State 340`) at step `2,291` on the canonical root tape `rootTape (1 :: replicate 16 0) 20`.
3. **26 Post-Boot Local Tape-Bounce & Control Eliminations (`367 -> 341`):**
   - Applies 25 sculpted `0R/0L` bounce merges plus 1 post-pass super-merge (`while_decnz(param3, 82).0 -> while_decnz(param3, 43).0`), redirects `(1.sel.f, 0)` directly to `1.sel`, and eliminates **both** `6.continue.1` and `6.continue.2` (`-2` states) via a `(q, l0, h)`-indexed state map `mapState367`.
   - Verified in `Cryptids/Zf341.lean` via a unified 5-cell local window executor (`reachesWin341`, maximum bounce length `3` steps) across the exact `3,286`-window `(3, 1)` sliding-window fixpoint (`Respects`).
