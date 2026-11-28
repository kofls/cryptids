# ZF Set Theory Consistency Machine (`380 -> 379` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing the 380-state record machine [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), itself reduced from Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `380 -> 379` states (`-1` state over `zf_380`, `-14` states / `-3.56%` over `zf_393`; reducing `759` non-halting transitions to `757` non-halting transitions)
* **Bootstrap & Runtime:** `2,293`-step bootstrap to `main().0` (`17.3x` faster than `zf_380`'s `39,773`-step bootstrap) with a `17`-block prefix (`35` bits vs. `zf_380`'s `190`-block / `381`-bit prefix), making post-bootstrap register execution `~2.11x` faster (`2,835,615` steps vs. `5,991,205` steps to reach the `1,045`th canonical register state)
* **Machine SHA-256:** `cb2a831098872014455232ec5f1301e316f74a41cddd54ca3b07e12b7167bab5` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf379.lean`](../../Cryptids/Zf379.lean) & [`Cryptids/ZfRootEntry.lean`](../../Cryptids/ZfRootEntry.lean) (Lean 4 kernel, zero axioms for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

In `zf_380`, `373` states (`5..64`, `67..379`) implement the post-bootstrap register machine and `7` states (`0..4`, `65`, `66`) are dedicated exclusively to bootstrapping the tape (never re-entered post-boot). `zf_379` replaces those `7` bootstrap states with a `6`-state bootstrap (`0..5`) and renumbers the `373` post-bootstrap states bijectively onto `6..378`:

1. **6-State Bootstrap (`0..5`, `2,293` steps to `main().0`):**
   - States `0..5` run for `2,264` steps from the all-blank tape and exit via `(4, 1) -> 0L62` into `6.break.0` (`State 62`, corresponding to `zf_380` `State 61`) with `8` contiguous `1`s to the left of the head and `0^11 ++ 110 ++ (10)^27` to the right.
   - `6.break.0` erases the `8` left `1`s, writes the root marker `1`, and bounces through `6.continue.0` -> `4.dispatch.1..9` -> `5.root` to enter `main().0` (`State 96`, corresponding to `zf_380` `State 97`) in `29` additional steps (`t = 2,293`), landing on the canonical root tape `1 · 0^20 · encodeRegs (1 :: replicate 16 0) · regsTape (replicate 11 0)`.
2. **Exact Post-Bootstrap State-Renaming Bisimulation (`6..378` <-> `5..64, 67..379`):**
   - The `373` post-bootstrap states of `zf_380` are syntactically closed and mapped onto `6..378` of `zf_379` via `σ(q) = q + 1` (`5 ≤ q ≤ 64`) and `σ(q) = q - 1` (`67 ≤ q ≤ 379`), verified exhaustively by kernel reduction (`post380_closed_check`, `post380_tr_check`).
3. **Bootstrap-Independent Root-Entry Equivalence (`ZfRootEntry.zf380_halts_from_root_iff`):**
   - Lifting `Zf393.Layer1.tm_simulates_zf393RegStep` (which is already generic in any non-empty prefix `pre`) to any initial slot `≥ 19` and composing with `Zf380.respects` yields `Halts zf_379 ↔ Zf393RegHalts ↔ Halts zf_393 ↔ Halts zf_380`.
