# ZF Set Theory Consistency Machine (`320 -> 318` States)

* **Domain:** `zf` (2-symbol deterministic Turing machine halting if and only if Zermelo-Fraenkel set theory is inconsistent, reducing [`artifacts/zf_320/machine.txt`](../zf_320/machine.txt), [`artifacts/zf_327/machine.txt`](../zf_327/machine.txt), [`artifacts/zf_335/machine.txt`](../zf_335/machine.txt), [`artifacts/zf_341/machine.txt`](../zf_341/machine.txt), [`artifacts/zf_359/machine.txt`](../zf_359/machine.txt), [`artifacts/zf_364/machine.txt`](../zf_364/machine.txt), [`artifacts/zf_376/machine.txt`](../zf_376/machine.txt), [`artifacts/zf_379/machine.txt`](../zf_379/machine.txt), [`artifacts/zf_380/machine.txt`](../zf_380/machine.txt), and Andrew Wade's 393-state machine [`baselines/tables/zf_393.txt`](../../baselines/tables/zf_393.txt))
* **State Reduction:** `320 -> 318` states (`-2` states over `zf_320`, `-62` states over `zf_380`, `-75` states / `-19.08%` over `zf_393`; reducing `638` non-halting transitions to `634` non-halting transitions)
* **Bootstrap & Runtime:** **5-state, `436`-step bootstrap** to `main().0` (`5.3x` faster than `zf_320`'s `2,291`-step 6-state bootstrap and `91x` faster than `zf_380`'s `39,773`-step bootstrap) on canonical root tape `rootTape [] 9` (`1 0^9 (10)^11`, i.e., `pre = [0]` + 10 zero registers), with maximum register-slot requirement `55` (reached at abstract step `83`)
* **Machine SHA-256:** `78e1daa4bcee40277ae0b566c11834289cc067f8445c74c9dab36c1ad3865afc` ([`machine.txt`](machine.txt))
* **Formal Equivalence Proof:** [`Cryptids/Zf318.lean`](../../Cryptids/Zf318.lean) & [`Cryptids/Zf343.lean`](../../Cryptids/Zf343.lean) (Lean 4 kernel, zero axioms `[]` for `candidate_fewer_states`, constructive axioms `{propext, Quot.sound}` for `candidate_equivalent` and `Semantics.halts_candidate_iff_zfInconsistent`)

## Mathematical Mechanism

`zf_318` factors through an intermediate 343-state 10-register machine `Zf343.zf343` (`393 -> 343 -> 318`) combining three new reductions on top of `zf_320`:

1. **1-State Associative `cparam_pop_if_ac` (`-1` control state vs `Zf344`, zero extra `A_set` leaves):**
   - Collapses the 2-state `cparam_pop_if_ac -> cparam_inc_pop` gadget of `Zf344` into a single state (`cparam_pop_if_ac := (0 -> 3.axiomcode.decnz | 1 -> node_166.0)`), deleting `cparam_inc_pop` (`-1` state).
   - Preserves `axiomcode = 0..16` identically; maps `ac = 17` to a sound 1-pop `B6a` check, `ac = 18` to exact `GEN`, `ac = 19` to a sound 2-pop `GEN`, and `ac >= 20` to exact `DET`.
2. **Left-Spine Rotation of `A_root` + Optimal 10-Register Physical Permutation (`min_slot: 16 -> 9`):**
   - Rotates the left spine of `A_root` from depth `2` to depth `1` (`A_root.0 = if_not_decnz(prooflist, 110).0`) at zero state cost (`205` internal `A_set` DAG nodes, `max_z = 8`, `2,687` leaves).
   - Permutes the 10 physical registers (hop `1..10`) to `[scratch1, prooflist, nextproof, scratch2, axiomcode, param1, topwff, wffstack, param3, param2]`, cutting the minimum initial register-slot requirement from `16` to `9` (verified via `sim83_reaches_55`, reaching `MNEED = 55` at abstract step `83`) while placing `param2` at hop `10` so `6.continue.1` absorbs cleanly into `3.param2.decnz`.
3. **5-State, `436`-Step Bootstrap (`-1` boot state vs `zf_320`: `6 -> 5`) & 25 Post-Boot Eliminations (`343 -> 318`):**
   - Because `min_slot = 9`, a compact **5-state bootstrap** (`0..4`, exiting into `6.continue.0`) suffices to reach `main().0` (`State 317`) at step `436` on the clean canonical root tape `rootTape [] 9` (`1 0^9 (10)^11`), visiting only `26` states during boot.
   - Applies 23 post-boot local bounce merges (`1` vertical-horizontal super-merge) and eliminates both `6.continue.1` (absorbed into `3.param2.decnz`) and `6.continue.2`, verified in `Cryptids/Zf318.lean` via a 5-cell local window executor (`reachesWin318`, maximum bounce length `3` steps) over the exact `3,072`-window `(3, 1)` sliding-window fixpoint (`Respects`).
