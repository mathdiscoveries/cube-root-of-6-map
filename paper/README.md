# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verifier and value emitter for `cube-root-of-6-map`. | Sections 1, 2, 3, 4, 7 | 27 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for cube-root-of-6-map Draft 3. | not named in the text | 2 s |
| `paper/figures/make_hidden3n_drift.py` | Generate Figure 2: Three-Odd-Step Offset Distribution and Relative Drift Comparison. | not named in the text | 1 s |
| `paper/figures/make_trajectories.py` | Generate Figure 1: Record Height Trajectories for cube-root-of-6-map Draft 3. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 7: Combining Lean 4 strong induction and unimodular cycle floors with the stopping-time sweep through 3,621,000,001 proves every positive n <= 3,621,000,001 reaches 1, forces any nontrivial cycle to have at least 266,345 steps, and proves (143,069, 123,276) is the unique shortest surviving free-integer count pair | Conditional Lean proof with an external certificate. Lean 4 pure-kernel deduction (CubeRoot6Map.paper_prop7_committed_sweep, committed receipt) from the single atomic external stopping-time sweep predicate for odd 3 <= n <= 3,621,000,001. Stratified external provenance (Table 3, audited via draft3-compute): 2..100,000 live in compute.py; 3..10^9+1 dual independent C/GMP sweeps; 10^9+3..2,000,000,001 single C/GMP program; 2,000,000,003..3,621,000,001 upper C/GMP sweep audited via 1.36% independent re-run (11,000,009 starts) and chunk-log checks in data/sweep-provenance.json. Raw multi-billion-step run logs remain in separate historical directories. | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |
| Prop. 8: Live replay of long record orbits (15, 49,775, 2,915,156,363, 13,885,776,609,203,266,287), 60,569 distinct visited block census (34.5% at d = 0), and base sweep 2..100,000 in exact integer arithmetic, plus rational-screened 80-digit Decimal Table 4 cross-check | The full claim relies on a certificate. Directly replayed in exact arbitrary-precision integer arithmetic (zero floating-point decisions for all orbits, census, and base sweep) plus rational-interval-screened (zero binary floats) 80-digit Decimal Table 4 cross-check (1 <= a <= 266,344) by compute.py (corroborating Lean 4 Proposition 6). | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-28-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ff5b05c95a6d9004ce2626a9f063cbfb9c529475aec8a3065579cb29dcfeda1a`; of this copy: `703487a818752c5525613456b806139cbc828ffab623af25ef08634921878ec3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
