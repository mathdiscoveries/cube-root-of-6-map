# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verifier and value emitter for `cube-root-of-6-map`. | Sections 1, 2, 3, 4, 7 | 64 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for cube-root-of-6-map Draft 3. | not named in the text | 16 s |
| `paper/figures/make_hidden3n_drift.py` | Generate Figure 2: Three-Odd-Step Offset Distribution and Relative Drift Comparison. | not named in the text | 1 s |
| `paper/figures/make_trajectories.py` | Generate Figure 1: Record Height Trajectories for cube-root-of-6-map Draft 3. | not named in the text | 4 s |
| `paper/sweep/esweep.c` | A fourth, separate sweep of the cube-root-of-6 rounding map. | not named in the text | not run for this page |
| `paper/sweep/fsweep.c` | A second, separate sweep of the cube-root-of-6 rounding map. | not named in the text | not run for this page |
| `paper/sweep/rmap.c` | A fifth, separate exact map, written from the statement only. | not named in the text | not run for this page |
| `paper/sweep/rsweep.c` | A third, separate implementation of the map. | not named in the text | not run for this page |
| `paper/sweep/sw2.c` | sw2.c: fast exhaustive sweep for T(n) = n/2 (n even), R(n*beta) (n odd), beta = K^(1/M), R = floor (f), ceiling (c) or nearest (r). | not named in the text | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 7: Combining Lean 4 strong induction and unimodular cycle floors with the stopping-time sweep through 3,621,000,001 proves every positive n <= 3,621,000,001 reaches 1, forces any nontrivial cycle to have at least 266,345 steps, and proves (143,069, 123,276) is the unique shortest surviving free-integer count pair | in Lean, from a hypothesis that the program checks | `paper/compute.py` |
| Prop. 8: Live replay of long record orbits (15, 49,775, 2,915,156,363, 13,885,776,609,203,266,287), 60,569 distinct visited block census (34.5% at d = 0), and base sweep 2..100,000 in exact integer arithmetic, plus rational-screened 80-digit Decimal Table 4 cross-check | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ff5b05c95a6d9004ce2626a9f063cbfb9c529475aec8a3065579cb29dcfeda1a`; of this copy: `703487a818752c5525613456b806139cbc828ffab623af25ef08634921878ec3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
