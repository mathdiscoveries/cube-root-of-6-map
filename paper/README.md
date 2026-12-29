# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verifier and value emitter for `cube-root-of-6-map`. | Sections 1, 2, 3, 4, 7 | 206 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for cube-root-of-6-map Draft 3. | not named in the text | 46 s |
| `paper/figures/make_hidden3n_drift.py` | Generate Figure 2: Three-Odd-Step Offset Distribution and Relative Drift Comparison. | not named in the text | 22 s |
| `paper/figures/make_trajectories.py` | Generate Figure 1: Record Height Trajectories for cube-root-of-6-map Draft 3. | not named in the text | 25 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 7: Combining Lean 4 strong induction and unimodular cycle floors with the stopping-time sweep through 3,621,000,001 proves every positive n <= 3,621,000,001 reaches 1, forces any nontrivial cycle to have at least 266,345 steps, and proves (143,069, 123,276) is the unique shortest surviving free-integer count pair | Conditional Lean proof with an external certificate. Conditional on one hypothesis that Lean does not prove: every odd start 3 <= n <= 3,621,000,001 drops below itself. Lean 4 proves the deduction from it (CubeRoot6Map.paper_prop7_committed_sweep). The hypothesis rests on historical C/GMP runs, which are not repeated here. According to the record of those runs, 3..10^9+1 was swept twice, one program swept 10^9+3..2,000,000,001, and one swept 2,000,000,003..3,621,000,001, where another program repeated 1.36% of the starts (11,000,009). data/sweep-provenance.json holds their counts, selected results and checksums. The programs and logs are not in this folder. compute.py checks that the record is consistent, sweeps 2..100,000 itself and replays selected starts. | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |
| Prop. 8: Live replay of long record orbits (15, 49,775, 2,915,156,363, 13,885,776,609,203,266,287), 60,569 distinct visited block census (34.5% at d = 0), and base sweep 2..100,000 in exact integer arithmetic, plus rational-screened 80-digit Decimal Table 4 cross-check | The full claim relies on a certificate. Directly replayed in exact arbitrary-precision integer arithmetic (zero floating-point decisions for all orbits, census, and base sweep) plus rational-interval-screened (zero binary floats) 80-digit Decimal Table 4 cross-check (1 <= a <= 266,344) by compute.py (corroborating Lean 4 Proposition 6). | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.15.
The Python import scan found matplotlib, numpy.

## Copies with changes

Read by `compute.py`:

- `data/sweep-provenance.json`: a copy; the description says that the file records the historical sweeps and does not prove the hypothesis; no number differs. SHA-256 of the original: `cdee65ab5c09797bf728cff994e3fe4178c54dbc08f36a8fdd669a00f0c95585`; of this copy: `fb407efe133acd15e4efed57a6769257e8915b2b39770e159c469bff4169b3c6`.

Programs supplied with changes:

- `compute.py`: a copy; the opening comment says that the historical sweeps are not repeated; no line of code differs. SHA-256 of the original: `c9464bd18a6e38105d2041afb45bb608e562a8327de3ca5c431e8aafd0ffaab1`; of this copy: `188fb833dafec0e6d9e2c42cef6dbc0026239295c5a3c24109fd53d4538f3981`.

These files belong to the edition 2026-12-28-v8 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ff5b05c95a6d9004ce2626a9f063cbfb9c529475aec8a3065579cb29dcfeda1a`; of this copy: `703487a818752c5525613456b806139cbc828ffab623af25ef08634921878ec3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
