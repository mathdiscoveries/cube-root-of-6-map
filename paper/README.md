# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic verifier and value emitter for `cube-root-of-6-map`. | Sections 1, 2, 3, 4, 7 | 27 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 7: Combining Lean 4 strong induction and unimodular cycle floors with the stopping-time sweep through 3,621,000,001 proves every positive n <= 3,621,000,001 reaches 1, forces any nontrivial cycle to have at least 266,345 steps, and proves (143,069, 123,276) is the unique shortest surviving free-integer count pair | Conditional Lean proof with an external certificate. Conditional on one hypothesis that Lean does not prove: every odd start 3 <= n <= 3,621,000,001 drops below itself. Lean 4 proves the deduction from it (CubeRoot6Map.paper_prop7_committed_sweep). The hypothesis rests on historical C/GMP runs, which are not repeated here. According to the record of those runs, three programs together checked each odd start in 3..10^9+1 twice, one program swept 10^9+3..2,000,000,001, and another swept 2,000,000,003..3,621,000,001. The companion paper reports an independent rerun of 11,000,009 starts (1.36%) in 11 windows of that upper range. data/sweep-provenance.json holds counts, selected results and checksums. The programs and logs are not in this folder. compute.py checks that the record is consistent, compares six recorded values between the upper chunks and the windows, sweeps 2..100,000 itself and replays selected starts. | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |
| Prop. 8: Live replay of long record orbits (15, 49,775, 2,915,156,363, 13,885,776,609,203,266,287), 60,569 distinct visited block census (34.5% at d = 0), and base sweep 2..100,000 in exact integer arithmetic, plus rational-screened 80-digit Decimal Table 4 cross-check | The full claim relies on a certificate. Directly replayed in exact arbitrary-precision integer arithmetic (zero floating-point decisions for all orbits, census, and base sweep) plus rational-interval-screened (zero binary floats) 80-digit Decimal Table 4 cross-check (1 <= a <= 266,344) by compute.py (corroborating Lean 4 Proposition 6). | `paper/compute.py` (Hermetic standard-library Python verifier for Proposition 8, Tables 1-4, Figures 1-2, the 2..100,000 live sweep tier, and the 30-file SHA-256-pinned provenance ledger data/sweep-provenance.json for Proposition 7.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Hermetic standard-library Python replay (compute.py, zero third-party dependencies) performing: (1) exact arbitrary-precision integer cube-test verification (zero floating-point decisions) of the Section 1 Python witness box, worked/minimality starts 3, 15, 27, 51, 93, record orbits 15 (12,356 steps, 41-digit peak), 49,775 (50,984 steps), 2,915,156,363 (198,333 steps), and 13,885,776,609,203,266,287 (33,713 steps, of which the first 70 are odd), and the 60,569 distinct visited three-odd-step block census on odd starts 3..20,001 (34.49% at d = 0); (2) certified fixed-point integer interval base stopping-time sweep on 2..100,000 (cross-checked against direct cube tests through odd 20,001, 6,193,555 steps, max stop 38,546 at 49,775, 0 fallbacks) plus live replay of Tier 2/3 headline records; (3) self-contained provenance audit of data/sweep-provenance.json (30 distinct valid 64-hex SHA-256 pins for 5 C/GMP programs and 25 logs, contiguous odd coverage 3..3,621,000,001 = 1,810,500,000 deduplicated starts, 11 pairwise-disjoint audit windows = 11,000,009 starts = 1.3572%, and 6/6 chunk-to-window record matches, checking ledger consistency only, with hsweep for Proposition 7 remaining external); (4) Lean-certified rational-interval-screened (zero binary floats) 80-digit Decimal Table 4 cross-check across 1 <= a <= 266,344; (5) exact algebraic Q(6^(1/3)) strip-area recursion through t = 11 (zero binary floats, 10^-40 certified cube-bracket sign tests, 890 cells at t = 10 and 1,566 at t = 11, p_11 / p_10 approx 0.53308), deterministic 9-relative 3,000-bit drift benchmark (40 starts, 0 fallbacks), and 5/5 negative-mutation controls.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Copies with changes

Read by `compute.py`:

- `data/sweep-provenance.json`: a copy; the description says that the file records the historical sweeps and does not prove the hypothesis; no number differs. SHA-256 of the original: `cdee65ab5c09797bf728cff994e3fe4178c54dbc08f36a8fdd669a00f0c95585`; of this copy: `fb407efe133acd15e4efed57a6769257e8915b2b39770e159c469bff4169b3c6`.

Programs supplied with changes:

- `compute.py`: a copy; the opening comment says that the historical sweeps are not repeated; no line of code differs. SHA-256 of the original: `acc109081f2671f86b3753be18ae926ec56ba634c07d354cdc9a74a66d17aa2f`; of this copy: `e505966b1f95f38af701ac68cb5deb47a8df50d8d2dd05871289373fff3f4d7d`.

These files belong to the edition 2027-01-01-v14 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v13 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ce8a881cc4c1f2233e28ffb8981831faa70ca5e53c93f5ec37e56d2b1a6c51f6`; of this copy: `6c92e9cf0059ac3df2e071d84737d8576fb66970df38d1d90cd92a7838df843c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
