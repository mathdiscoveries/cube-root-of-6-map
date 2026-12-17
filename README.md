# CubeRoot6Map (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of *The Cube-Root-of-6 Map: Hidden 3n Structure, Cycle Bounds, Odd-Run Density, and Verification through 3,621,000,001*.

## Scope

`Challenge.lean` and `Solution.lean` (`comparator.json`) expose 7 compared headline theorems. `Solution.lean` and the audited library contain `0 sorry` and `0 native_decide` and use standard axioms `propext`, `Classical.choice`, `Quot.sound` only, while `Challenge.lean` holds the 7 intentional `sorry` placeholders of the Palomar Comparator interface; Palomar Comparator checks `Solution.lean` against `Challenge.lean` when the package is replayed after submission. `CubeRoot6Map/VerifyDraft2.lean` runs `#print axioms` on the 194 public theorems and lemmas explicitly listed in that file (definitions and structures are not queried there):

1. `paper_prop1_cube_criterion` — exact integer cube-root rounding criterion and uniqueness of nearest integer.
2. `paper_thm2_hidden_3n` — three-odd-step identity `T^3(n) = 6n + d` (`d ∈ {-3..3}`) and no infinite `3n` channel.
3. `paper_prop3_easy_descents` — two-step and four-step elementary descent classes.
4. `paper_thm4_cycle_bound` — cycle-length lower-bound inequality in `|a log β - b log 2|` (proved unconditionally for every nontrivial cycle; existence of a nontrivial cycle, i.e. hypothesis satisfiability, is equivalent to the failure of the open cycle-freeness problem `NoNontrivialCycle`, recorded by the sorry-free receipt `CubeRoot6MapSanity.paper_thm4_cycle_bound_cond`).
5. `paper_thm5_odd_run_density` — convex polygon cells (at most 6 sides) and fixed-length odd-run density `p_{r-3} / 4`.
6. `paper_prop6_kernel_checks` — worked orbits, minimality witnesses, five unimodular cycle-minimum bounds (for example `L < 266,345` implies `m < 3,620,904,122`), five negative controls, and conjecture equivalence.
7. `paper_prop7_committed_sweep` — pure-kernel deduction of `L ≥ 266,345` from the external compute-scale stopping-time hypothesis `OddSweepUpTo3621000001`.

Conjecture 9 (global convergence to `1 → 2 → 1` and `NoNontrivialCycle`) remains open. AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Building

```bash
lake build CubeRoot6Map Challenge Solution CubeRoot6Map.Sanity CubeRoot6Map.VerifyDraft2
```

See https://mathdiscoveries.org/results/cube-root-of-6-map for the companion preprint and verification archive.

## Prior Work

- **I. Althöfer, M. Hartisch, and T. Zipproth**, *"Analysis of a Collatz Game and Other Variants of the $3n+1$ Problem"* ([doi:10.1007/978-3-031-54968-7_11](https://doi.org/10.1007/978-3-031-54968-7_11), *Lecture Notes in Computer Science* (2024), 123–132) — Springer LNCS chapter unread; companion August 2025 open note by I. Althöfer and T. Zipproth (*Divergence in a Collatz-Type Recursion*, `althofer.de`) read in full, defining the $(x, y)$ irrational-multiplier Collatz family.
- **S. Brocco**, *"A Note on Mignosi's Generalization of the $(3x+1)$-Problem"* ([doi:10.1006/jnth.1995.1063](https://doi.org/10.1006/jnth.1995.1063), *J. Number Theory* 52 (1995), no. 2, 173–178) — Review/annotation only (zbMATH `Zbl 0820.11007` and Lagarias 2003 entry 29 read; journal original unread in full); counterexamples to Mignosi's conjecture for Pisot and Salem multipliers and shifted ceiling rules.
- **R. E. Crandall**, *"On the '$3x+1$' Problem"* ([doi:10.1090/S0025-5718-1978-0480321-3](https://doi.org/10.1090/S0025-5718-1978-0480321-3), *Math. Comp.* 32 (1978), no. 144, 1281–1292) — Review/bibliographic record only (`Zbl 0395.10013` and Lagarias 2003; journal original unread in full); classical $3x+1$ cycle-product inequality and continued-fraction cycle-length lower-bound method adapted to $\beta = 6^{1/3}$ in `paper_thm4_cycle_bound`.
- **S. Eliahou**, *"The $3x+1$ problem: new lower bounds on nontrivial cycle lengths"* ([doi:10.1016/0012-365X(93)90052-U](https://doi.org/10.1016/0012-365X(93)90052-U), *Discrete Math.* 118 (1993), no. 1–3, 45–56) — Review/bibliographic record only (`Zbl 0786.11012` and Lagarias 2003; journal original unread in full); classical verified-range convergent/semiconvergent method for lower-bounding nontrivial cycle lengths, adapted to $\beta = 6^{1/3}$ in `paper_thm4_cycle_bound`, `paper_prop6_kernel_checks`, and `paper_prop7_committed_sweep`.
- **J. Simons and B. de Weger**, *"Theoretical and computational bounds for $m$-cycles of the $3n+1$-problem"* ([doi:10.4064/aa117-1-3](https://doi.org/10.4064/aa117-1-3), *Acta Arith.* 117 (2005), no. 1, 51–70) — Review/bibliographic record only (`Zbl 1136.11019` and Lagarias 2006; journal original unread in full); contextual background on classical $3x+1$ $m$-cycle bounds using linear forms in logarithms in the classical Crandall–Eliahou setting (not adapted here).
- **Jeffrey C. Lagarias**, *"The $3x+1$ Problem and its Generalizations"* ([doi:10.1080/00029890.1985.11971528](https://doi.org/10.1080/00029890.1985.11971528), *Amer. Math. Monthly* 92 (1985), no. 1, 3–23) — Abstract and bibliographic record only (journal body unread); general background survey of the $3x+1$ problem and its generalizations.
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963-1999)"* (`https://arxiv.org/abs/math/0309224`, 2003) — Searched in full for prior-work verification (summarizes Mignosi 1995 and Brocco 1995).
- **Jeffrey C. Lagarias**, *"The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)"* (`https://arxiv.org/abs/math/0608208`, 2006) — Searched in full for prior-work verification.
- **F. Mignosi**, *"On a Generalization of the $3x+1$ Problem"* ([doi:10.1006/jnth.1995.1125](https://doi.org/10.1006/jnth.1995.1125), *J. Number Theory* 55 (1995), no. 1, 28–45) — Review/annotation only (zbMATH `Zbl 0837.11011` and Lagarias 2003 entry 129 read; Elsevier Open Archive original unread in full); irrational-multiplier Collatz family $\lceil \beta n \rceil$ and density-one descent.
- **Z. Rafik**, *"Amazing behavior and transition to chaos of some sequences using Collatz like problems and Quibic duffing"* ([arXiv:2302.01904](https://arxiv.org/abs/2302.01904), preprint, 2023) — Abstract and equation (2) read on `arXiv:2302.01904` (remainder of body unread); defines a distinct borderline piecewise map $\lfloor n\alpha \rfloor$ / $\lfloor n/\alpha \rfloor$.
- **R. Terras**, *"A stopping time problem on the positive integers"* (*Acta Arith.* 30 (1976), no. 3, 241–252; `Zbl 0348.10037`) — Review only (`Zbl 0348.10037`; journal body unread); classical stopping-time density-one framework.
- **H. Weyl**, *"Über die Gleichverteilung von Zahlen mod. Eins"* ([doi:10.1007/BF01475864](https://doi.org/10.1007/BF01475864), *Math. Ann.* 77 (1916), no. 3, 313–352) — Classical theorem citation only (1916 original unread); Weyl equidistribution criterion on $\mathbb{T}^2$, re-proved self-containedly in `WeylTorus.lean`.
- **H. Knebl**, *"Algorithms and Data Structures"* (`https://doi.org/10.1007/978-3-030-59758-0`, Springer, 2020) — a neighbouring source: a textbook whose search snippet mentions a Collatz-type conjecture and a rounding function; the book itself was not read.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
