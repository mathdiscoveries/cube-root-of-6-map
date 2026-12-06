# The Cube-Root-of-6 Map: Hidden $3n$ Structure, Cycle Bounds, and Odd-Run Density

Pure-kernel Lean 4.35 + Mathlib formalization for the cube-root-of-6 map $T(n) = n/2$ (even $n \ge 1$), $T(n) = \mathrm{round}(n \cdot 6^{1/3})$ (odd $n \ge 1$), member $(6^{1/3}, 1/2)$ of the Mignosi–Brocco–Althöfer–Zipproth irrational-multiplier Collatz family (**6 of 8 main results proved unconditionally in pure-kernel Lean 4** plus **1 of 8 Lean 4 + external certificate**; `134` compared theorems in `Challenge.lean` / `Solution.lean`; `194/194` axiom-audited public declarations in the companion version 2 verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/cube-root-of-6-map
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Exact Integer Cube Criterion (Proposition 1; `paper_prop1_cube_criterion`, `mul_beta_ne_half_int`, `T_odd_eq_iff_cube`, `T_odd_eq_round`, `T_odd_unique_nearest_int`):** Unconditional pure-kernel proof that $n \cdot 6^{1/3}$ is never a half-integer, that $T(n)$ is the unique nearest integer to $n \cdot 6^{1/3}$, and that $T(n) = m \Longleftrightarrow (2m - 1)^3 < 48 n^3 < (2m + 1)^3$ equivalently $T(n) = \lfloor (\lfloor (48 n^3)^{1/3} \rfloor + 1) / 2 \rfloor$.
- **Hidden $3n$ Structure and Closure of the $3n$ Channel (Theorem 2; `paper_thm2_hidden_3n`, `three_odd_steps_offset_mem`, `three_odd_steps_d_zero`, `tripling_passes_error_bound`, `no_infinite_3n_channel`):** Three consecutive odd steps satisfy $T^3(n) = 6n + d$ with $d = \beta^2 e(n) + \beta e(T(n)) + e(T^2(n)) \in \lbrace -3, -2, -1, 0, 1, 2, 3 \rbrace$ (with $T^4(n) = 3n$ when $d = 0$), and $j \ge 1$ consecutive $d = 0$ passes force $|e(n)| < 1 / (2 \cdot 3^{j-1})$, ruling out infinite $3n$ channels.
- **Elementary Descent Classes (Proposition 3; `paper_prop3_easy_descents`, `easy_descent_two_steps`, `easy_descent_four_steps`):** For every odd $n \ge 3$, even $T(n)$ implies $T^2(n) < n$, and odd $T(n)$ with $4 \mid T^2(n)$ implies $T^4(n) < n$.
- **Cycle-Length Lower-Bound Inequality (Theorem 4; `paper_thm4_cycle_bound`, `cycle_min_lt_bound`, `cycle_diff_lt_of_sweep`, `cycle_non_nearest_bound`):** Any nontrivial periodic orbit with least element $m$, $a$ odd steps, and $b$ halvings satisfies $m < 1 / (2\beta (1 - \exp(-|a \ln \beta - b \ln 2| / a)))$, together with its sweep consequence and non-nearest $b$ upper bound.
- **Fixed-Length Odd-Run Density Law & Self-Contained 2D Weyl Equidistribution (Theorem 5; `paper_thm5_odd_run_density`, `odd_run_density_law`, `odd_run_density_three`, `oddRunArea_pos`, `weyl_mFourier`, `weyl_open_nullFrontier`):** Proves 2-dimensional Weyl equidistribution on $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ directly over Mathlib via Fourier monomials, trigonometric-polynomial density, and dominated convergence, combined with 2-adic descent for $\mathbb{Q}$-linear independence of $1, \beta, \beta^2$ (`linIndep_one_beta_betaSq`), establishing exact strictly positive natural density $p_{r-3}/4 > 0$ for odd starts with $\mathrm{run}(n) \ge r$ (each cell an open convex polygon cut out by three pairs of parallel lines in $(-1/2, 1/2)^2$).
- **Pure-Kernel Unimodular Cycle Floors, Worked Orbits, Minimality, Negative Controls & Conjecture Equivalence (Proposition 6; `paper_prop6_kernel_checks`, `unimodular_linear_form_lower_bound`, `cycle_min_lt_of_length_lt_266345`, `cycle_bound_free_pair_floor_266345`, `floor_cycle_11_least_period_24`, `cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded`):** Certifies $\ln 2$, $\ln 3$, and $\ln \beta$ to $10^{-18}$ and proves all five exhaustive cycle-floor bounds ($L \le 20 \Rightarrow m < 88.14$, $L \le 400 \Rightarrow m < 20{,}952.14$, $L \le 3{,}000 \Rightarrow m < 12{,}574{,}884.79$, $L < 88{,}369 \Rightarrow m < 708{,}000{,}000$, and $L < 266{,}345 \Rightarrow m < 3{,}620{,}904{,}122$, with unique critical pair $(143{,}069, 123{,}276)$ at $L = 266{,}345$) with zero brute-force scanning, alongside `T(1..20)`, minimality of `15`, `27`, `51`, `93`, all five negative-mutation controls (including exact least period `24` for $T_{\mathrm{floor}}$ at `11`), and the equivalence of `CubeRoot6Conjecture` with cycle-freeness plus bounded orbits.
- **Sweep-to-Cycle-Floor Deduction (Proposition 7; `paper_prop7_committed_sweep`, `cycle_length_ge_266345_of_sweep`):** Given only the atomic external stopping-time sweep predicate for odd $3 \le n \le 3{,}621{,}000{,}001$, proves in pure-kernel Lean 4 that every $1 \le n \le 3{,}621{,}000{,}001$ reaches $1$ and every nontrivial cycle has length $L \ge 266{,}345$.

## Scope & External Trust Boundary

- **External compute inputs:** The stopping-time sweep for odd starts up to $3{,}621{,}000{,}001$ (Proposition 7) and the live exact replay of long record trajectories (`15`, `49,775`, `2,915,156,363`, `13,885,776,609,203,266,287`), the `60,569`-block three-odd-step census, and the `2..100,000` base sweep (Proposition 8) are external computations not re-executed inside Lean 4.
- **Open conjecture:** Global convergence (`CubeRoot6Conjecture`, Conjecture 9) — whether every $n \ge 1$ reaches $1 \to 2 \to 1$, whether a cycle of length $\ge 266{,}345$ or an infinite odd run exists, and exact drift — remains explicitly open.

## Verification

```sh
lake build Challenge Solution
lake build CubeRoot6Map.VerifyDraft2
```

The second command prints `#print axioms` for all 194 public declarations of the `CubeRoot6Map` library, each depending only on `propext`, `Classical.choice`, and `Quot.sound`.

No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Ingo Althofer, Michael Hartisch, and Thomas Zipproth**, *"Analysis of a Collatz Game and Other Variants of the 3n+1 Problem"* (`https://doi.org/10.1007/978-3-031-54968-7_11`) — Accompanies Althofer and Zipproth (August 2025 open note on the (x, y) irrational-multiplier Collatz family of which this map is member (6^(1/3), 1/2); LNCS chapter unread [to check]).
- **F. Mignosi**, *"On a Generalization of the 3x+1 Problem"* (`https://doi.org/10.1006/jnth.1995.1125`) — Studies ceil(beta * n) on odd integers and proves density-one descent for transcendental beta and even-denominator rationals (abstract/review inspected [to check]).
- **S. Brocco**, *"A Note on Mignosi's Generalization of the (3x+1)-Problem"* (`https://doi.org/10.1006/jnth.1995.1063`) — Constructs counterexamples to Mignosi's conjecture for Pisot and Salem multipliers (6^(1/3) is neither; abstract/review inspected [to check]).
- **Hermann Weyl**, *"Uber die Gleichverteilung von Zahlen mod. Eins"* (`https://doi.org/10.1007/BF01475864`) — Classical Weyl equidistribution criterion; 2-dimensional torus equidistribution on UnitAddTorus (Fin 2) is proved directly over Mathlib in WeylTorus.lean (full text unread [to check]).
- **Jeffrey C. Lagarias**, *"The 3x+1 Problem and its Generalizations"* (`https://doi.org/10.1080/00029890.1985.11971528`) — Classical survey of the 3x+1 problem and its generalizations (abstract/review inspected [to check]).
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963-1999)"* (`https://arxiv.org/abs/math/0309224`) — Searched in full for prior-work verification (summarizes Mignosi 1995 and Brocco 1995).
- **Jeffrey C. Lagarias**, *"The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)"* (`https://arxiv.org/abs/math/0608208`) — Searched in full for prior-work verification.
