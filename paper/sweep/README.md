# Sweep of the cube-root-of-6 map to 3,621,000,001

**What the programs compute.** They follow every odd start in a range, exactly,
until the value falls below the start. `sw2.c`, `fsweep.c`, `rsweep.c`,
`esweep.c` and `rmap.c` are five separate programs for the same check.

**Which statement rests on them.** Proposition 7: every positive n up to
3,621,000,001 reaches 1, and a further cycle has at least 266,345 steps. The
step from the sweep to these conclusions is proved in Lean; the sweep is not.

**How to run them.** GMP is needed.

    for f in sw2 fsweep rsweep esweep rmap; do cc -O2 -o $f $f.c -lgmp -lm; done
    ./fsweep sweep 3 1000001                  # 500,000 starts, 2 seconds
    ./sw2 6 3 r 1 1000001                     # the same starts and 1, 7 seconds
    ./rsweep sweep 2000000003 2002000001      # a window; also esweep, rmap
    ./fsweep sweep 1000000003 1031250001      # part of the full sweep

`fsweep` stops after 560 seconds unless a larger number of seconds follows the
range. The full sweep is split into parts of any size, one process for each.

**Expected output of fsweep, added over the parts.**

| odd starts | number | steps |
|---|---|---|
| 3 to 1,000,001 | 500,000 | 57,657,104 |
| 1,000,003 to 900,000,001 | 449,500,000 | 50,784,004,995 |
| 900,000,003 to 1,000,000,001 | 50,000,000 | 5,654,110,787 |
| 1,000,000,003 to 2,000,000,001 | 500,000,000 | 56,529,921,188 |
| 2,000,000,003 to 3,621,000,001 | 810,500,000 | 91,665,310,959 |

Every part says `COMPLETE`, with 0 cycles and 0 unresolved starts.

**What was rerun, on 25 December 2026.** The whole range, 3 to 3,621,000,001,
with `fsweep.c`: 504 seconds on 16 processors, no cycle and no unresolved
start. All numbers in the table are the recorded ones. The paper's original
sweeps used `sw2.c` up to 1,000,000,001 and `esweep.c` above 2,000,000,001;
those two, `rsweep.c` and `rmap.c` were rerun on short ranges only.
