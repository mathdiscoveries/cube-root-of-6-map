# The cube-root-of-6 map

Let $\beta=\sqrt[3]{6}$. For a positive integer $n$, let $T(n)=n/2$ if $n$ is
even and let $T(n)$ be the nearest integer to $\beta n$ if $n$ is odd.
Write $T^0(n)=n$ and $T^{k+1}(n)=T(T^k(n))$ for $k\ge 0$. A start reaches
$1$ if $T^k(n)=1$ for some $k\ge 0$. Since $T(1)=2$ and $T(2)=1$, this is
equivalent to entering the cycle $1\to2\to1$.

**Conjecture 9(1)** asks whether every positive integer reaches $1$.
This remains open. The seven results below follow the numbering of the
companion paper, version 5.

## Proposition 1. Exact rounding

For every odd $n\ge 1$, $\beta n$ differs from $k+1/2$ for every integer $k$,
and $T(n)$ is strictly closer to $\beta n$ than any other integer.
For every integer $m\ge 1$,

$$
T(n)=m \quad\Longleftrightarrow\quad (2m-1)^3<48n^3<(2m+1)^3.
$$

With $\operatorname{icbrt}(x)=\lfloor\sqrt[3]{x}\rfloor$ for nonnegative
integers $x$, every odd $n\ge 1$ satisfies
$T(n)=\lfloor(\operatorname{icbrt}(48n^3)+1)/2\rfloor$.

## Theorem 2. Three odd steps and consecutive triplings

Write $e(n)=T(n)-\beta n$. For odd $n\ge 1$, $0<|e(n)|<1/2$.
If $n,T(n),T^2(n)$ are all odd, then

$$
T^3(n)=6n+d,\qquad
d=\beta^2e(n)+\beta e(T(n))+e(T^2(n))\in\{-3,-2,-1,0,1,2,3\}.
$$

Call this a tripling block when $d=0$. Then $T^3(n)$ is even and
$T^4(n)=3n$ is odd. For odd $n\ge 1$ and any integer $j\ge 1$, tripling
blocks start at $T^{4i}(n)$ for every $0\le i<j$ if and only if they
start at $3^i n$ for every $0\le i<j$. In this case

$$
T^{4i}(n)=3^i n\quad(0\le i\le j),\qquad
|e(n)|<\frac{1}{2\cdot 3^{j-1}}.
$$

No positive odd start executes consecutive tripling blocks indefinitely.

## Proposition 3. Descent

For odd $n\ge 3$, if $T(n)$ is even then $T^2(n)<n$.
If $T(n)$ is odd and $4\mid T^2(n)$ then $T^4(n)<n$.

## Theorem 4. Cycle bounds

A nontrivial cycle is represented by positive integers $m,L$ with
$m\notin\{1,2\}$, $T^L(m)=m$ and $m\le T^i(m)$ for $0\le i<L$.
The period $L$ need not be minimal. Let $a$ count the indices in this
range for which $T^i(m)$ is odd and $b$ those for which it is even.
For integers $a\ge 1$, $b\ge 0$ put

$$
D(a,b)=|a\ln\beta-b\ln 2|,\qquad
B(a,b)=\frac{1}{2\beta(1-\exp(-D(a,b)/a))}.
$$

For every such cycle, $m$ is odd, $m\ge 3$, $a,b\ge 1$, $a+b=L$,
$D(a,b)>0$ and $m<B(a,b)$. If $S\ge 1$ is an integer and every
$1\le n\le S$ reaches $1$, then $S<m$ and

$$
D(a,b)<-a\ln\left(1-\frac{1}{2\beta S}\right).
$$

If $D(a,b)\ge(\ln 2)/2$, then $m<a/(\beta\ln 2)+1/(2\beta)$.

## Theorem 5. Density among odd starts

For an integer $t\ge 0$ and a word $w=(d_0,\ldots,d_{t-1})$ over
$\{-3,-1,1,3\}$, extend the digits by zero for indices $j\ge t$.
From $(e_0,e_1)\in\mathbb R^2$ define

$$
e_2=d_0-\beta^2e_0-\beta e_1,\qquad
e_{j+3}=6e_j+d_{j+1}-\beta d_j\quad(j\ge 0).
$$

The cell $C_w$ consists of the pairs for which $|e_i|<1/2$ for
$0\le i<t+2$. For fixed $t$ these cells are pairwise disjoint, open and
convex in $(-1/2,1/2)^2$. Each is given by strict lower and upper bounds
on each of $e_0,e_1,\beta^2e_0+\beta e_1$. Thus a cell may be empty,
and every nonempty cell is a polygon with at most six sides.

Let $U_t=\bigcup_w C_w$ and $p_t=\operatorname{area}(U_t)$.
Then $p_t=\sum_w\operatorname{area}(C_w)>0$, $U_0=(-1/2,1/2)^2$ and
$p_0=1$. For each fixed integer $r\ge 3$,

$$
\lim_{N\to\infty}
\frac{\#\{0\le k<N : T^i(2k+1)\text{ is odd for all }0\le i<r\}}{N}
=\frac{p_{r-3}}4.
$$

In particular the density for $r=3$ is $1/4$.

## Proposition 6. Exact examples, numerical bounds and convergence equivalence

The values of $T$ at $1$ through $20$ in order are
$(2,1,5,2,9,3,13,4,16,5,20,6,24,7,27,8,31,9,35,10)$.
The orbit of $3$ begins $3,5,9,16,8,4,2,1$. It first drops below $3$
at step $6$ and peaks at $16$ before reaching $1$ at step $7$.

| Least positive odd start | Property at the start | Orbit beginning at step zero |
|---|---|---|
| $15$ | Three odd steps with $d=-1$ | $15,27,49,89,162,81,147,267,485,881,1601,2909$ |
| $27$ | One tripling block | $27,49,89,162,81$ |
| $51$ | Three odd steps with $d=1$ | $51,93,169,307$ |
| $93$ | Two consecutive tripling blocks | $93,169,307,558,279,507,921,1674,837$ |

The rational enclosures are

$$
\begin{aligned}
693147180559945309417 &\le 10^{21}\ln 2 \le 693147180559945309418,\\
1098612288668109691395 &\le 10^{21}\ln 3 \le 1098612288668109691396,\\
1791759469228055000812 &\le 3\cdot10^{21}\ln\beta \le 1791759469228055000814,\\
1817120592832 &< 10^{12}\beta < 1817120592833.
\end{aligned}
$$

Every nontrivial cycle satisfies the following bounds.

| Period condition | Bound on the minimum |
|---|---|
| $L\le 20$ | $m<88.14$, hence $m\le 88$ |
| $L\le 400$ | $m<20{,}952.14$ |
| $L\le 3{,}000$ | $m<12{,}574{,}884.79$ |
| $L<88{,}369$ | $m<708{,}000{,}000$ |
| $L<266{,}345$ | $m<3{,}620{,}904{,}122$ |

In particular $m>2{,}000{,}000{,}001$ implies $L\ge 88{,}369$ and
$m>3{,}621{,}000{,}001$ implies $L\ge 266{,}345$.

For all integer pairs $a\ge 1$, $b\ge 0$ with $a+b\le 266{,}345$,
even without a corresponding cycle, $B(a,b)<3{,}620{,}904{,}122$
except at $(143069,123276)$. This pair has sum $266{,}345$ and satisfies

$$
10{,}869{,}697{,}130<B(143069,123276)<10{,}869{,}697{,}132.
$$

Replacing nearest-integer rounding on odd inputs by the floor and retaining
halving on even inputs gives a fixed point at $1$ and least period $24$
at $11$. Using the ceiling instead gives the two-cycles $3\leftrightarrow6$
and $5\leftrightarrow10$. For the original map, $T(3)=5$ and $m=6$ fails
the cube test at $n=3$. The first three steps at $4831$ have odd inputs
and $T^3(4831)=28989$, attaining $d=3$. The pair of sum $88{,}369$ used for comparison satisfies
$2{,}000{,}000{,}001<B(47468,40901)<3{,}621{,}000{,}001$.

Global convergence holds if and only if there is no nontrivial cycle
and for each positive integer $n$ there is a bound $M$ with
$T^k(n)\le M$ for all $k\ge 0$.

## Proposition 7. Conditional sweep result

Assume that for each odd integer $3\le n\le 3{,}621{,}000{,}001$ there
exists an integer $k\ge 1$ with $T^k(n)<n$. Under this external hypothesis
every integer $1\le n\le 3{,}621{,}000{,}001$ reaches $1$ and every
nontrivial cycle has period at least $266{,}345$.
The pair bounds in Proposition 6 independently give $(143069,123276)$
as the unique pair of least sum among integers $a\ge 1$, $b\ge 0$ with
$B(a,b)>3{,}621{,}000{,}001$. Whether a nontrivial cycle exists remains open.

The paper's Proposition 8 reports a separate computational replay of record
orbits, a block census, the sweep from $2$ through $100{,}000$ and a numerical
cross-check of the cycle bounds. These computations are external to Lean.
