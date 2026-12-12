# Binomial studies · Research notes

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

[Overview](README.md) · [Illustrated PDF](Binomial-studies.pdf) · [Reproduce the results](#reproduce-the-results) · [Sources and authorship](ATTRIBUTION.md)

A single carry can decide divisibility. A whole row can settle an inequality. These six studies move from the digits of one entry to the weights of entire regions.

The first three studies ask how prime factors enter a coefficient or a sum. The last three use the geometry of a cut, the symmetry of a row and a recurrence.

## Contents

| Chapter | Question | Lean |
|---|---|---|
| [01 · Carries and divisibility](#01-carries) | Can one progression supply all the prime factors we need? | [Proof](01-carries/Progressions.lean) |
| [02 · Exact valuations](#02-valuations) | When is the lower bound on a sum exact? | [Proof](02-valuations/Sharp.lean) |
| [03 · Square divisors](#03-square-divisors) | How common are failures caused by a repeated prime? | [Proof](03-square-divisors/Windows.lean) |
| [04 · Cuts of Pascal’s triangle](#04-pascal-cuts) | Which monotone cuts can still split the weight equally? | [Proof](04-pascal-cuts/Boundary.lean) |
| [05 · Odd powers of ballot numbers](#05-ballot-powers) | How far along a row does the divisibility persist? | [Proof](05-ballot-powers/Ballot.lean) |
| [06 · Levin’s weighted inequality](#06-levin-inequality) | When does Levin’s inequality become an equality? | [Proof](06-levin-inequality/Levin/Main.lean) |

Each chapter links to its Lean statement, verification log and sources. The plots illustrate the arguments. The Lean proofs establish the stated theorems. Formal verification alone establishes neither priority nor human peer review.

<a name="01-carries"></a>

## 01 · Carries and divisibility

[Chapter](01-carries/README.md) · [Lean proof](01-carries/Progressions.lean) · [Data and figures](01-carries/figures) · [Verification log](01-carries/verification/lean.txt) · [Sources](01-carries/ATTRIBUTION.md)

**Choose integers $p>q>1$ and any positive integer $m$ coprime to both.** There are positive integers $a,d$ such that

$$
m \mid \binom{p^{a+dj}}{q^{a+dj}} \qquad \text{for every integer } j\ge 0.
$$

For example, $72$ divides $\binom{7^n}{5^n}$ for **every** $n=3+24j$, starting at $3,27,51,75,\ldots$. The [general theorem](01-carries/Progressions.lean) and [this explicit example](01-carries/Example.lean) are both verified in Lean.

### Why five carries suffice

At $n=3$ we have $7^3=343$ and $5^3=125$. Reduce both numbers modulo $16,32,64,3,9$. In every row, the larger number leaves the smaller remainder.

![The ordered pairs of remainders for 343 and 125 are (7,13), (23,29), (23,61), (1,2) and (1,8).](01-carries/figures/five-carries.svg)

By Kummer’s theorem, the first three rows each contribute a factor of $2$ and the final two each contribute a factor of $3$. Together they give $2^3\cdot3^2=72$. The same five comparisons work at $n=27$. Since raising either base to the power $48$ gives residue $1$ modulo both $64$ and $9$, the two checks repeat for all $n\equiv3\pmod{24}$.

### What the proof covers

| Lean theorem | Conclusion |
|---|---|
| [`progression`](01-carries/Progressions.lean) | A single infinite progression works for the entire modulus, including even and composite moduli. |
| [`arbitrarilyLarge`](01-carries/Progressions.lean) | For every $h,N\ge0$, some $n>N$ gives divisibility by $m^h$. |
| [`original`](01-carries/Progressions.lean) | For a prime $r>p>q>1$, at least one positive exponent works. |
| [`seventyTwo`](01-carries/Example.lean) | An explicit progression works for $(p,q,m)=(7,5,72)$. |

[MathOverflow 283944](https://mathoverflow.net/questions/283944) asks the prime case. [Zhoraster answered it in 2017](https://math.stackexchange.com/a/2481429). This project extends the single-prime construction to a simultaneous condition on all prime powers dividing $m$. No priority claim is made.

### How often does the example work?

![The exponent of 72 in the binomial coefficient for n from 1 to 144. Only n equal to 1 and 2 have exponent zero.](01-carries/figures/powers-of-72.svg)

The orange diamonds mark the progression proved in Lean. In the first 144 exponents, the only exceptions to divisibility by 72 are $1$ and $2$. That finite count leaves the other classes beyond 144 undecided. The [plot script](01-carries/graphs.py) checks each valuation by factorial division and by counting borrows.

### How to force many carries at once

Fix $p>q>1$ and $m>0$ with $\gcd(pq,m)=1$. We seek a progression of exponents for which $m$ divides the binomial coefficient.

#### 1. Make both bases close to one

Set $T=\varphi(m^2)$, $x=p^T$ and $y=q^T$. Euler’s theorem gives $x\equiv y\equiv1\pmod{m^2}$. For each prime $r\mid m$ this implies the same congruences modulo $r^2$. The extra power ensures the argument also works at $r=2$.

Write $s=v_r(x-1)$ and $t=v_r(y-1)$. For any two of $x,y,1$, in decreasing order $u>v$, [lifting the exponent](01-carries/Lifting.lean) gives

$$
v_r(u^i-v^i)=v_r(u-v)+v_r(i)
$$

for $i>0$. In particular, if $r\nmid i$, the three powers remain distinct modulo any $r^k>x$.

#### 2. Choose one residue at the top level

Take $h=v_r(m)$, $K=\lfloor\log_r x\rfloor+1$ and $L=K+h$. The powers of $x$ modulo $r^L$ exhaust all the residues congruent to $1$ modulo $r^s$. Indeed, the exact period is $r^{L-s}$ by lifting the exponent. That equals the number of admissible residues. [Residues.lean](01-carries/Residues.lean) proves this by a finite injection. The same argument applies to $y$ with depth $t$.

We want $x^i\bmod r^k<y^i\bmod r^k$ for every $K\le k<L$. [Blocks.lean](01-carries/Blocks.lean) separates two cases.

- **If $s\le t$**, choose $x^i\equiv1+r^s\pmod{r^L}$. This forces $r\nmid i$. The residue of $x^i$ stays $1+r^s$ at each selected level since $1+r^s\le x<r^k$. The residue of $y^i$ is $1$ modulo $r^s$. It cannot be $1$ or $1+r^s$, by the distinctness above. It must be larger.
- **If $t<s$**, choose $y^i\equiv1-r^t\pmod{r^L}$. At level $k$ the residue is $r^k-r^t+1$. The residue of $x^i$ is $1$ modulo $r^{t+1}$, so it is at most $r^k-r^{t+1}+1$. This is strictly smaller.

#### 3. Count the forced carries

When the lower entry has the larger residue modulo $r^k$, subtraction of the lower entry from the upper needs a borrow across that level. By Kummer’s theorem, every such borrow contributes a factor $r$ to the binomial coefficient.

There are $h$ levels from $K$ through $L-1$. [PrimePowers.lean](01-carries/PrimePowers.lean) proves

$$
r^h\mid\binom{x^i}{y^i}.
$$

Every multiplier congruent to $i$ modulo $r^L$ works as well. This follows by lifting the exponent for each base.

#### 4. Use one multiplier for every prime

For each $r\mid m$ we have specified a class of multipliers modulo a power of $r$. These moduli are pairwise coprime. The Chinese remainder theorem yields a common solution $z$ modulo their product $P$. Set

$$
a=T(z+P),\qquad d=TP.
$$

Both are positive. At exponent $a+dj$ each prime supplies all the factors required by $m$. This is [the progression theorem](01-carries/Progressions.lean). The empty product is $1$, so $m=1$ also works.

The construction guarantees a progression. Its period can be much larger than necessary. [Example.lean](01-carries/Example.lean) uses a direct periodicity check to obtain a short progression for $m=72$.

**Lean files** · [Audit.lean](01-carries/Audit.lean) · [Blocks.lean](01-carries/Blocks.lean) · [Example.lean](01-carries/Example.lean) · [Lifting.lean](01-carries/Lifting.lean) · [PrimePowers.lean](01-carries/PrimePowers.lean) · [Progressions.lean](01-carries/Progressions.lean) · [Residues.lean](01-carries/Residues.lean)

**Reproduce the figures** · [graphs.py](01-carries/graphs.py) · [Instructions](01-carries/README.md) · [Back to contents](#contents)

<a name="02-valuations"></a>

## 02 · Exact valuations

[Chapter](02-valuations/README.md) · [Lean proof](02-valuations/Sharp.lean) · [Data and figures](02-valuations/figures) · [Verification log](02-valuations/verification/lean.txt) · [Sources](02-valuations/ATTRIBUTION.md)

**For every odd prime $p$, the lower bound in [MathOverflow 510730](https://mathoverflow.net/questions/510730) is attained infinitely often.** At the indices $m=1+k(p-1)$, with $k\ge 1$, the sum is divisible by exactly $k-1$ powers of $p$.

For example, set $p=5$ and $k=3$. The theorem gives $a_{13}\equiv -25\pmod{125}$. So $25$ divides $a_{13}$ and $125$ does not.

![The valuation at 3 and the lower bound up to m equals 41. Every odd index after 1 lies on the bound. At m equals 28, the exponent exceeds it by seven.](02-valuations/figures/staircase.svg)

### The sum and the result

For $m\ge 1$, write

$$
a_m=\sum_{j=0}^{m-1}(-1)^{m+j+\lfloor(j+1)/p\rfloor}
\binom{m-1}{j}\frac{(p(j+1))!}{p^{j+1}(j+1)!}.
$$

John C's [lower bound](https://mathoverflow.net/a/511184) gives $v_p(a_m)\ge \lfloor(m-2)/(p-1)\rfloor$. Here $v_p$ counts how many times an integer can be divided by $p$. We use $v_p(0)=+\infty$. At $m=1$ the floor is $-1$. The Lean statement and both plots use the automatic integer bound of 0 there.

The [leading digit theorem](02-valuations/Sharp.lean#L100) gives more information at the specified indices.

$$
\boxed{a_{1+k(p-1)}\equiv (-1)^k p^{k-1}\pmod{p^k}}
\qquad (k\ge 1).
$$

After dividing by $p^{k-1}$, the residue modulo $p$ alternates between $-1$ and $1$. Neither is zero. In Lean, the natural number parameter starts at zero and represents $k-1$.

| Result | Lean declaration |
| --- | --- |
| Known lower bound, shorter proof | [OMA.solution](02-valuations/Bound.lean#L296) |
| Removal of the signed factorial weight | [remove_weight](02-valuations/Bound.lean#L261) |
| Leading digit for any integer sequence of period $p$ times that weight | [weighted_digit](02-valuations/Sharp.lean#L75) |
| Leading digit for the original sum | [leading_digit](02-valuations/Sharp.lean#L100) |
| Exact divisibility and failure at the next power | [sharp](02-valuations/Sharp.lean#L106) |

### What the proof explains

Each term combines an irregular factorial quotient with a sign. Moving one alternating sign into the quotient leaves a sequence with period $p$. Taking finite differences shows that the signed quotient can be replaced by 1 at the required precision. The sum of one period of the remaining signs is $-1$, which determines the leading digit.

![Nine rows of valuations. Large teal circles show equality at the indices covered by the theorem. Small dots indicate additional equalities and orange diamonds show strict inequality.](02-valuations/figures/progressions.svg)

The teal circles mark a sufficient condition for equality. The smaller dots show that it also occurs elsewhere. The [data](02-valuations/figures/valuations.csv) cover 1,097 pairs of primes and indices, including 121 on the proved progressions. Two integer calculations agree on all values. The proof covers all odd primes and arbitrarily large indices on the progressions.

### Credit and scope

John C gave the original bound. @JeremyDevs formalized the statement and @Solfanbtc supplied the first Left To Solve proof. [PR #267726](https://github.com/lefttosolve2/open-math-agents/pull/267726) proposes a shorter proof of that same bound. The exact valuation and the general transfer theorem appear in this chapter. See [prior work and AI disclosure](02-valuations/ATTRIBUTION.md) for the distinction and the connection with Fleck quotients.

[Apache 2.0](02-valuations/LICENSE) · [Upstream notice](02-valuations/NOTICE) · [Citation](02-valuations/CITATION.cff)

### Why the bound is sharp

Fix an odd prime $p$ and put $d=p-1$. We write $\Delta f(x)=f(x+1)-f(x)$. The proof uses integer divisibility throughout.

#### 1. Separate the signs

Define

$$
s(x)=(-1)^x\frac{(px)!}{p^x x!},\qquad
g(j)=(-1)^{j+\lfloor(j+1)/p\rfloor}.
$$

The multiples of $p$ in $(px)!$ cancel the denominator exactly. Adding $p$ to $j$ changes the exponent in $g$ by the even number $p+1$. Thus $g$ has period $p$. Expanding the forward difference with $n=m-1$ gives

$$
a_{n+1}=\Delta^n\big(s(j+1)g(j)\big)\big|_{j=0}.
$$

The exponent in the product is $n-j+(j+1)+j+\lfloor(j+1)/p\rfloor$, which equals the exponent in the original problem.

#### 2. Control differences of the factorial weight

The exact recurrence is $\Delta s(x)=H(x)s(x)$, where

$$
H(x)=-1-\prod_{r=1}^{p-1}(px+r).
$$

Wilson's theorem gives $p\mid H(x)$. For $i\ge 1$, $\Delta^i H$ is divisible by $p^i$. Indeed, each nonzero difference of an affine factor brings a factor $p$, and its second difference vanishes. Therefore

$$
p^{1+\lfloor(i+1)/d\rfloor}\mid\Delta^i H(x)\qquad(i\ge0).
$$

The one case needing extra care is $p=3$, $i=1$. Here the unsigned block changes by $18(x+1)$, a multiple of 9.

Apply the difference product rule to $\Delta^{n-1}(Hs)$. Each term pairs a difference of $H$ of order $i$ with one of $s$ of order $j$, where $i+1+j=n$. Their evaluation points may differ. The power supplied by $H$ is strictly greater than $(i+1)/d$. When $j>0$, induction supplies a power strictly greater than $j/d$ from $s$. This proves

$$
p^{1+\lfloor n/d\rfloor}\mid \Delta^n s(x)\qquad(n>0).
$$

Also $s(0)=1$ and $p\mid\Delta s(x)$, so $s(x)\equiv1\pmod p$. The same difference estimate now holds for $s(x+1)-1$ at **every** order, including zero.

#### 3. Remove the weight

Let $u$ be any integer sequence of period $p$. Since shifting $p$ times is the identity on $u$, expanding $(1+\Delta)^p$ gives, for $r\ge0$,

$$
\Delta^{p+r}u=-\sum_{i=1}^{p-1}\binom pi\Delta^{i+r}u.
$$

All coefficients on the right are divisible by $p$. By induction, $\Delta^j u$ is divisible by $p^\ell$ whenever $j>\ell d$. This yields the exponent $\lfloor(j-1)/d\rfloor$ for $j>0$.

Apply the product rule to $(s(x+1)-1)u(x)$. For a term of orders $i+j=n$ with $j>0$, the combined exponent is at least

$$
1+\lfloor i/d\rfloor+\lfloor(j-1)/d\rfloor\ \ge\ \lfloor n/d\rfloor.
$$

For $j=0$ the weight alone suffices. Consequently

$$
\Delta^n\big(s(x+1)u(x)\big)\equiv\Delta^n u(x)\pmod {p^{\lfloor n/d\rfloor}}.
$$

Setting $u=g$ already proves the known bound. At $n=kd$, the congruence preserves one more digit than the bound requires.

#### 4. Evaluate the surviving digit

Write $S=\sum_{j=0}^{p-1}u(j)$. At order $d$, apply the shift formula to the partial sums $F(x)=\sum_{j<x}u(j)$. Since $\Delta F=u$, reducing $F(p)-F(0)$ modulo $p$ leaves only $\Delta^{p-1}u(0)$. Thus $\Delta^d u(0)\equiv S\pmod p$.

For $k\ge1$, take $r=kd-1$ in the recurrence above. The $i=1$ contribution is $-p\Delta^{kd}u$. Every $i\ge2$ gives a difference of order greater than $kd$ and a coefficient divisible by $p$, so these terms vanish modulo $p^{k+1}$. Iterating proves the weighted formula

$$
\Delta^{kd}\big(s(x+1)u(x)\big)\big|_{x=0}
\equiv (-p)^{k-1} S\pmod{p^k}.
$$

For $u=g$, the first $p-1$ signs cancel in pairs and the last sign is $-1$. Hence $S=-1$, which gives the [exact valuation](02-valuations/Sharp.lean#L106). For a different period with $p\mid S$, the same argument guarantees at least one additional power of $p$.

The unweighted congruence is a special case of the theory of [Fleck quotients](https://arxiv.org/abs/math/0603462). This proof derives it directly.

**Lean files** · [Audit.lean](02-valuations/Audit.lean) · [Bound.lean](02-valuations/Bound.lean) · [Sharp.lean](02-valuations/Sharp.lean)

**Reproduce the figures** · [experiment.py](02-valuations/experiment.py) · [graphs.py](02-valuations/graphs.py) · [Instructions](02-valuations/README.md) · [Back to contents](#contents)

<a name="03-square-divisors"></a>

## 03 · Square divisors

[Chapter](03-square-divisors/README.md) · [Lean proof](03-square-divisors/Windows.lean) · [Data and figures](03-square-divisors/figures) · [Verification log](03-square-divisors/verification/lean.txt) · [Sources](03-square-divisors/ATTRIBUTION.md)

**How often can a repeated prime prevent $n$ from dividing $\binom{2n}{n}$?** Take $n=9$. The number 9 contains two factors of 3, while $\binom{18}{9}=48620$ contains none. Call this a *repeated-prime deficit*.

For any fixed window length, the proportion of windows containing a deficit tends to zero. This chapter proves an explicit finite bound in Lean. It also gives an integer encoding for all multiples of large squares.

Both results concern steps toward [Erdős problem 396](https://www.erdosproblems.com/396). The case of a prime occurring just once remains outside the density bound. **The two proofs leave the full problem open.**

### How often does a window fail?

For $0\le a<N$, test each positive $n$ from $a$ through $a+L$. Write $E_L(N)$ for the starts where some prime $p$ satisfies

$$
v_p(n)\ge 2 \qquad\text{and}\qquad v_p\!\left(\binom{2n}{n}\right)<v_p(n).
$$

For all nonnegative integers $L,r,N$, [`SquareDigits.windowRate`](03-square-divisors/Windows.lean) gives

$$
2^{2r^2+14r+2}\le N+L
\quad\Longrightarrow\quad
2^r\lvert E_L(N)\rvert \le 4(L+1)(N+L).
$$

At $N=2^{20}$, direct counting finds 59,239 single starts and 267,215 five-term starts with a deficit. The plot measures the actual frequencies. The theorem becomes informative at much larger sizes.

![The observed proportion falls from 25% to 5.65% for one term and from 84.38% to 25.48% for five terms as the number of starts grows from 64 to 1,048,576.](03-square-divisors/figures/frequency.svg)

### How do the large primes fit?

For $K\ge1$, encode every representation $0<q^2k\le N$ with $q>K$ by $u=\lfloor N/q\rfloor+k$. A single division recovers $q=\lfloor N/u\rfloor+1$. Then subtraction recovers $k$. The base $q$ need not be prime.

![For N of 120, each representation has a different position. Position 22 decodes to base 6 and multiplier 2, yielding 72.](03-square-divisors/figures/positions.svg)

The [cover theorem](03-square-divisors/Slots.lean) uses $L$ offsets $1,\ldots,L$. The [density theorem](03-square-divisors/Windows.lean) uses $L+1$ offsets $0,\ldots,L$. The indices follow the two source statements.

### From integer positions to a uniform density estimate

#### 1. Count representations without summing a series

Suppose $K\ge1$, $q>K$, $k\ge1$ and $q^2k\le N$. Put $h=\lfloor N/q\rfloor$ and $u=h+k$. Then $qk\le h$, so

$$
(q-1)u=qh-h+(q-1)k\le qh-k<N<q(h+1)\le qu.
$$

Consequently $q=\lfloor N/u\rfloor+1$. This recovers $k=u-\lfloor N/q\rfloor$ as well. Since $q\le h<u$, we have $N<u^2$. The inequality $Ku<N$ gives the other endpoint. The positions therefore lie in

$$
\lfloor\sqrt N\rfloor < u\le\lfloor(N-1)/K\rfloor .
$$

For $N\ge1$ the number of starts $a\ge0$ for which at least one $a+j+1\le N$ with $0\le j<L$ is a multiple of such a square is at most

$$
L\max\left(0,\lfloor(N-1)/K\rfloor-\lfloor\sqrt N\rfloor\right).
$$

Use the image of the positions and offsets under the decoder followed by subtraction. Overlaps can only reduce the count. At $N=0$ no positive multiple exists. Taking $K=\max(1,LD)$ makes the count times $D$ at most $N$ for every $N$. See [Slots.lean](03-square-divisors/Slots.lean).

#### 2. Small primes force carries

In base $p$, a digit of at least $\lceil p/2\rceil$ forces a carry when doubling, regardless of the incoming carry. By Kummer's carry formula this contributes to $v_p\binom{2n}{n}$. The formal proof uses Mathlib's [factorization formula for binomial coefficients](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean).

Let $F(d,t,X)$ count the integers in $[0,X]$ with fewer than $t$ such digits among the lowest $d$ positions. Put $a=\lceil p/2\rceil$ and $Y=\lfloor X/p\rfloor$. Removing the units digit gives

$$
F(d+1,t+1,X)\le a F(d,t+1,Y)+(p-a)F(d,t,Y).
$$

The first group has $a$ digits. In the second group one forced carry uses up one unit of the allowance. Since $a+(p-a)/2\le5p/6$, induction gives

$$
6^d F(d,t,X)\le (5p)^d 2^t(\lfloor X/p^d\rfloor+1).
$$

For $d=4(w+t)$, $(5/6)^4<1/2$ and $p^d\le X$ imply $2^w F(d,t,X)\le 2X$. See `count_few` and `few_cost` in [Digits.lean](03-square-divisors/Digits.lean).

#### 3. Use the two known factors of the prime

Fix $p\le 2^r$. Set $s=\lfloor\log_2 p\rfloor$, $t=\lfloor\log_p 2^{2r}\rfloor$, $w=2r-2s$ and $d=4(w+t)$. Among the positive $n<N$ with $p^2\mid n$ there are two possibilities for a deficit.

1. If $p^{t+1}\mid n$, at most $N/2^{2r}$ multiples qualify.
2. Otherwise $v_p(n)\le t$. A deficit means fewer than $t$ forced carries. Remove the two trailing zero digits by writing $n=p^2m$. Apply the previous estimate with $X=\lfloor N/p^2\rfloor$. This contributes at most $2N/2^{2r}$, because $p^2 2^w\ge2^{2r}$.

The required condition $p^{d+2}\le N$ follows from the uniform threshold. Indeed,

$$
\begin{aligned}
\log_2(p^{d+2})
&\le 8(s+1)(r-s)+8r+2r\\
&\le 2(r+1)^2+10r=2r^2+14r+2.
\end{aligned}
$$

The last step uses $4(s+1)(r-s)\le(r+1)^2$. Choosing the depth for each prime keeps the exponent quadratic. The same method with one removed digit yields the separate fixed-prime estimate `fixed_prime_rate_sharp` with exponent $4r^2+13r+1$.

#### 4. Sum and shift

There are at most $2^r$ small primes, so their exceptional set has size at most $3N/2^r$. For $p>2^r$, the decoder bounds the number of multiples of $p^2$ across all such primes by $N/2^r$. Replace $N$ by $N+L$ and take the union over the $L+1$ offsets. The result is [`windowRate`](03-square-divisors/Windows.lean).

To get a proportion at most $1/D$ for any positive integer $D$, take $r$ with $2^r\ge8(L+1)D$. Once $N\ge L$ and $N\ge2^{2r^2+14r+2}$, we have $N+L\le2N$. This proves zero density for every fixed $L$.

**Lean files** · [Audit.lean](03-square-divisors/Audit.lean) · [Digits.lean](03-square-divisors/Digits.lean) · [Slots.lean](03-square-divisors/Slots.lean) · [Windows.lean](03-square-divisors/Windows.lean)

**Reproduce the figures** · [graphs.py](03-square-divisors/graphs.py) · [Instructions](03-square-divisors/README.md) · [Back to contents](#contents)

<a name="04-pascal-cuts"></a>

## 04 · Cuts of Pascal’s triangle

[Chapter](04-pascal-cuts/README.md) · [Lean proof](04-pascal-cuts/Boundary.lean) · [Data and figures](04-pascal-cuts/figures) · [Verification log](04-pascal-cuts/verification/lean.txt) · [Sources](04-pascal-cuts/ATTRIBUTION.md)

**Two consecutive row numbers can rule out a balanced monotone cut.** More precisely, if row $r$ is full and row $r+1$ is not, neither $r$ nor $r+1$ can be a power of a prime with positive exponent.

This is a partial result on [Mathematics Stack Exchange 4815847](https://math.stackexchange.com/questions/4815847) and [MathOverflow 514243](https://mathoverflow.net/questions/514243). The question asks whether a straight line can divide the interior entries into two groups of equal weight. **The general question remains open here.**

### What the proof counts

Use rows through $N$, remove the outer ones, and give cell $(r,k)$ weight $\binom{r}{k}$ for $1\le k<r$. The target on each side is $2^N-N-1$. A cut is monotone if moving to a larger row and a larger column, allowing equality in either coordinate, keeps excluded cells excluded. Every inequality $ar+bk\le c$ with $a,b\ge 0$ defines such an included region.

Fix an integer $0<q<N$. If the included cells all have $k<q$, and those on the bottom row also have $k<N-q$, the included weight falls short of half by **at least $q$**. This bound holds even without monotonicity. For $N=2q$ the vertical cut $k<q$ attains it.

![A cut at column five through row ten keeps 1008 of the 2026 units of weight, five short of half.](04-pascal-cuts/figures/sharp-cut.svg)

### Which boundaries survive?

For $N=18$, the only possible last full row left by the prime-power test is $14$. A separate search checks all 2,380 monotone cuts with that boundary. The closest misses half by one.

![Number of nonempty proper monotone cuts by last full row. Only row 14 survives the prime-power test.](04-pascal-cuts/figures/boundary-counts.svg)

The finite calculation covers all 262,142 monotone subsets for $2\le N\le18$, including the two trivial subsets for each $N$. It found zero balanced cuts. The [counts and minimum gaps](04-pascal-cuts/figures/boundaries.csv) and [780 checks of the bound](04-pascal-cuts/figures/corners.csv) are reproducible Python experiments. The Lean proof works for arbitrary $N$ under its stated hypotheses.

### Scope and credit

[PR #267875](https://github.com/lefttosolve2/open-math-agents/pull/267875) covers the crossing step of a reduction. This chapter also gives a sharp example and combines the bound with the prior modular argument for monotone cuts. The PR link records the submission status.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), assisted by OpenAI Codex (GPT-6). Based on work by @mgv27, @cj-55m and @Oceanswave. See [sources and changes](04-pascal-cuts/ATTRIBUTION.md), [Apache 2.0](04-pascal-cuts/LICENSE) and [NOTICE](04-pascal-cuts/NOTICE). No claim of priority or independent human review.

### Why two neighboring rows matter

#### 1. Count the largest possible included weight

The interior of row $i\ge1$ weighs $2^i-2$. Summing through row $N$ gives $2^{N+1}-2N-2$. Write $H=2^N-N-1$ for half.

Suppose every included cell has $k<q$ and every included cell on the last row also has $k<N-q$, where $0<q<N$. For the unrestricted subset bound, extend the excluded set to include all points outside the triangle. This gives the global hypotheses of `mass_deficit` without changing the weight. Above the last row the hockey-stick identity bounds the contribution from column $k$ by

$$
\sum_{i=k+1}^{N-1}\binom{i}{k}=\binom{N}{k+1}-1.
$$

The missing one is the endpoint at $i=k$. Thus the included weight $W$ satisfies

$$
W\le\sum_{k=1}^{q-1}\left(\binom{N}{k+1}-1\right)
+\sum_{k=1}^{N-q-1}\binom{N}{k}.
$$

The last sum may overcount when $N-q>q$. Reflect it using $k\mapsto N-k$. The two binomial sums now cover exactly positions $2$ through $N-1$ in row $N$. The omitted positions $0,1,N$ weigh $N+2$. Subtract the $q-1$ missing endpoints to obtain $W\le H-q$.

At $N=2q$, including precisely $k<q$ makes every inequality an equality. For $N=10$ and $q=5$ the weight is $623+385=1008$, against $H=1013$.

**Lean.** [Deficit.lean](04-pascal-cuts/Deficit.lean) proves the bound for column heights and specializes it to the rational line in the Left To Solve step. [Boundary.lean](04-pascal-cuts/Boundary.lean) gives the subset version and the equality case.

#### 2. Apply the prime-power obstruction

Suppose exclusion is upward closed in both coordinates. Write $q=p^e\le N$ with $p$ prime and $e>0$. Assume $(q-1,q-2)$ is included and $(q+1,q)$ is excluded. We use a predicate on the entire nonnegative grid, even when a test point lies outside the triangle. Only interior cells contribute weight. For a monotone cut specified just on the triangle, take the upward closure of its excluded cells in the whole grid. This preserves membership on the triangle.

All rows before $q$ are full. All interior cells at $k\ge q$ are excluded. If $q<N$ and $(N,N-q)$ is excluded, the preceding bound rules out balance.

In the remaining case consider row $q+j$ for $0\le j\le N-q$. Modulo $p$,

$$
(1+x)^{q+j}\equiv(1+x^q)(1+x)^j.
$$

The unshifted copy contributes nothing to the excluded weight. Indeed $1\le k\le j$ puts the cell weakly above and to the left of the included bottom test point. If $q=N$ then $j=0$ and this range is empty. The shifted copy contributes $2^j-1$ because all its cells are excluded except that the final endpoint is absent from the grid.

Consequently the excluded weight is congruent to

$$
\sum_{j=0}^{N-q}(2^j-1)=2^{N-q+1}-(N-q)-2
\equiv 2^N-N-2=H-1\pmod p.
$$

Here $2^q\equiv 2$ and $q\equiv0$ modulo $p$. No division by 2 is needed, so this also works for $p=2$. Equal weights would force the excluded weight to be $H$.

**Lean.** The modular argument is due to @Oceanswave. [Grid.lean](04-pascal-cuts/Grid.lean) contains the relevant upstream lemmas. The theorem `prime_boundary` in [Boundary.lean](04-pascal-cuts/Boundary.lean) combines the two arguments.

#### 3. Use the last full row

If $2\le r<N$ is the last full row, then $(r,r-1)$ is included and $(r+1,r)$ is excluded. Upward closure gives the two test points in section 2 for either $q=r$ or $q=r+1$. Thus neither can be a prime power. This leaves pairs such as $14,15$ undecided. A line with coefficients of opposite signs need not give a monotone cut in these coordinates.

#### 4. Reproduce the finite search

For each last full row $r$, record the included widths of rows $r+1$ through $N$. They form a weakly decreasing sequence with values from $0$ to $r-1$. Conversely, any such sequence gives a monotone cut. There are $\binom{N-1}{r-1}$ choices. The conventions $r=1$ and $r=N$ give the empty and full sets.

[experiment.py](04-pascal-cuts/experiment.py) enumerates these sequences, checks the counts and sums the prefix weights using exact integers. Each $N$ gives $2^{N-1}$ subsets. The enumeration provides a check on examples and does not settle the unbounded question.

**Lean files** · [Audit.lean](04-pascal-cuts/Audit.lean) · [Boundary.lean](04-pascal-cuts/Boundary.lean) · [Deficit.lean](04-pascal-cuts/Deficit.lean) · [Grid.lean](04-pascal-cuts/Grid.lean)

**Reproduce the figures** · [experiment.py](04-pascal-cuts/experiment.py) · [graphs.py](04-pascal-cuts/graphs.py) · [Instructions](04-pascal-cuts/README.md) · [Back to contents](#contents)

<a name="05-ballot-powers"></a>

## 05 · Odd powers of ballot numbers

[Chapter](05-ballot-powers/README.md) · [Lean proof](05-ballot-powers/Ballot.lean) · [Data and figures](05-ballot-powers/figures) · [Verification log](05-ballot-powers/verification/lean.txt) · [Sources](05-ballot-powers/ATTRIBUTION.md)

**Pick any row of Pascal’s triangle. Stop at any column.** Take consecutive differences starting from zero, raise each difference to the same odd power and add. The last binomial coefficient always divides the sum.

For instance, row 5 starts with $1,5,10$. The differences are $1,4,5$. Their fifth powers add to $1+1024+3125=4150$, exactly $415$ times the last entry.

### The theorem

For every $0\le m\le n$ and every positive odd integer $p$, set $\binom n{-1}=0$. Then

$$
\binom{n}{m}\ \bigg|\
\sum_{k=0}^{m}\left(\binom nk-\binom n{k-1}\right)^p.
$$

[Ballot.odd_ballot](05-ballot-powers/Ballot.lean) covers the entire row, including columns past the middle. At $m=\lfloor n/2\rfloor$ the differences are ballot numbers. Their first powers telescope to the central binomial coefficient.

![In row 17, the differences of the residues modulo 7 occur in opposite pairs within each block.](05-ballot-powers/figures/reflection.svg)

The graph illustrates one factor. The [full proof](05-ballot-powers/Proof.md) uses polynomial divisibility to capture every factor with its multiplicity. A single reflection argument handles all odd powers. Even powers can fail. The first two entries of row 3 give differences 1 and 2, whose squares add to 5. The last entry, 3, does not divide 5.

### What changed

The earlier Lean proofs by [@tchayen](https://github.com/tchayen) already establish the fifth and seventh powers. This development uses their cyclotomic argument. A shorter block calculation and a telescoping correction let us treat an arbitrary odd exponent directly.

[Left To Solve PR #266983](https://github.com/lefttosolve2/open-math-agents/pull/266983) proposes the shorter proofs. The two seventh-power entries ask for the same divisibility. The original solver retains first-solve credit.

| Entry | Power | Earlier length | Submitted length | Reduction |
|---|---:|---:|---:|---:|
| [A361888](https://oeis.org/A361888) | 5 | 20,998 | 9,401 | 55.23% |
| [A361890](https://oeis.org/A361890) | 7 | 12,810 | 9,401 | 26.61% |
| [A361891](https://oeis.org/A361891) | 7 | 12,810 | 9,401 | 26.61% |

Lengths refer to the individual files in the submission. The [registry’s script](https://github.com/lefttosolve2/open-math-agents/blob/32467802614943b390034d7ecf8db1cdd73c3a0a/tools/prooflen.py) excludes comments and whitespace. This chapter presents the shared mathematics once. OpenAI Codex assisted with the proof, code, tests and exposition. No priority claim is made.

### Numerical checks

![Logarithmic graph of the quotients for powers 3, 5 and 7 through row 100.](05-ballot-powers/figures/growth.svg)

The [exact data](05-ballot-powers/figures/quotients.csv) record the central quotients through row 180. The [Python script](05-ballot-powers/check.py) also checks every stopping point in each row for all eight positive odd powers through 15. It performs 131,768 integer divisibility checks. Lean proves the unrestricted result.

### How reflection proves divisibility

[Theorem and examples](05-ballot-powers/README.md) · [Lean source](05-ballot-powers/Ballot.lean) · [Attribution](05-ballot-powers/ATTRIBUTION.md)

Two facts explain the argument. First, a row of Gaussian binomial coefficients breaks into symmetric blocks at suitable roots of unity. Second, the correction

$$
g(x,y)=(x-y)^p-(x^p-y^p)
$$

changes sign under reflection and vanishes on both axes whenever $p$ is odd. This lets us ignore transitions through zero and cancel everything else in pairs.

#### 1. Which factors do we need?

Let $Q(n,k)$ be the Gaussian binomial polynomial in $q$, with $Q(n,0)=1$ and $Q(n,k)=0$ for $k>n$. It satisfies

$$
Q(n+1,k+1)=Q(n,k+1)+q^{n-k}Q(n,k)\qquad(0\le k\le n).
$$

At $q=1$ it gives $\binom nk$. For $m\le n$, its factorization is

$$
Q(n,m)=\prod_{\substack{2\le d\le n \\ n\bmod d<m\bmod d}}\Phi_d(q).
$$

Indeed the $q$-factorial of order $n$ contains $\Phi_d$ with exponent $\lfloor n/d\rfloor$. Subtract the exponents for $m$ and $n-m$. The result is 0 or 1, with 1 exactly when subtracting $m$ from $n$ requires borrowing in the last digit in base $d$. See `qBinom_eq_prod_cyclotomic`.

We will show that every listed factor divides

$$
F(q)=1+\sum_{k=0}^{m-1}(Q(n,k+1)-Q(n,k))^p .
$$

#### 2. What a block looks like

Fix a listed $d$ and a primitive $d$-th root $\zeta$. Write $n=ad+s$ with $0\le s<d$. We have $s<m\bmod d$, so $s\le d-2$. Let $c_k=Q(n,k)(\zeta)$.

For every block number $j$ and $0\le i<d$, the lemma `block` proves

$$
c_{dj+i}=Q(ad,dj)(\zeta)\,Q(s,i)(\zeta).
$$

For $s=0$ the terms with $i>0$ vanish by the factorization or by being outside their row. To pass to the next row, apply the recurrence. The factor $\zeta^{d(a-j)}$ equals one for $j\le a$, so the low indices follow the same recurrence as row $s$. At $i=0$ the preceding block ends in zero. For $j>a$ the entire block vanishes.

The scalar $Q(ad,dj)(\zeta)$ is irrelevant. Each block starts with $s+1$ symmetric entries and ends in zeros. The final partial block includes the symmetric part and at least one zero, since $m\bmod d>s$.

#### 3. A sum that cancels

Telescope the powers of the individual entries to get

$$
F(\zeta)=c_m^p+\sum_{k=0}^{m-1}g(c_{k+1},c_k).
$$

The first term vanishes. Within the symmetric part of a block, reflection reverses each adjacent pair and negates its contribution. Every remaining pair contains zero, including any pair crossing a block boundary. This proves $F(\zeta)=0$. See `ballot_zero`.

#### 4. Return to integers

Each $\Phi_d$ is the minimal polynomial of its primitive root over the rationals. Since these polynomials are pairwise coprime, their product $Q(n,m)$ divides $F$ over the rationals. The divisor is monic with integer coefficients, so division has integer quotient. Evaluating at one gives the required integer divisibility.

This final step preserves prime powers even if different cyclotomic factors evaluate to the same prime. See `odd_ballot`. The middle-column theorem `odd_power` follows by telescoping the first powers.

**Lean files** · [Audit.lean](05-ballot-powers/Audit.lean) · [Ballot.lean](05-ballot-powers/Ballot.lean)

**Reproduce the figures** · [check.py](05-ballot-powers/check.py) · [Instructions](05-ballot-powers/README.md) · [Back to contents](#contents)

<a name="06-levin-inequality"></a>

## 06 · Levin’s weighted inequality

[Chapter](06-levin-inequality/README.md) · [Lean proof](06-levin-inequality/Levin/Main.lean) · [Data and figures](06-levin-inequality/figures) · [Verification log](06-levin-inequality/verification/lean.txt) · [Sources](06-levin-inequality/ATTRIBUTION.md)

**The two sides agree at 7. The left side is strictly larger for every integer from 8 onward.** This project gives a Lean proof of [Bruce Levin’s MathOverflow question](https://mathoverflow.net/questions/490637/a-combinatorial-inequality) using a recurrence and a finite induction argument.

Levin [answered the question](https://mathoverflow.net/a/513210) in July 2026. This is an alternative formal proof of a known result. OpenAI Codex generated the argument, formalization, tests and exposition under Samir Kahvedzic’s direction.

### The question

Pick a positive integer $K$ no larger than $m=\lfloor n/3\rfloor$. Give each possible value $k$ a weight $\binom{2k-1}{k}$ and divide by the sum of those weights to obtain probabilities. For every integer $n\ge 7$, is it true that

$$
2\,\mathbb E\!\left[\binom{n-1-2K}{K}\right]
\ \ge\
\mathbb E\!\left[\binom{n-2K}{K}\right] \,?
$$

At $n=8$, the only possible values of $K$ are 1 and 2, with probabilities $1/4$ and $3/4$. The left side is $2(5/4+9/4)=7$. The right side is $6/4+18/4=6$. The margin is one sixth of the right side.

![The relative margin starts at zero at 7, reaches 16.67% at 8 and fluctuates before declining to 0.335% at 150.](06-levin-inequality/figures/margin.svg)

The graph shows selected values through 150. [Exact calculations](06-levin-inequality/figures/margin.csv) compare two algorithms through 500. The [Lean theorem](06-levin-inequality/Levin/Main.lean) covers every integer $n\ge7$.

### How the proof works

1. **Remove the common denominator.** Add a zero-index term and express the difference using a single sum $A_n$. The inequality is equivalent to $2A_{n-1}-A_n\ge1$.
2. **Find a recurrence.** Pascal’s identity gives two relations for $A_n$ and an auxiliary sum. Eliminating the auxiliary sum yields a recurrence for the difference between the two sides.
3. **Prove the sign.** One coefficient in the recurrence for changes is negative. Substituting the preceding equation gives [a relation with nonnegative coefficients](06-levin-inequality/Levin/Positivity.lean). Four consecutive positive changes start the induction.

[Read the derivation](06-levin-inequality/Proof.md) or inspect the [Lean proof of the recurrence](06-levin-inequality/Levin/Recurrence.lean).

### Why a finite recurrence is enough

[Question and graph](06-levin-inequality/README.md) · [Lean sources](06-levin-inequality/Levin) · [Attribution](06-levin-inequality/ATTRIBUTION.md)

Write $W_m=\sum_{k=1}^m\binom{2k-1}{k}$, where $m=\lfloor n/3\rfloor$. For $n\ge7$ this is positive. Let $L_n$ and $R_n$ denote the two expectations in the question, including the factor of two on the left.

#### 1. Removing the normalizing constant

Use Levin’s two sums from [equations (2.3) and (2.4)](https://arxiv.org/pdf/2607.07837#page=7). For $0\le 3k\le n$, put

$$
t_{n,k}=\binom{2k}{k}\binom{n-2k}{k},\quad
A_n=\sum_{k=0}^{\lfloor n/3\rfloor} t_{n,k},\quad
B_n=\sum_{k=0}^{\lfloor n/3\rfloor} k\,t_{n,k}.
$$

Set $t_{n,k}=0$ beyond the indicated range. The zero-index term of $A_n$ is one. For $k>0$, the central binomial coefficient is twice the weight in the question. Thus

$$
2 W_m(L_n-R_n)=2A_{n-1}-A_n-1.
$$

This also holds when $n$ is divisible by three. The extra term at $k=n/3$ on the left has binomial coefficient zero. See [A_eq](06-levin-inequality/Levin/Main.lean).

#### 2. Two identities and one elimination

At each $k$ the identity $(s-k)\binom{s}{k}=s\binom{s-1}{k}$ relates adjacent rows of the array. Pascal’s identity relates an adjacent pair to the preceding column. Summing the resulting equalities gives

$$
(n+1)(A_{n+1}-A_n)=3B_{n+1}-2B_n,
\qquad B_{n+3}-B_{n+2}=4B_n+2A_n.
$$

For the second identity, subtract the binomials at column $k+1$ before summing. The surviving factor simplifies because $(k+1)\binom{2k+2}{k+1}=(4k+2)\binom{2k}{k}$. [Recurrence.lean](06-levin-inequality/Levin/Recurrence.lean) checks both identities including the cutoff terms.

Subtract the first identity at consecutive indices and use the second one to eliminate the differences of $B$. For $n\ge0$ this yields

$$
(n+4)A_{n+4}=(2n+7)A_{n+3}-(n+3)A_{n+2}
+(4n+10)A_{n+1}-(4n+8)A_n.
$$

#### 3. Removing the negative coefficient

Let $D_n=2A_n-A_{n+1}$ and $c_n=D_{n+1}-D_n$. We need $D_{n-1}\ge1$ at the index in the original problem. The recurrence for $A$ implies

$$
(n+5)c_{n+3}=(n+2)c_{n+2}-2c_{n+1}+(4n+10)c_n+2D_n.
$$

To eliminate the negative term, take this equation at $n+1$ and substitute for $c_{n+3}$ from the displayed equation. The result is

$$
\begin{aligned}
(n+6)(n+5)c_{n+4}
&=(n-1)(n+4)c_{n+2}+4(n+4)^2c_{n+1}\\
&\quad+(n+3)(4n+10)c_n\\
&\quad+2(n+3)D_n+2(n+5)D_{n+1}.
\end{aligned}
$$

Every coefficient on the right is nonnegative for $n\ge1$. The last two are strictly positive. [Positivity.lean](06-levin-inequality/Levin/Positivity.lean) starts the induction with these exact values.

| Index | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|
| $D_n$ | 29 | 113 | 191 | 241 |
| $c_n$ | 84 | 78 | 50 | 322 |

If four consecutive indices from $n$ through $n+3$ have $D>1$ and $c>0$, the identity gives $c_{n+4}>0$ and the definition gives $D_{n+4}=D_{n+3}+c_{n+3}>1$. Induction now covers every index from 12 on.

Finally $D_6,\ldots,D_{11}$ equal $1,9,3,3,29,31$. Translating back by one index proves [equality at 7 and strict inequality for all larger integers](06-levin-inequality/Levin/Main.lean).

**Lean files** · [Audit.lean](06-levin-inequality/Audit.lean) · [Main.lean](06-levin-inequality/Levin/Main.lean) · [Positivity.lean](06-levin-inequality/Levin/Positivity.lean) · [Recurrence.lean](06-levin-inequality/Levin/Recurrence.lean) · [Levin.lean](06-levin-inequality/Levin.lean)

**Reproduce the figures** · [check.py](06-levin-inequality/check.py) · [Instructions](06-levin-inequality/README.md) · [Back to contents](#contents)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All six chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 101 named axiom checks, replays 19 modules through the Lean kernel and regenerates 11 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
