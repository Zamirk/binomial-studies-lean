# Square divisors and carries in central binomial coefficients

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 03 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**How often can a repeated prime prevent $n$ from dividing $\binom{2n}{n}$?** Take $n=9$. The number 9 contains two factors of 3, while $\binom{18}{9}=48620$ contains none. Call this a *repeated-prime deficit*.

For any fixed window length, the proportion of windows containing a deficit tends to zero. This chapter proves an explicit finite bound in Lean. It also gives an integer encoding for all multiples of large squares.

Both results concern steps toward [Erdős problem 396](https://www.erdosproblems.com/396). The case of a prime occurring just once remains outside the density bound. **The two proofs leave the full problem open.**

## How often does a window fail?

For $0\le a<N$, test each positive $n$ from $a$ through $a+L$. Write $E_L(N)$ for the starts where some prime $p$ satisfies

$$
v_p(n)\ge 2 \qquad\text{and}\qquad v_p\!\left(\binom{2n}{n}\right)<v_p(n).
$$

For all nonnegative integers $L,r,N$, [`SquareDigits.windowRate`](Windows.lean) gives

$$
2^{2r^2+14r+2}\le N+L
\quad\Longrightarrow\quad
2^r\lvert E_L(N)\rvert \le 4(L+1)(N+L).
$$

At $N=2^{20}$, direct counting finds 59,239 single starts and 267,215 five-term starts with a deficit. The plot measures the actual frequencies. The theorem becomes informative at much larger sizes.

![The observed proportion falls from 25% to 5.65% for one term and from 84.38% to 25.48% for five terms as the number of starts grows from 64 to 1,048,576.](figures/frequency.svg)

## How do the large primes fit?

For $K\ge1$, encode every representation $0<q^2k\le N$ with $q>K$ by $u=\lfloor N/q\rfloor+k$. A single division recovers $q=\lfloor N/u\rfloor+1$. Then subtraction recovers $k$. The base $q$ need not be prime.

![For N of 120, each representation has a different position. Position 22 decodes to base 6 and multiplier 2, yielding 72.](figures/positions.svg)

The [cover theorem](Slots.lean) uses $L$ offsets $1,\ldots,L$. The [density theorem](Windows.lean) uses $L+1$ offsets $0,\ldots,L$. The indices follow the two source statements.

## Read and reproduce

From the collection root, run `cd 03-square-divisors` once before using the commands below.

| File | Result |
|---|---|
| [Slots.lean](Slots.lean) | Encoding, finite cover and a single cutoff valid for all $N$ |
| [Digits.lean](Digits.lean) | Carry counts and explicit bounds for one prime |
| [Windows.lean](Windows.lean) | Uniform bound and zero density for fixed window length |
| [Proof.md](Proof.md) | Derivation of the exponent and constants |
| [ATTRIBUTION.md](ATTRIBUTION.md) | Prior arguments, related bounds and precise claims |

With Elan, Git, Bash and Python 3 installed, run the following from this directory. Lean 4.33.1 and Mathlib are pinned. The plots need only the Python standard library.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [local audit](verification/lean.txt) records all 20 theorem checks and three kernel replays. The workflow repeats the verification on each push and pull request. File hashes are in [SHA256SUMS](SHA256SUMS).

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), assisted by OpenAI Codex. [Apache 2.0](LICENSE). See [CITATION.cff](CITATION.cff).
