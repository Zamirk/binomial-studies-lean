# Binomial divisibility along an arithmetic progression

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 01 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Choose integers $p>q>1$ and any positive integer $m$ coprime to both.** There are positive integers $a,d$ such that

$$
m \mid \binom{p^{a+dj}}{q^{a+dj}} \qquad \text{for every integer } j\ge 0.
$$

For example, $72$ divides $\binom{7^n}{5^n}$ for **every** $n=3+24j$, starting at $3,27,51,75,\ldots$. The [general theorem](Progressions.lean) and [this explicit example](Example.lean) are both verified in Lean.

[Proof guide](Proof.md) · [Verification log](verification/lean.txt) · [Prior work and attribution](ATTRIBUTION.md)

## Why five carries suffice

At $n=3$ we have $7^3=343$ and $5^3=125$. Reduce both numbers modulo $16,32,64,3,9$. In every row, the larger number leaves the smaller remainder.

![The ordered pairs of remainders for 343 and 125 are (7,13), (23,29), (23,61), (1,2) and (1,8).](figures/five-carries.svg)

By Kummer’s theorem, the first three rows each contribute a factor of $2$ and the final two each contribute a factor of $3$. Together they give $2^3\cdot3^2=72$. The same five comparisons work at $n=27$. Since raising either base to the power $48$ gives residue $1$ modulo both $64$ and $9$, the two checks repeat for all $n\equiv3\pmod{24}$.

## What the proof covers

| Lean theorem | Conclusion |
|---|---|
| [`progression`](Progressions.lean) | A single infinite progression works for the entire modulus, including even and composite moduli. |
| [`arbitrarilyLarge`](Progressions.lean) | For every $h,N\ge0$, some $n>N$ gives divisibility by $m^h$. |
| [`original`](Progressions.lean) | For a prime $r>p>q>1$, at least one positive exponent works. |
| [`seventyTwo`](Example.lean) | An explicit progression works for $(p,q,m)=(7,5,72)$. |

[MathOverflow 283944](https://mathoverflow.net/questions/283944) asks the prime case. [Zhoraster answered it in 2017](https://math.stackexchange.com/a/2481429). This project extends the single-prime construction to a simultaneous condition on all prime powers dividing $m$. No priority claim is made.

## How often does the example work?

![The exponent of 72 in the binomial coefficient for n from 1 to 144. Only n equal to 1 and 2 have exponent zero.](figures/powers-of-72.svg)

The orange diamonds mark the progression proved in Lean. In the first 144 exponents, the only exceptions to divisibility by 72 are $1$ and $2$. That finite count leaves the other classes beyond 144 undecided. The [plot script](graphs.py) checks each valuation by factorial division and by counting borrows.

## Reproduce the checks

From the collection root, run `cd 01-carries` once before using the commands below.

Use [Elan](https://github.com/leanprover/elan), Bash and Python 3. The toolchain is Lean 4.33.1 with the Mathlib revision in [lakefile.toml](lakefile.toml).

```bash
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

[The workflow](../.github/workflows/verify.yml) builds six modules from source, checks the axiom lists of all 21 named results and replays the modules with Lean’s kernel checker. [SHA256SUMS](SHA256SUMS) records the source files, figures and local verification log.

Developed by Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. An independent AI pass reviewed the mathematical argument. No human peer review is claimed. Released under [Apache 2.0](LICENSE) with [upstream notices](NOTICE).
