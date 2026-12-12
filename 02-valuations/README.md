# When a binomial valuation bound is exact

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 02 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026 · Assisted by OpenAI Codex**

[Exact theorem](Sharp.lean#L106) · [Proof guide](Proof.md) · [Verification log](verification/lean.txt) · [Sources](ATTRIBUTION.md)

**For every odd prime $p$, the lower bound in [MathOverflow 510730](https://mathoverflow.net/questions/510730) is attained infinitely often.** At the indices $m=1+k(p-1)$, with $k\ge 1$, the sum is divisible by exactly $k-1$ powers of $p$.

For example, set $p=5$ and $k=3$. The theorem gives $a_{13}\equiv -25\pmod{125}$. So $25$ divides $a_{13}$ and $125$ does not.

![The valuation at 3 and the lower bound up to m equals 41. Every odd index after 1 lies on the bound. At m equals 28, the exponent exceeds it by seven.](figures/staircase.svg)

## The sum and the result

For $m\ge 1$, write

$$
a_m=\sum_{j=0}^{m-1}(-1)^{m+j+\lfloor(j+1)/p\rfloor}
\binom{m-1}{j}\frac{(p(j+1))!}{p^{j+1}(j+1)!}.
$$

John C's [lower bound](https://mathoverflow.net/a/511184) gives $v_p(a_m)\ge \lfloor(m-2)/(p-1)\rfloor$. Here $v_p$ counts how many times an integer can be divided by $p$. We use $v_p(0)=+\infty$. At $m=1$ the floor is $-1$. The Lean statement and both plots use the automatic integer bound of 0 there.

The [leading digit theorem](Sharp.lean#L100) gives more information at the specified indices.

$$
\boxed{a_{1+k(p-1)}\equiv (-1)^k p^{k-1}\pmod{p^k}}
\qquad (k\ge 1).
$$

After dividing by $p^{k-1}$, the residue modulo $p$ alternates between $-1$ and $1$. Neither is zero. In Lean, the natural number parameter starts at zero and represents $k-1$.

| Result | Lean declaration |
| --- | --- |
| Known lower bound, shorter proof | [OMA.solution](Bound.lean#L296) |
| Removal of the signed factorial weight | [remove_weight](Bound.lean#L261) |
| Leading digit for any integer sequence of period $p$ times that weight | [weighted_digit](Sharp.lean#L75) |
| Leading digit for the original sum | [leading_digit](Sharp.lean#L100) |
| Exact divisibility and failure at the next power | [sharp](Sharp.lean#L106) |

## What the proof explains

Each term combines an irregular factorial quotient with a sign. Moving one alternating sign into the quotient leaves a sequence with period $p$. Taking finite differences shows that the signed quotient can be replaced by 1 at the required precision. The sum of one period of the remaining signs is $-1$, which determines the leading digit.

![Nine rows of valuations. Large teal circles show equality at the indices covered by the theorem. Small dots indicate additional equalities and orange diamonds show strict inequality.](figures/progressions.svg)

The teal circles mark a sufficient condition for equality. The smaller dots show that it also occurs elsewhere. The [data](figures/valuations.csv) cover 1,097 pairs of primes and indices, including 121 on the proved progressions. Two integer calculations agree on all values. The proof covers all odd primes and arbitrarily large indices on the progressions.

## Verify locally

From the collection root, run `cd 02-valuations` once before using the commands below.

With [Elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run the following from this directory.

~~~sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Bound.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
~~~

The project pins Lean 4.33.1 and a Mathlib commit. The [workflow](../.github/workflows/verify.yml) compiles both files, checks the axiom lists of 24 declarations, replays both modules with `leanchecker`, and reproduces the CSV and figures. The Python program uses only the standard library.

## Credit and scope

John C gave the original bound. @JeremyDevs formalized the statement and @Solfanbtc supplied the first Left To Solve proof. [PR #267726](https://github.com/lefttosolve2/open-math-agents/pull/267726) proposes a shorter proof of that same bound. The exact valuation and the general transfer theorem appear in this chapter. See [prior work and AI disclosure](ATTRIBUTION.md) for the distinction and the connection with Fleck quotients.

[Apache 2.0](LICENSE) · [Upstream notice](NOTICE) · [Citation](CITATION.cff)
