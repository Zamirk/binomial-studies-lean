# Odd powers of ballot numbers

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 05 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026**

[Lean theorem](Ballot.lean#L275) · [Proof guide](Proof.md) · [Verification log](verification/lean.txt) · [Sources and AI disclosure](ATTRIBUTION.md)

**Pick any row of Pascal’s triangle. Stop at any column.** Take consecutive differences starting from zero, raise each difference to the same odd power and add. The last binomial coefficient always divides the sum.

For instance, row 5 starts with $1,5,10$. The differences are $1,4,5$. Their fifth powers add to $1+1024+3125=4150$, exactly $415$ times the last entry.

## The theorem

For every $0\le m\le n$ and every positive odd integer $p$, set $\binom n{-1}=0$. Then

$$
\binom{n}{m}\ \bigg|\
\sum_{k=0}^{m}\left(\binom nk-\binom n{k-1}\right)^p.
$$

[Ballot.odd_ballot](Ballot.lean) covers the entire row, including columns past the middle. At $m=\lfloor n/2\rfloor$ the differences are ballot numbers. Their first powers telescope to the central binomial coefficient.

![In row 17, the differences of the residues modulo 7 occur in opposite pairs within each block.](figures/reflection.svg)

The graph illustrates one factor. The [full proof](Proof.md) uses polynomial divisibility to capture every factor with its multiplicity. A single reflection argument handles all odd powers. Even powers can fail. The first two entries of row 3 give differences 1 and 2, whose squares add to 5. The last entry, 3, does not divide 5.

## What changed

The earlier Lean proofs by [@tchayen](https://github.com/tchayen) already establish the fifth and seventh powers. This development uses their cyclotomic argument. A shorter block calculation and a telescoping correction let us treat an arbitrary odd exponent directly.

[Left To Solve PR #266983](https://github.com/lefttosolve2/open-math-agents/pull/266983) proposes the shorter proofs. The two seventh-power entries ask for the same divisibility. The original solver retains first-solve credit.

| Entry | Power | Earlier length | Submitted length | Reduction |
|---|---:|---:|---:|---:|
| [A361888](https://oeis.org/A361888) | 5 | 20,998 | 9,401 | 55.23% |
| [A361890](https://oeis.org/A361890) | 7 | 12,810 | 9,401 | 26.61% |
| [A361891](https://oeis.org/A361891) | 7 | 12,810 | 9,401 | 26.61% |

Lengths refer to the individual files in the submission. The [registry’s script](https://github.com/lefttosolve2/open-math-agents/blob/32467802614943b390034d7ecf8db1cdd73c3a0a/tools/prooflen.py) excludes comments and whitespace. This chapter presents the shared mathematics once. OpenAI Codex assisted with the proof, code, tests and exposition. No priority claim is made.

## Numerical checks

![Logarithmic graph of the quotients for powers 3, 5 and 7 through row 100.](figures/growth.svg)

The [exact data](figures/quotients.csv) record the central quotients through row 180. The [Python script](check.py) also checks every stopping point in each row for all eight positive odd powers through 15. It performs 131,768 integer divisibility checks. Lean proves the unrestricted result.

## Reproduce the verification

From the collection root, run `cd 05-ballot-powers` once before using the commands below.

With Elan, Bash and Python 3.9 or newer, run the following from this directory.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Ballot.lean | sort -u)
lake env bash verify.sh
python3 check.py
git diff --exit-code -- figures/
```

[GitHub Actions](../.github/workflows/verify.yml) compiles the standalone proof, checks the axioms of the general theorem and its specializations, replays the module in Lean’s kernel and reproduces both figures. Left To Solve checks the submitted files separately.
