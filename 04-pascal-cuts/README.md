# When can a cut balance Pascal’s triangle?

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 04 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Two consecutive row numbers can rule out a balanced monotone cut.** More precisely, if row $r$ is full and row $r+1$ is not, neither $r$ nor $r+1$ can be a power of a prime with positive exponent.

This is a partial result on [Mathematics Stack Exchange 4815847](https://math.stackexchange.com/questions/4815847) and [MathOverflow 514243](https://mathoverflow.net/questions/514243). The question asks whether a straight line can divide the interior entries into two groups of equal weight. **The general question remains open here.**

## What the proof counts

Use rows through $N$, remove the outer ones, and give cell $(r,k)$ weight $\binom{r}{k}$ for $1\le k<r$. The target on each side is $2^N-N-1$. A cut is monotone if moving to a larger row and a larger column, allowing equality in either coordinate, keeps excluded cells excluded. Every inequality $ar+bk\le c$ with $a,b\ge 0$ defines such an included region.

Fix an integer $0<q<N$. If the included cells all have $k<q$, and those on the bottom row also have $k<N-q$, the included weight falls short of half by **at least $q$**. This bound holds even without monotonicity. For $N=2q$ the vertical cut $k<q$ attains it.

![A cut at column five through row ten keeps 1008 of the 2026 units of weight, five short of half.](figures/sharp-cut.svg)

[Read the argument](Proof.md) · [See the Lean theorems](Boundary.lean) · [Check attribution](ATTRIBUTION.md)

## Which boundaries survive?

For $N=18$, the only possible last full row left by the prime-power test is $14$. A separate search checks all 2,380 monotone cuts with that boundary. The closest misses half by one.

![Number of nonempty proper monotone cuts by last full row. Only row 14 survives the prime-power test.](figures/boundary-counts.svg)

The finite calculation covers all 262,142 monotone subsets for $2\le N\le18$, including the two trivial subsets for each $N$. It found zero balanced cuts. The [counts and minimum gaps](figures/boundaries.csv) and [780 checks of the bound](figures/corners.csv) are reproducible Python experiments. The Lean proof works for arbitrary $N$ under its stated hypotheses.

## Reproduce the checks

From the collection root, run `cd 04-pascal-cuts` once before using the commands below.

Use [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. The project pins Lean 4.33.1 and a Mathlib revision. From this directory run

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Grid.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

The [workflow](../.github/workflows/verify.yml) compiles three modules, checks the axioms of 22 declarations, runs the Lean kernel checker on each module and regenerates the figures. [Local audit](verification/lean.txt) · [File checksums](SHA256SUMS)

## Scope and credit

[PR #267875](https://github.com/lefttosolve2/open-math-agents/pull/267875) covers the crossing step of a reduction. This chapter also gives a sharp example and combines the bound with the prior modular argument for monotone cuts. The PR link records the submission status.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), assisted by OpenAI Codex (GPT-6). Based on work by @mgv27, @cj-55m and @Oceanswave. See [sources and changes](ATTRIBUTION.md), [Apache 2.0](LICENSE) and [NOTICE](NOTICE). No claim of priority or independent human review.
