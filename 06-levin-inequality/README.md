# Levin’s weighted binomial inequality

[← Binomial coefficients and Pascal’s triangle](../README.md) · Chapter 06 of 06

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026**

[Formal theorem](Levin/Main.lean) · [Proof guide](Proof.md) · [Verification log](verification/lean.txt) · [Sources and AI disclosure](ATTRIBUTION.md)

**The two sides agree at 7. The left side is strictly larger for every integer from 8 onward.** This project gives a Lean proof of [Bruce Levin’s MathOverflow question](https://mathoverflow.net/questions/490637/a-combinatorial-inequality) using a recurrence and a finite induction argument.

Levin [answered the question](https://mathoverflow.net/a/513210) in July 2026. This is an alternative formal proof of a known result. OpenAI Codex generated the argument, formalization, tests and exposition under Samir Kahvedzic’s direction.

## The question

Pick a positive integer $K$ no larger than $m=\lfloor n/3\rfloor$. Give each possible value $k$ a weight $\binom{2k-1}{k}$ and divide by the sum of those weights to obtain probabilities. For every integer $n\ge 7$, is it true that

$$
2\,\mathbb E\!\left[\binom{n-1-2K}{K}\right]
\ \ge\
\mathbb E\!\left[\binom{n-2K}{K}\right] \,?
$$

At $n=8$, the only possible values of $K$ are 1 and 2, with probabilities $1/4$ and $3/4$. The left side is $2(5/4+9/4)=7$. The right side is $6/4+18/4=6$. The margin is one sixth of the right side.

![The relative margin starts at zero at 7, reaches 16.67% at 8 and fluctuates before declining to 0.335% at 150.](figures/margin.svg)

The graph shows selected values through 150. [Exact calculations](figures/margin.csv) compare two algorithms through 500. The [Lean theorem](Levin/Main.lean) covers every integer $n\ge7$.

## How the proof works

1. **Remove the common denominator.** Add a zero-index term and express the difference using a single sum $A_n$. The inequality is equivalent to $2A_{n-1}-A_n\ge1$.
2. **Find a recurrence.** Pascal’s identity gives two relations for $A_n$ and an auxiliary sum. Eliminating the auxiliary sum yields a recurrence for the difference between the two sides.
3. **Prove the sign.** One coefficient in the recurrence for changes is negative. Substituting the preceding equation gives [a relation with nonnegative coefficients](Levin/Positivity.lean). Four consecutive positive changes start the induction.

[Read the derivation](Proof.md) or inspect the [Lean proof of the recurrence](Levin/Recurrence.lean).

## Reproduce the checks

From the collection root, run `cd 06-levin-inequality` once before using the commands below.

Use Lean 4.33.1 with the [pinned Mathlib revision](lakefile.toml), Bash and Python 3.9 or newer. From this directory with Elan installed, run

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Levin/*.lean | sort -u)
lake env bash verify.sh
python3 check.py
```

The [workflow](../.github/workflows/verify.yml) runs on pushes and pull requests. It compiles the proof in a fresh directory, checks the axiom lists of ten theorems, replays all three proof modules in Lean’s kernel and checks that regenerating the graph and data leaves them unchanged.

The [Left To Solve entry](https://lefttosolve.com/p/mo-490637) asks for a finite range in its Lean statement. This chapter is independent of the platform. No platform credit, priority or independent human review is claimed.
