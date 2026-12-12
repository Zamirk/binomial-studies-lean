# Binomial coefficients and Pascal’s triangle

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

How often does a prime divide a binomial coefficient? How close can a cut of Pascal’s triangle come to splitting its weight in half? These six studies start with the arithmetic of individual entries and end with sums across a row.

## Divisibility and valuations

| Chapter | Result | Lean |
|---|---|---|
| [01 · Carries](01-carries/README.md) | One arithmetic progression of exponents works for every prime power in a prescribed coprime modulus. | [Proof](01-carries/Progressions.lean) |
| [02 · Exact valuations](02-valuations/README.md) | For every odd prime, infinitely many inputs attain the lower bound for a factorial-weighted binomial sum. | [Proof](02-valuations/Sharp.lean) |
| [03 · Square divisors](03-square-divisors/README.md) | An explicit bound shows that windows with a repeated-prime deficit have density zero. The full Erdős problem remains open. | [Proof](03-square-divisors/Windows.lean) |

## Cuts, differences and inequalities

| Chapter | Result | Lean |
|---|---|---|
| [04 · Pascal cuts](04-pascal-cuts/README.md) | A sharp bound on missing weight and a prime-power test restrict the possible balanced cuts. | [Proof](04-pascal-cuts/Boundary.lean) |
| [05 · Ballot powers](05-ballot-powers/README.md) | For every prefix of a row, the last entry divides the sum of any fixed positive odd powers of its consecutive differences. | [Proof](05-ballot-powers/Ballot.lean) |
| [06 · Levin’s inequality](06-levin-inequality/README.md) | A recurrence proves the known weighted inequality from 7 onward, with equality only at 7. | [Proof](06-levin-inequality/Levin/Main.lean) |

**A cut that misses by five.** Through row 10, the interior entries have total weight 2,026. Keeping columns below 5 gives 1,008. The shortfall of five attains the general bound in [chapter 4](04-pascal-cuts/README.md).

![Pascal’s triangle through row ten, with entries to the left of column five highlighted.](04-pascal-cuts/figures/sharp-cut.svg)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All six chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 101 named axiom checks, replays 19 modules through the Lean kernel and regenerates 11 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
