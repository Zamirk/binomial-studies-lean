# Binomial coefficients and Pascal’s triangle

[![Lean verification](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/binomial-studies-lean/actions/workflows/verify.yml)

**Samir Kahvedzic** · AI-assisted research with OpenAI Codex

<a name="overview"></a>

[Research notes](RESEARCH.md) · [Illustrated PDF](Binomial-studies.pdf) · [All 11 figures](#figures) · [Verification](#reproduce-the-results) · [Sources](ATTRIBUTION.md)

How often does a prime divide a binomial coefficient? How close can a cut of Pascal’s triangle come to splitting its weight in half? These six studies start with the arithmetic of individual entries and end with sums across a row.

## Divisibility and valuations

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [01 · Carries](01-carries/README.md) | One arithmetic progression of exponents works for every prime power in a prescribed coprime modulus. | [View](#01-carries) | [Proof](01-carries/Progressions.lean) |
| [02 · Exact valuations](02-valuations/README.md) | For every odd prime, infinitely many inputs attain the lower bound for a factorial-weighted binomial sum. | [View](#02-valuations) | [Proof](02-valuations/Sharp.lean) |
| [03 · Square divisors](03-square-divisors/README.md) | An explicit bound shows that windows with a repeated-prime deficit have density zero. The full Erdős problem remains open. | [View](#03-square-divisors) | [Proof](03-square-divisors/Windows.lean) |

## Cuts, differences and inequalities

| Chapter | Result | Figures | Lean |
|---|---|---|---|
| [04 · Pascal cuts](04-pascal-cuts/README.md) | A sharp bound on missing weight and a prime-power test restrict the possible balanced cuts. | [View](#04-pascal-cuts) | [Proof](04-pascal-cuts/Boundary.lean) |
| [05 · Ballot powers](05-ballot-powers/README.md) | For every prefix of a row, the last entry divides the sum of any fixed positive odd powers of its consecutive differences. | [View](#05-ballot-powers) | [Proof](05-ballot-powers/Ballot.lean) |
| [06 · Levin’s inequality](06-levin-inequality/README.md) | A recurrence proves the known weighted inequality from 7 onward, with equality only at 7. | [View](#06-levin-inequality) | [Proof](06-levin-inequality/Levin/Main.lean) |

## Figures

Select a figure to enlarge it. The [research notes](RESEARCH.md) give the derivations and explain which conclusions depend on a finite search.

<a name="01-carries"></a>

### 01 · Carries and divisibility

**Can one progression supply all the prime factors we need?** Take integers p > q > 1 and a positive modulus m coprime to both. On some infinite arithmetic progression of positive exponents n, m divides the binomial coefficient with top entry pⁿ and lower entry qⁿ.

[![The ordered pairs of remainders for 343 and 125 are (7,13), (23,29), (23,61), (1,2) and (1,8).](01-carries/figures/five-carries.svg)](01-carries/figures/five-carries.svg)

For 343 choose 125, three binary borrows and two ternary borrows already suffice to certify divisibility by 8 × 9 = 72.

[![The exponent of 72 in the binomial coefficient for n from 1 to 144. Only n equal to 1 and 2 have exponent zero.](01-carries/figures/powers-of-72.svg)](01-carries/figures/powers-of-72.svg)

Every exponent 3 + 24j with j ≥ 0 works. The other successes in the first 144 exponents lie outside this particular guarantee.

[Read the argument](RESEARCH.md#01-carries) · [Lean proof](01-carries/Progressions.lean) · [Chapter files](01-carries) · [Back to top](#overview)

<a name="02-valuations"></a>

### 02 · Exact valuations

**When is the lower bound on a sum exact?** For every odd prime p and integer k ≥ 1, the signed factorial-weighted sum at index 1 + k(p − 1) has exactly k − 1 factors of p. These indices attain John C’s lower bound infinitely often.

[![The valuation at 3 and the lower bound up to m equals 41. Every odd index after 1 lies on the bound. At m equals 28, the exponent exceeds it by seven.](02-valuations/figures/staircase.svg)](02-valuations/figures/staircase.svg)

For p = 3, equality holds at every odd index from 3 onward. Each step to the next odd index adds one factor of 3.

[![Nine rows of valuations. Large teal circles show equality at the indices covered by the theorem. Small dots indicate additional equalities and orange diamonds show strict inequality.](02-valuations/figures/progressions.svg)](02-valuations/figures/progressions.svg)

The highlighted positions are p − 1 places apart. Other indices can also attain the bound. For p = 5, index 13 gives divisibility by 25 but not 125.

[Read the argument](RESEARCH.md#02-valuations) · [Lean proof](02-valuations/Sharp.lean) · [Chapter files](02-valuations) · [Back to top](#overview)

<a name="03-square-divisors"></a>

### 03 · Square divisors

**How common are failures caused by a repeated prime?** Call it a deficit when a prime occurs at least twice in n but fewer times in the central binomial coefficient than in n. For any fixed window length, the fraction of windows containing a deficit tends to zero.

[![The observed proportion falls from 25% to 5.65% for one term and from 84.38% to 25.48% for five terms as the number of starts grows from 64 to 1,048,576.](03-square-divisors/figures/frequency.svg)](03-square-divisors/figures/frequency.svg)

At n = 9, the central coefficient is 48,620 and lacks both factors of 3. Checking five consecutive integers gives more chances to find a deficit.

[![For N of 120, each representation has a different position. Position 22 decodes to base 6 and multiplier 2, yielding 72.](03-square-divisors/figures/positions.svg)](03-square-divisors/figures/positions.svg)

For N = 120, each representation q²k ≤ 120 with positive k and q > 4 occupies its own slot. The slot determines both q and k.

[Read the argument](RESEARCH.md#03-square-divisors) · [Lean proof](03-square-divisors/Windows.lean) · [Chapter files](03-square-divisors) · [Back to top](#overview)

<a name="04-pascal-cuts"></a>

### 04 · Cuts of Pascal’s triangle

**Which monotone cuts can still split the weight equally?** In a balanced monotone cut of the interior entries, neither the last full row nor its successor can have a prime-power index. A separate bound controls the missing weight near a corner.

[![A cut at column five through row ten keeps 1008 of the 2026 units of weight, five short of half.](04-pascal-cuts/figures/sharp-cut.svg)](04-pascal-cuts/figures/sharp-cut.svg)

Through row 10 the interior weighs 2,026. Columns 1 to 4 weigh 1,008, exactly five short of half. This attains the bound.

[![Number of nonempty proper monotone cuts by last full row. Only row 14 survives the prime-power test.](04-pascal-cuts/figures/boundary-counts.svg)](04-pascal-cuts/figures/boundary-counts.svg)

At row 18 the test leaves 2,380 of 131,070 nontrivial cuts. All have last full row 14. A separate search finds a minimum gap of one.

[Read the argument](RESEARCH.md#04-pascal-cuts) · [Lean proof](04-pascal-cuts/Boundary.lean) · [Chapter files](04-pascal-cuts) · [Back to top](#overview)

<a name="05-ballot-powers"></a>

### 05 · Odd powers of ballot numbers

**How far along a row does the divisibility persist?** Stop anywhere in a row of Pascal’s triangle. Take consecutive differences starting from zero. The last entry divides the sum of the differences raised to any fixed positive odd power.

[![In row 17, the differences of the residues modulo 7 occur in opposite pairs within each block.](05-ballot-powers/figures/reflection.svg)](05-ballot-powers/figures/reflection.svg)

Reflection cancels odd powers in pairs. Even powers can fail. The row beginning 1, 3 gives differences 1 and 2, whose squares sum to 5.

[![Logarithmic graph of the quotients for powers 3, 5 and 7 through row 100.](05-ballot-powers/figures/growth.svg)](05-ballot-powers/figures/growth.svg)

At the middle of a row the quotients can grow rapidly. The vertical scale is logarithmic. The divisibility proof covers every stopping point.

[Read the argument](RESEARCH.md#05-ballot-powers) · [Lean proof](05-ballot-powers/Ballot.lean) · [Chapter files](05-ballot-powers) · [Back to top](#overview)

<a name="06-levin-inequality"></a>

### 06 · Levin’s weighted inequality

**When does Levin’s inequality become an equality?** Bruce Levin proved this inequality. The Lean proof here gives a recurrence argument for all integers n ≥ 7. Equality holds at 7 alone.

[![The relative margin starts at zero at 7, reaches 16.67% at 8 and fluctuates before declining to 0.335% at 150.](06-levin-inequality/figures/margin.svg)](06-levin-inequality/figures/margin.svg)

At n = 8, the left side is 7 and the right side is 6. The relative margin is one sixth. The two panels use different scales.

[Read the argument](RESEARCH.md#06-levin-inequality) · [Lean proof](06-levin-inequality/Levin/Main.lean) · [Chapter files](06-levin-inequality) · [Back to top](#overview)

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. Run these commands from the repository root.

```sh
bash prepare.sh
lake env bash verify.sh
bash reproduce.sh
```

All six chapters use Lean 4.33.1 and the same [Mathlib revision](lakefile.toml). Each chapter has its own build directory so that identically named declarations stay separate. The [workflow](.github/workflows/verify.yml) runs 101 named axiom checks, replays 19 modules through the Lean kernel and regenerates 11 figures. The numerical experiments supplement the formal proofs.

To check just one result, open its chapter and follow the instructions there. [Sources and authorship](ATTRIBUTION.md) records earlier work, reuse terms and the original commits.
