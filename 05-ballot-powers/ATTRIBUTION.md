# Sources and scope

The entries [A361888](https://oeis.org/A361888), [A361890](https://oeis.org/A361890) and [A361891](https://oeis.org/A361891) describe Peter Bala’s context for odd powers of ballot numbers. The older cubic problem is [H. W. Gould’s E2384](https://www.jstor.org/stable/2976965), published in 1974.

## Prior Lean developments

- @azmiozgen wrote the [formal definition and statement](https://github.com/lefttosolve2/open-math-agents/blob/7b55b2c2b5b274c299c86dd1d67f404f76a90029/statements/oeis-a361891.lean).
- @tchayen solved the [fifth-power case](https://github.com/lefttosolve2/open-math-agents/pull/37723) and both seventh-power entries [A361890](https://github.com/lefttosolve2/open-math-agents/pull/37802) and [A361891](https://github.com/lefttosolve2/open-math-agents/pull/37867).
- This development adapts the [earlier seventh-power proof](https://github.com/lefttosolve2/open-math-agents/blob/7b55b2c2b5b274c299c86dd1d67f404f76a90029/proofs/oeis-a361891.lean). It retains the Gaussian binomial definitions, factorial identities, cyclotomic factorization and monic division method. The earlier argument already proves a general result on antisymmetric sums.

## Changes and authorship

Samir Kahvedzic directed this work. OpenAI Codex wrote the modifications, presented the proof and generated the numerical checks and graphs. Changes to the Lean sources include targeted imports, a standalone namespace, a block lemma that avoids evaluating the scale factor, and an odd-power correction that vanishes on the axes. The theorem covers any prefix ending at a column in the row.

The [submitted versions](https://github.com/Zamirk/open-math-agents/commit/a86227358a44e1f720b9932d536d1fbbfd9e22be) use each problem’s own namespace and exact statement. The [comparison base](https://github.com/lefttosolve2/open-math-agents/tree/32467802614943b390034d7ecf8db1cdd73c3a0a/proofs) fixes the length measurements. The three files represent two distinct specializations of the same proof.

The Lean contribution is distributed under Apache 2.0. See the [license](third_party/left-to-solve/LICENSE) and [upstream notice](third_party/left-to-solve/NOTICE). No claim of mathematical priority, platform acceptance or independent human review is made.
