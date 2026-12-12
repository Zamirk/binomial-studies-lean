# Sources and scope

The question appears on [Mathematics Stack Exchange](https://math.stackexchange.com/questions/4815847) and [MathOverflow](https://mathoverflow.net/questions/514243). The exposition and figures here are original to this project. The row index is the top argument of the binomial coefficient.

## Upstream Lean code

[Grid.lean](Grid.lean) preserves selected Apache 2.0 declarations from [Left To Solve](https://lefttosolve.com/p/mse-4815847), pinned to revision [bf4909f](https://github.com/lefttosolve2/open-math-agents/tree/bf4909f89c86a69c17f4ce4dfea5de49082f7016). File headers identify the excerpts. The imports are narrower and unrelated declarations are omitted.

| Contributor | Material used |
|---|---|
| [@mgv27](https://github.com/mgv27) | [Grid definition and original formal statement](https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/statements/mse-4815847.lean) |
| [@cj-55m](https://github.com/cj-55m) | [Row and column sums and the required half](https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/reductions/mse-4815847.R2.lean) |
| [@Oceanswave](https://github.com/Oceanswave) | [Column formula, prime-power obstruction and the H2 statement](https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/reductions/mse-4815847.R2.H1.R2.lean) |

See also [PR #176271](https://github.com/lefttosolve2/open-math-agents/pull/176271) by @thesky1231 for related work on the prime-power case.

## This project

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) used OpenAI Codex (GPT-6) for the mathematical arguments, Lean development, tests, figures and documentation. [Deficit.lean](Deficit.lean) proves [step H2](https://lefttosolve.com/p/mse-4815847.R2.H1.R2.H2) using a counting bound. [Boundary.lean](Boundary.lean) proves the bound for subsets, its sharpness and the adjacent-row test using the upstream modular lemmas.

The [submission](https://github.com/lefttosolve2/open-math-agents/pull/267875) contains the step proof. The broader results are recorded here. Automated verification checks the formal statements. It does not establish historical priority, human peer review or platform credit.

The Lean code, scripts, figures and notes are distributed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for upstream credits and the licensing of other material at the source.
