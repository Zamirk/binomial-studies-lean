# Prior work and scope

## Mathematical sources

- [John C, MathOverflow 510730](https://mathoverflow.net/questions/510730), defines the sum and asks about its valuation. The [answer](https://mathoverflow.net/a/511184) develops the known lower bound. We use the sign convention in that question.
- [Zhi-Wei Sun and Daqing Wan, *On Fleck quotients*, Theorem 1.1](https://arxiv.org/pdf/math/0603462#page=2), gives the unweighted periodic congruence by grouping the difference sum by residue class. The proof here derives the needed case using finite differences. A separate estimate controls the effect of multiplying by the signed factorial quotient.
- The [Mathlib forward difference library](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Group/ForwardDiff.lean) supplies the expansion and shift formulas. We also use Mathlib's Wilson theorem.

## Lean sources

[The upstream definition and statement](https://github.com/lefttosolve2/open-math-agents/blob/0df18805cd256be8e0ad5156fa6604eafaf8507f/statements/mo-510730.lean) are by @JeremyDevs. The definition appears verbatim in [Bound.lean](Bound.lean). The theorem is stated directly in that module with qualified names. The project imports only the required Mathlib modules.

@Solfanbtc supplied the [first Left To Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/54545). The [earlier code](https://github.com/lefttosolve2/open-math-agents/blob/0df18805cd256be8e0ad5156fa6604eafaf8507f/proofs/mo-510730.lean) uses differences of step size p. We retain the factorial block decomposition and the interpretation as a finite difference. The replacement separates a smooth signed weight and a periodic factor. A divisibility version of the product rule avoids explicit coefficients.

[PR #267726](https://github.com/lefttosolve2/open-math-agents/pull/267726) proposes only the shorter proof of the existing bound. The [platform counter](https://github.com/lefttosolve2/open-math-agents/blob/0df18805cd256be8e0ad5156fa6604eafaf8507f/tools/prooflen.py) measures 7,497 characters in the proposed file and 30,226 in the earlier file, excluding whitespace and comments. The standalone version here generalizes the weight removal step to arbitrary integer sequences of period p. [Sharp.lean](Sharp.lean) proves the resulting congruence and exact valuation along the specified progression.

## Disclosure

Samir Kahvedzic directed this project. OpenAI Codex wrote the proofs, experiments, figures and exposition. A separate AI review checked the signs, statement alignment and numerical results. The cited works establish important parts of the argument. We found no statement of this precise weighted equality in those sources. This search does not establish priority. No human peer review or platform award is claimed.

The source code and original documentation use [Apache 2.0](LICENSE). The [upstream notice](NOTICE) is included.
