# Sources and scope

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed this Lean formalization with OpenAI Codex (GPT-6). Codex assisted with proof search, implementation, review, writing and figures. The verification is mechanical. No human peer review or priority claim is implied.

## Source statements

[Erdős problem 396](https://www.erdosproblems.com/396) and its [discussion](https://www.erdosproblems.com/forum/thread/396) give the wider context. These files address two specific hypotheses from [Left To Solve](https://lefttosolve.com/) reductions by @bennybuoy.

| Source | Local theorem | Submission |
|---|---|---|
| [R4 branch, #98962](https://github.com/lefttosolve2/open-math-agents/pull/98962) | [`SquareSlots.existsCover`](Slots.lean) | [#268996](https://github.com/lefttosolve2/open-math-agents/pull/268996) |
| [R11 branch, #104467](https://github.com/lefttosolve2/open-math-agents/pull/104467) | [`SquareDigits.zeroDensity`](Windows.lean) | [#269175](https://github.com/lefttosolve2/open-math-agents/pull/269175) |

The standalone files state the propositions explicitly, use targeted Mathlib imports and share a single copy of the decoder. [Digits.lean](Digits.lean) includes the general fixed-prime estimates. The submissions are evidence of filing only. The repository badge reports the independent build here.

## Related proofs

- [@kumagi's R12](https://github.com/lefttosolve2/open-math-agents/blob/006f4a3a74a09862435b22fa247b13506d9ae9dc/reductions/Erdos396.erdos_396.R12.lean#L41-L83), crediting @physbuzz, gives a backward-window estimate by telescoping. The integer encoding here keeps the square-root correction and accepts every integer base $q>K$.
- [@futurum-dev, #90260](https://github.com/lefttosolve2/open-math-agents/pull/90260) treats unshifted density. [@kumagi, #81001](https://github.com/lefttosolve2/open-math-agents/pull/81001) gives related fixed-prime arguments and credits upstream work by @physbuzz and @mijuny.
- [@RGerhardt-Pressmind, #91016](https://github.com/lefttosolve2/open-math-agents/pull/91016) gives a quantitative repeated-prime estimate with a cubic exponent. [@Pixelstorm44's digit-moment argument](https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/reductions/Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4.lean#L9-L23) provides a related counting method.
- [@davidiach, #90269](https://github.com/lefttosolve2/open-math-agents/pull/90269) also gives quadratic-exponent estimates in a related setting. Hypotheses, window conventions and first-power tests vary across these branches. We make no claim to the first quadratic estimate.

This proof combines the position bound with a prime-dependent choice of digit depth after division by $p^2$. The [proof notes](Proof.md) derive the explicit constants for the stated windows.

## Reuse

The Lean sources and accompanying material are under [Apache 2.0](LICENSE). See the [upstream notice](NOTICE). Lean uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The graph script is independent of the Lean proof and checks its carry calculation against exact binomial coefficients through 1,024.
