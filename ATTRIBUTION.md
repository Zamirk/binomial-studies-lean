# Sources and scope

## Mathematical background

- [MathOverflow 283944](https://mathoverflow.net/questions/283944) asks for one positive exponent when the divisor is a prime larger than both bases.
- [Zhoraster’s 2017 answer](https://math.stackexchange.com/a/2481429) gives an earlier argument via orders and modular comparisons. The prime case was already settled.
- [Holdum, Klausen and Rasmussen, *Powers in prime bases and a problem on central binomial coefficients*](https://arxiv.org/abs/2601.09510) study digit patterns of powers and density for the distinct family $\binom{2^{k+1}}{2^k}$.
- Mathlib supplies Kummer’s theorem in [Nat.factorization_choose](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean), [lifting the exponent](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Multiplicity.lean) and the [Chinese remainder theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/ChineseRemainder.lean).

## Code provenance

The [Left To Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/f9de55f2e1e498c534e04ef64180a031a585d872/statements/mo-283944.lean) credits @max-otc. The Lean history includes [@Solfanbtc](https://github.com/lefttosolve2/open-math-agents/pull/62009), [@Carson1903](https://github.com/lefttosolve2/open-math-agents/pull/172213) and [@Moriae1337](https://github.com/lefttosolve2/open-math-agents/pull/261806).

[Lifting.lean](Lifting.lean), [Residues.lean](Residues.lean) and [PrimePowers.lean](PrimePowers.lean) adapt parts of [@Moriae1337’s proof](https://github.com/lefttosolve2/open-math-agents/blob/549593d990c668fdb8c97514b9b5221a9f43c7ea/proofs/mo-283944.lean) under Apache 2.0. In particular, the injection of exponent classes into residue classes and the lower endpoint construction have that source. This version allows arbitrary prescribed residues, includes the prime two and counts a whole interval of carries. [Blocks.lean](Blocks.lean) uses two endpoints. [Progressions.lean](Progressions.lean) combines the resulting congruences for all prime factors. [Example.lean](Example.lean) gives a separate, smaller certificate for the plotted example. See [NOTICE](NOTICE) for upstream notices.

The [shorter proof submission](https://github.com/lefttosolve2/open-math-agents/pull/268341) concerns the original prime case only. The progression theorem in this repository is separate. Neither an award nor priority for the stronger statement is implied.

## AI disclosure

Samir Kahvedzic directed this project. OpenAI Codex (GPT-6) developed the argument, adapted the Lean proofs, wrote the explanations, generated the plots and ran verification. A separate Codex agent reviewed the argument. Machine checking establishes the stated Lean propositions. Historical priority and peer review are separate questions.
