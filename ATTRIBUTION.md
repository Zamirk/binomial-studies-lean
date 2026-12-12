# Sources and scope

Bruce Levin asked the [original question](https://mathoverflow.net/questions/490637/a-combinatorial-inequality) on MathOverflow and later [reported his solution](https://mathoverflow.net/a/513210). His paper [On Two Combinatorial Inequalities That Explain the Blimpy Shape of Heady-S and Taily-S Bit Strings](https://arxiv.org/abs/2607.07837) gives the two auxiliary sums in equations (2.3) and (2.4). See Theorem 3.1 and Remark 3.1 for the inequality and its equality case. See also the [journal article](https://doi.org/10.1080/07474946.2026.2704493).

The sequence $A_n$ appears as [OEIS A217615](https://oeis.org/A217615). Darij Grinberg recorded the binomial sum there in October 2019. Terms with $3k>n$ vanish, so the two upper limits give the same sum. As a separate check, the recurrence reproduced [G. C. Greubel’s table](https://oeis.org/A217615/b217615.txt) for indices 0 through 1000. The Lean proof derives the recurrence directly and uses no tabulated values as assumptions.

## Lean statement

[Levin/Main.lean](Levin/Main.lean) adapts the weight and expectation from [the finite statement by @zarnab222-dev](https://github.com/lefttosolve2/open-math-agents/blob/7b55b2c2b5b274c299c86dd1d67f404f76a90029/statements/mo-490637.lean). Changes include the imports, names, namespace and quantification over all integers from 7 onward. The original statement covers 7 through 150. The adapted material is subject to the Apache License 2.0. See the upstream [license](third_party/left-to-solve/LICENSE) and [notice](third_party/left-to-solve/NOTICE).

## Authorship and verification

Samir Kahvedzic directed this project. OpenAI Codex developed the recurrence argument, wrote the Lean proof, generated the checks and documentation, and performed additional AI-assisted reviews. Lean checks the formal statements. The interpretation of the problem, written exposition and historical attribution remain open to human review. No priority claim is made for the theorem, proof method or formalization.
