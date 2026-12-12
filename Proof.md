# Why a finite recurrence is enough

[Question and graph](README.md) · [Lean sources](Levin/) · [Attribution](ATTRIBUTION.md)

Write $W_m=\sum_{k=1}^m\binom{2k-1}{k}$, where $m=\lfloor n/3\rfloor$. For $n\ge7$ this is positive. Let $L_n$ and $R_n$ denote the two expectations in the question, including the factor of two on the left.

## 1. Removing the normalizing constant

Use Levin’s two sums from [equations (2.3) and (2.4)](https://arxiv.org/pdf/2607.07837#page=7). For $0\le 3k\le n$, put

$$
t_{n,k}=\binom{2k}{k}\binom{n-2k}{k},\quad
A_n=\sum_{k=0}^{\lfloor n/3\rfloor} t_{n,k},\quad
B_n=\sum_{k=0}^{\lfloor n/3\rfloor} k\,t_{n,k}.
$$

Set $t_{n,k}=0$ beyond the indicated range. The zero-index term of $A_n$ is one. For $k>0$, the central binomial coefficient is twice the weight in the question. Thus

$$
2 W_m(L_n-R_n)=2A_{n-1}-A_n-1.
$$

This also holds when $n$ is divisible by three. The extra term at $k=n/3$ on the left has binomial coefficient zero. See [A_eq](Levin/Main.lean).

## 2. Two identities and one elimination

At each $k$ the identity $(s-k)\binom{s}{k}=s\binom{s-1}{k}$ relates adjacent rows of the array. Pascal’s identity relates an adjacent pair to the preceding column. Summing the resulting equalities gives

$$
(n+1)(A_{n+1}-A_n)=3B_{n+1}-2B_n,
\qquad B_{n+3}-B_{n+2}=4B_n+2A_n.
$$

For the second identity, subtract the binomials at column $k+1$ before summing. The surviving factor simplifies because $(k+1)\binom{2k+2}{k+1}=(4k+2)\binom{2k}{k}$. [Recurrence.lean](Levin/Recurrence.lean) checks both identities including the cutoff terms.

Subtract the first identity at consecutive indices and use the second one to eliminate the differences of $B$. For $n\ge0$ this yields

$$
(n+4)A_{n+4}=(2n+7)A_{n+3}-(n+3)A_{n+2}
+(4n+10)A_{n+1}-(4n+8)A_n.
$$

## 3. Removing the negative coefficient

Let $D_n=2A_n-A_{n+1}$ and $c_n=D_{n+1}-D_n$. We need $D_{n-1}\ge1$ at the index in the original problem. The recurrence for $A$ implies

$$
(n+5)c_{n+3}=(n+2)c_{n+2}-2c_{n+1}+(4n+10)c_n+2D_n.
$$

To eliminate the negative term, take this equation at $n+1$ and substitute for $c_{n+3}$ from the displayed equation. The result is

$$
\begin{aligned}
(n+6)(n+5)c_{n+4}
&=(n-1)(n+4)c_{n+2}+4(n+4)^2c_{n+1}\\
&\quad+(n+3)(4n+10)c_n\\
&\quad+2(n+3)D_n+2(n+5)D_{n+1}.
\end{aligned}
$$

Every coefficient on the right is nonnegative for $n\ge1$. The last two are strictly positive. [Positivity.lean](Levin/Positivity.lean) starts the induction with these exact values.

| Index | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|
| $D_n$ | 29 | 113 | 191 | 241 |
| $c_n$ | 84 | 78 | 50 | 322 |

If four consecutive indices from $n$ through $n+3$ have $D>1$ and $c>0$, the identity gives $c_{n+4}>0$ and the definition gives $D_{n+4}=D_{n+3}+c_{n+3}>1$. Induction now covers every index from 12 on.

Finally $D_6,\ldots,D_{11}$ equal $1,9,3,3,29,31$. Translating back by one index proves [equality at 7 and strict inequality for all larger integers](Levin/Main.lean).
