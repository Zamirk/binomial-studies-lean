# Why two neighboring rows matter

## 1. Count the largest possible included weight

The interior of row $i\ge1$ weighs $2^i-2$. Summing through row $N$ gives $2^{N+1}-2N-2$. Write $H=2^N-N-1$ for half.

Suppose every included cell has $k<q$ and every included cell on the last row also has $k<N-q$, where $0<q<N$. For the unrestricted subset bound, extend the excluded set to include all points outside the triangle. This gives the global hypotheses of `mass_deficit` without changing the weight. Above the last row the hockey-stick identity bounds the contribution from column $k$ by

$$
\sum_{i=k+1}^{N-1}\binom{i}{k}=\binom{N}{k+1}-1.
$$

The missing one is the endpoint at $i=k$. Thus the included weight $W$ satisfies

$$
W\le\sum_{k=1}^{q-1}\left(\binom{N}{k+1}-1\right)
+\sum_{k=1}^{N-q-1}\binom{N}{k}.
$$

The last sum may overcount when $N-q>q$. Reflect it using $k\mapsto N-k$. The two binomial sums now cover exactly positions $2$ through $N-1$ in row $N$. The omitted positions $0,1,N$ weigh $N+2$. Subtract the $q-1$ missing endpoints to obtain $W\le H-q$.

At $N=2q$, including precisely $k<q$ makes every inequality an equality. For $N=10$ and $q=5$ the weight is $623+385=1008$, against $H=1013$.

**Lean.** [Deficit.lean](Deficit.lean) proves the bound for column heights and specializes it to the rational line in the Left To Solve step. [Boundary.lean](Boundary.lean) gives the subset version and the equality case.

## 2. Apply the prime-power obstruction

Suppose exclusion is upward closed in both coordinates. Write $q=p^e\le N$ with $p$ prime and $e>0$. Assume $(q-1,q-2)$ is included and $(q+1,q)$ is excluded. We use a predicate on the entire nonnegative grid, even when a test point lies outside the triangle. Only interior cells contribute weight. For a monotone cut specified just on the triangle, take the upward closure of its excluded cells in the whole grid. This preserves membership on the triangle.

All rows before $q$ are full. All interior cells at $k\ge q$ are excluded. If $q<N$ and $(N,N-q)$ is excluded, the preceding bound rules out balance.

In the remaining case consider row $q+j$ for $0\le j\le N-q$. Modulo $p$,

$$
(1+x)^{q+j}\equiv(1+x^q)(1+x)^j.
$$

The unshifted copy contributes nothing to the excluded weight. Indeed $1\le k\le j$ puts the cell weakly above and to the left of the included bottom test point. If $q=N$ then $j=0$ and this range is empty. The shifted copy contributes $2^j-1$ because all its cells are excluded except that the final endpoint is absent from the grid.

Consequently the excluded weight is congruent to

$$
\sum_{j=0}^{N-q}(2^j-1)=2^{N-q+1}-(N-q)-2
\equiv 2^N-N-2=H-1\pmod p.
$$

Here $2^q\equiv 2$ and $q\equiv0$ modulo $p$. No division by 2 is needed, so this also works for $p=2$. Equal weights would force the excluded weight to be $H$.

**Lean.** The modular argument is due to @Oceanswave. [Grid.lean](Grid.lean) contains the relevant upstream lemmas. The theorem `prime_boundary` in [Boundary.lean](Boundary.lean) combines the two arguments.

## 3. Use the last full row

If $2\le r<N$ is the last full row, then $(r,r-1)$ is included and $(r+1,r)$ is excluded. Upward closure gives the two test points in section 2 for either $q=r$ or $q=r+1$. Thus neither can be a prime power. This leaves pairs such as $14,15$ undecided. A line with coefficients of opposite signs need not give a monotone cut in these coordinates.

## 4. Reproduce the finite search

For each last full row $r$, record the included widths of rows $r+1$ through $N$. They form a weakly decreasing sequence with values from $0$ to $r-1$. Conversely, any such sequence gives a monotone cut. There are $\binom{N-1}{r-1}$ choices. The conventions $r=1$ and $r=N$ give the empty and full sets.

[experiment.py](experiment.py) enumerates these sequences, checks the counts and sums the prefix weights using exact integers. Each $N$ gives $2^{N-1}$ subsets. The enumeration provides a check on examples and does not settle the unbounded question.
