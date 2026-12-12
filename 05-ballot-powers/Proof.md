# How reflection proves divisibility

[Theorem and examples](README.md) · [Lean source](Ballot.lean) · [Attribution](ATTRIBUTION.md)

Two facts explain the argument. First, a row of Gaussian binomial coefficients breaks into symmetric blocks at suitable roots of unity. Second, the correction

$$
g(x,y)=(x-y)^p-(x^p-y^p)
$$

changes sign under reflection and vanishes on both axes whenever $p$ is odd. This lets us ignore transitions through zero and cancel everything else in pairs.

## 1. Which factors do we need?

Let $Q(n,k)$ be the Gaussian binomial polynomial in $q$, with $Q(n,0)=1$ and $Q(n,k)=0$ for $k>n$. It satisfies

$$
Q(n+1,k+1)=Q(n,k+1)+q^{n-k}Q(n,k)\qquad(0\le k\le n).
$$

At $q=1$ it gives $\binom nk$. For $m\le n$, its factorization is

$$
Q(n,m)=\prod_{\substack{2\le d\le n \\ n\bmod d<m\bmod d}}\Phi_d(q).
$$

Indeed the $q$-factorial of order $n$ contains $\Phi_d$ with exponent $\lfloor n/d\rfloor$. Subtract the exponents for $m$ and $n-m$. The result is 0 or 1, with 1 exactly when subtracting $m$ from $n$ requires borrowing in the last base-$d$ digit. See `qBinom_eq_prod_cyclotomic`.

We will show that every listed factor divides

$$
F(q)=1+\sum_{k=0}^{m-1}(Q(n,k+1)-Q(n,k))^p .
$$

## 2. What a block looks like

Fix a listed $d$ and a primitive $d$-th root $\zeta$. Write $n=ad+s$ with $0\le s<d$. We have $s<m\bmod d$, so $s\le d-2$. Let $c_k=Q(n,k)(\zeta)$.

For every block number $j$ and $0\le i<d$, the lemma `block` proves

$$
c_{dj+i}=Q(ad,dj)(\zeta)\,Q(s,i)(\zeta).
$$

For $s=0$ the terms with $i>0$ vanish by the factorization or by being outside their row. To pass to the next row, apply the recurrence. The factor $\zeta^{d(a-j)}$ equals one for $j\le a$, so the low indices follow the same recurrence as row $s$. At $i=0$ the preceding block ends in zero. For $j>a$ the entire block vanishes.

The scalar $Q(ad,dj)(\zeta)$ is irrelevant. Each block starts with $s+1$ symmetric entries and ends in zeros. The final partial block includes the symmetric part and at least one zero, since $m\bmod d>s$.

## 3. A sum that cancels

Telescope the powers of the individual entries to get

$$
F(\zeta)=c_m^p+\sum_{k=0}^{m-1}g(c_{k+1},c_k).
$$

The first term vanishes. Within the symmetric part of a block, reflection reverses each adjacent pair and negates its contribution. Every remaining pair contains zero, including any pair crossing a block boundary. This proves $F(\zeta)=0$. See `ballot_zero`.

## 4. Return to integers

Each $\Phi_d$ is the minimal polynomial of its primitive root over the rationals. Since these polynomials are pairwise coprime, their product $Q(n,m)$ divides $F$ over the rationals. The divisor is monic with integer coefficients, so division has integer quotient. Evaluating at one gives the required integer divisibility.

This final step preserves prime powers even if different cyclotomic factors evaluate to the same prime. See `odd_ballot`. The middle-column theorem `odd_power` follows by telescoping the first powers.
