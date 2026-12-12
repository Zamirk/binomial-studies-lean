# How to force many carries at once

Fix $p>q>1$ and $m>0$ with $\gcd(pq,m)=1$. We seek a progression of exponents for which $m$ divides the binomial coefficient.

## 1. Make both bases close to one

Set $T=\varphi(m^2)$, $x=p^T$ and $y=q^T$. Euler’s theorem gives $x\equiv y\equiv1\pmod{m^2}$. For each prime $r\mid m$ this implies the same congruences modulo $r^2$. The extra power ensures the argument also works at $r=2$.

Write $s=v_r(x-1)$ and $t=v_r(y-1)$. For any two of $x,y,1$, in decreasing order $u>v$, [lifting the exponent](Lifting.lean) gives

$$
v_r(u^i-v^i)=v_r(u-v)+v_r(i)
$$

for $i>0$. In particular, if $r\nmid i$, the three powers remain distinct modulo any $r^k>x$.

## 2. Choose one residue at the top level

Take $h=v_r(m)$, $K=\lfloor\log_r x\rfloor+1$ and $L=K+h$. The powers of $x$ modulo $r^L$ exhaust all the residues congruent to $1$ modulo $r^s$. Indeed, the exact period is $r^{L-s}$ by lifting the exponent. That equals the number of admissible residues. [Residues.lean](Residues.lean) proves this by a finite injection. The same argument applies to $y$ with depth $t$.

We want $x^i\bmod r^k<y^i\bmod r^k$ for every $K\le k<L$. [Blocks.lean](Blocks.lean) separates two cases.

- **If $s\le t$**, choose $x^i\equiv1+r^s\pmod{r^L}$. This forces $r\nmid i$. The residue of $x^i$ stays $1+r^s$ at each selected level since $1+r^s\le x<r^k$. The residue of $y^i$ is $1$ modulo $r^s$. It cannot be $1$ or $1+r^s$, by the distinctness above. It must be larger.
- **If $t<s$**, choose $y^i\equiv1-r^t\pmod{r^L}$. At level $k$ the residue is $r^k-r^t+1$. The residue of $x^i$ is $1$ modulo $r^{t+1}$, so it is at most $r^k-r^{t+1}+1$. This is strictly smaller.

## 3. Count the forced carries

When the lower entry has the larger residue modulo $r^k$, subtraction of the lower entry from the upper needs a borrow across that level. By Kummer’s theorem, every such borrow contributes a factor $r$ to the binomial coefficient.

There are $h$ levels from $K$ through $L-1$. [PrimePowers.lean](PrimePowers.lean) proves

$$
r^h\mid\binom{x^i}{y^i}.
$$

Every multiplier congruent to $i$ modulo $r^L$ works as well. This follows by lifting the exponent for each base.

## 4. Use one multiplier for every prime

For each $r\mid m$ we have specified a class of multipliers modulo a power of $r$. These moduli are pairwise coprime. The Chinese remainder theorem yields a common solution $z$ modulo their product $P$. Set

$$
a=T(z+P),\qquad d=TP.
$$

Both are positive. At exponent $a+dj$ each prime supplies all the factors required by $m$. This is [the progression theorem](Progressions.lean). The empty product is $1$, so $m=1$ also works.

The construction guarantees a progression. Its period can be much larger than necessary. [Example.lean](Example.lean) uses a direct periodicity check to obtain a short progression for $m=72$.
