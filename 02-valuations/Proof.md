# Why the bound is sharp

Fix an odd prime $p$ and put $d=p-1$. We write $\Delta f(x)=f(x+1)-f(x)$. The proof uses integer divisibility throughout.

## 1. Separate the signs

Define

$$
s(x)=(-1)^x\frac{(px)!}{p^x x!},\qquad
g(j)=(-1)^{j+\lfloor(j+1)/p\rfloor}.
$$

The multiples of $p$ in $(px)!$ cancel the denominator exactly. Adding $p$ to $j$ changes the exponent in $g$ by the even number $p+1$. Thus $g$ has period $p$. Expanding the forward difference with $n=m-1$ gives

$$
a_{n+1}=\Delta^n\big(s(j+1)g(j)\big)\big|_{j=0}.
$$

The exponent in the product is $n-j+(j+1)+j+\lfloor(j+1)/p\rfloor$, which equals the exponent in the original problem.

## 2. Control differences of the factorial weight

The exact recurrence is $\Delta s(x)=H(x)s(x)$, where

$$
H(x)=-1-\prod_{r=1}^{p-1}(px+r).
$$

Wilson's theorem gives $p\mid H(x)$. For $i\ge 1$, $\Delta^i H$ is divisible by $p^i$. Indeed, each nonzero difference of an affine factor brings a factor $p$, and its second difference vanishes. Therefore

$$
p^{1+\lfloor(i+1)/d\rfloor}\mid\Delta^i H(x)\qquad(i\ge0).
$$

The one case needing extra care is $p=3$, $i=1$. Here the unsigned block changes by $18(x+1)$, a multiple of 9.

Apply the difference product rule to $\Delta^{n-1}(Hs)$. Each term pairs a difference of $H$ of order $i$ with one of $s$ of order $j$, where $i+1+j=n$. Their evaluation points may differ. The power supplied by $H$ is strictly greater than $(i+1)/d$. When $j>0$, induction supplies a power strictly greater than $j/d$ from $s$. This proves

$$
p^{1+\lfloor n/d\rfloor}\mid \Delta^n s(x)\qquad(n>0).
$$

Also $s(0)=1$ and $p\mid\Delta s(x)$, so $s(x)\equiv1\pmod p$. The same difference estimate now holds for $s(x+1)-1$ at **every** order, including zero.

## 3. Remove the weight

Let $u$ be any integer sequence of period $p$. Since shifting $p$ times is the identity on $u$, expanding $(1+\Delta)^p$ gives, for $r\ge0$,

$$
\Delta^{p+r}u=-\sum_{i=1}^{p-1}\binom pi\Delta^{i+r}u.
$$

All coefficients on the right are divisible by $p$. By induction, $\Delta^j u$ is divisible by $p^\ell$ whenever $j>\ell d$. This yields the exponent $\lfloor(j-1)/d\rfloor$ for $j>0$.

Apply the product rule to $(s(x+1)-1)u(x)$. For a term of orders $i+j=n$ with $j>0$, the combined exponent is at least

$$
1+\lfloor i/d\rfloor+\lfloor(j-1)/d\rfloor\ \ge\ \lfloor n/d\rfloor.
$$

For $j=0$ the weight alone suffices. Consequently

$$
\Delta^n\big(s(x+1)u(x)\big)\equiv\Delta^n u(x)\pmod {p^{\lfloor n/d\rfloor}}.
$$

Setting $u=g$ already proves the known bound. At $n=kd$, the congruence preserves one more digit than the bound requires.

## 4. Evaluate the surviving digit

Write $S=\sum_{j=0}^{p-1}u(j)$. At order $d$, apply the shift formula to the partial sums $F(x)=\sum_{j<x}u(j)$. Since $\Delta F=u$, reducing $F(p)-F(0)$ modulo $p$ leaves only $\Delta^{p-1}u(0)$. Thus $\Delta^d u(0)\equiv S\pmod p$.

For $k\ge1$, take $r=kd-1$ in the recurrence above. The $i=1$ contribution is $-p\Delta^{kd}u$. Every $i\ge2$ gives a difference of order greater than $kd$ and a coefficient divisible by $p$, so these terms vanish modulo $p^{k+1}$. Iterating proves the weighted formula

$$
\Delta^{kd}\big(s(x+1)u(x)\big)\big|_{x=0}
\equiv (-p)^{k-1} S\pmod{p^k}.
$$

For $u=g$, the first $p-1$ signs cancel in pairs and the last sign is $-1$. Hence $S=-1$, which gives the [exact valuation](Sharp.lean#L106). For a different period with $p\mid S$, the same argument guarantees at least one additional power of $p$.

The unweighted congruence is a special case of the theory of [Fleck quotients](https://arxiv.org/abs/math/0603462). This proof derives it directly.
