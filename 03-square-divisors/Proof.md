# From integer positions to a uniform density estimate

## 1. Count representations without summing a series

Suppose $K\ge1$, $q>K$, $k\ge1$ and $q^2k\le N$. Put $h=\lfloor N/q\rfloor$ and $u=h+k$. Then $qk\le h$, so

$$
(q-1)u=qh-h+(q-1)k\le qh-k<N<q(h+1)\le qu.
$$

Consequently $q=\lfloor N/u\rfloor+1$. This recovers $k=u-\lfloor N/q\rfloor$ as well. Since $q\le h<u$, we have $N<u^2$. The inequality $Ku<N$ gives the other endpoint. The positions therefore lie in

$$
\lfloor\sqrt N\rfloor < u\le\lfloor(N-1)/K\rfloor .
$$

For $N\ge1$ the number of starts $a\ge0$ for which at least one $a+j+1\le N$ with $0\le j<L$ is a multiple of such a square is at most

$$
L\max\left(0,\lfloor(N-1)/K\rfloor-\lfloor\sqrt N\rfloor\right).
$$

Use the image of the positions and offsets under the decoder followed by subtraction. Overlaps can only reduce the count. At $N=0$ no positive multiple exists. Taking $K=\max(1,LD)$ makes the count times $D$ at most $N$ for every $N$. See [Slots.lean](Slots.lean).

## 2. Small primes force carries

A base-$p$ digit at least $\lceil p/2\rceil$ forces a carry when doubling, regardless of the incoming carry. By Kummer's carry formula this contributes to $v_p\binom{2n}{n}$. The formal proof uses Mathlib's [factorization formula for binomial coefficients](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean).

Let $F(d,t,X)$ count the integers in $[0,X]$ with fewer than $t$ such digits among the lowest $d$ positions. Put $a=\lceil p/2\rceil$ and $Y=\lfloor X/p\rfloor$. Removing the units digit gives

$$
F(d+1,t+1,X)\le a F(d,t+1,Y)+(p-a)F(d,t,Y).
$$

The first group has $a$ digits. In the second group one forced carry uses up one unit of the allowance. Since $a+(p-a)/2\le5p/6$, induction gives

$$
6^d F(d,t,X)\le (5p)^d 2^t(\lfloor X/p^d\rfloor+1).
$$

For $d=4(w+t)$, $(5/6)^4<1/2$ and $p^d\le X$ imply $2^w F(d,t,X)\le 2X$. See `count_few` and `few_cost` in [Digits.lean](Digits.lean).

## 3. Use the two known factors of the prime

Fix $p\le 2^r$. Set $s=\lfloor\log_2 p\rfloor$, $t=\lfloor\log_p 2^{2r}\rfloor$, $w=2r-2s$ and $d=4(w+t)$. Among the positive $n<N$ with $p^2\mid n$ there are two possibilities for a deficit.

1. If $p^{t+1}\mid n$, at most $N/2^{2r}$ multiples qualify.
2. Otherwise $v_p(n)\le t$. A deficit means fewer than $t$ forced carries. Remove the two trailing zero digits by writing $n=p^2m$. Apply the previous estimate with $X=\lfloor N/p^2\rfloor$. This contributes at most $2N/2^{2r}$, because $p^2 2^w\ge2^{2r}$.

The required condition $p^{d+2}\le N$ follows from the uniform threshold. Indeed,

$$
\begin{aligned}
\log_2(p^{d+2})
&\le 8(s+1)(r-s)+8r+2r\\
&\le 2(r+1)^2+10r=2r^2+14r+2.
\end{aligned}
$$

The last step uses $4(s+1)(r-s)\le(r+1)^2$. Choosing the depth for each prime keeps the exponent quadratic. The same method with one removed digit yields the separate fixed-prime estimate `fixed_prime_rate_sharp` with exponent $4r^2+13r+1$.

## 4. Sum and shift

There are at most $2^r$ small primes, so their exceptional set has size at most $3N/2^r$. For $p>2^r$, the decoder bounds the number of multiples of $p^2$ across all such primes by $N/2^r$. Replace $N$ by $N+L$ and take the union over the $L+1$ offsets. The result is [`windowRate`](Windows.lean).

To get a proportion at most $1/D$ for any positive integer $D$, take $r$ with $2^r\ge8(L+1)D$. Once $N\ge L$ and $N\ge2^{2r^2+14r+2}$, we have $N+L\le2N$. This proves zero density for every fixed $L$.
