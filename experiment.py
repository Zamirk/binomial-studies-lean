"""Exact integer checks for MO 510730. No third-party dependencies."""

from math import comb, factorial
from pathlib import Path
import csv

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)
ROOT = Path(__file__).resolve().parent


def quotients(p, length):
    """Compute each quotient by long division, independently of the block rule."""
    values = []
    for i in range(1, length + 1):
        q, r = divmod(factorial(p * i), p ** i * factorial(i))
        assert not r
        values.append(q)
    return values


def direct(p, q, m):
    return sum((-1) ** (m + (j + 1) // p + j) * comb(m - 1, j) * q[j]
               for j in range(m))


def differences(p, length, weight):
    """Generate the signed block products, then take successive differences."""
    f, row = 1, []
    for j in range(length):
        f = -f
        for r in range(1, p):
            f *= p * j + r
        row.append(f * weight(j))
    while row:
        yield row[0]
        row = [y - x for x, y in zip(row, row[1:])]


def valuation(p, n):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n % p


def check():
    rows = []
    for p in PRIMES:
        length = max(81, 8 * (p - 1) + 1)
        q = quotients(p, length)
        signs = lambda j: (-1) ** (j + (j + 1) // p)
        assert sum(map(signs, range(p))) == -1
        for m, a in enumerate(differences(p, length, signs), 1):
            assert direct(p, q, m) == a
            v, digit = valuation(p, a)
            bound = max(0, (m - 2) // (p - 1))
            assert v >= bound
            k, r = divmod(m - 1, p - 1)
            marked = int(k > 0 and not r)
            if marked:
                assert v == k - 1
                assert digit == (-1) ** k % p
            rows.append((p, m, bound, v, v - bound, digit, marked))
        # General transfer theorem. Test one period with nonzero sum and
        # one with zero sum, which forces an extra power of p.
        for weight in (lambda j: (j % p == 0) + 2 * (j % p),
                       lambda j: (j % p) - (p - 1) // 2):
            s = sum(map(weight, range(p)))
            for n, b in enumerate(differences(p, length, weight)):
                k, r = divmod(n, p - 1)
                if k and not r:
                    assert (b - (-p) ** (k - 1) * s) % (p ** k) == 0
    return rows


def save(rows):
    path = ROOT / 'figures' / 'valuations.csv'
    path.parent.mkdir(exist_ok=True)
    with path.open('w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['p', 'm', 'lower_bound', 'valuation', 'excess',
                         'leading_digit', 'on_progression'])
        writer.writerows(rows)
    print(f'{len(rows)} exact sums agree. {sum(x[-1] for x in rows)} progression checks.')


if __name__ == '__main__':
    save(check())
