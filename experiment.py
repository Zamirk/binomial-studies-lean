"""Finite checks for monotone subsets of the left-justified Pascal grid."""
from csv import writer
from itertools import combinations_with_replacement
from math import comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIMIT = 18


def prime_power(n):
    if n < 2:
        return False
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def half(n):
    return 2**n - n - 1


def corners(limit):
    """Fill all allowed cells. Compare with the bound for every q and N."""
    for n in range(2, limit + 1):
        for q in range(1, n):
            upper = sum(comb(r, k) for r in range(2, n)
                        for k in range(1, min(q, r)))
            base = sum(comb(n, k) for k in range(1, min(q, n-q)))
            gap = half(n) - upper - base
            assert gap >= q
            if n == 2*q:
                assert gap == q
            yield n, q, upper, base, half(n), gap


def boundaries(n):
    """Enumerate all downsets. r=1 represents the empty set and r=n the full set."""
    prefix = [[0] for _ in range(n + 1)]
    for i in range(1, n + 1):
        for k in range(1, i):
            prefix[i].append(prefix[i][-1] + comb(i, k))
    assert sum(row[-1] for row in prefix) == 2 * half(n)
    for r in range(1, n + 1):
        start = sum(row[-1] for row in prefix[:r + 1])
        ruled_out = r < n and (prime_power(r) or prime_power(r+1))
        count = exact = 0
        closest = half(n)
        for widths in combinations_with_replacement(range(r), n-r):
            # Read from the bottom. After row r the widths can only decrease.
            mass = start + sum(prefix[n-i][k] for i, k in enumerate(widths))
            gap = abs(half(n) - mass)
            count += 1
            exact += int(gap == 0)
            closest = min(closest, gap)
            if r < n and widths[0] < n-r:
                assert mass + r <= half(n)
        assert count == comb(n-1, r-1)
        if ruled_out:
            assert exact == 0
        yield n, r, count, int(ruled_out), closest, exact


def save(name, fields, data):
    with (ROOT / 'figures' / name).open('w', encoding='utf-8', newline='') as out:
        csv = writer(out, lineterminator='\n')
        csv.writerow(fields.split())
        csv.writerows(data)


def check():
    (ROOT / 'figures').mkdir(exist_ok=True)
    data = list(corners(40))
    save('corners.csv', 'N q above_bottom bottom half deficit', data)
    rows = [row for n in range(2, LIMIT+1) for row in boundaries(n)]
    save('boundaries.csv', 'N last_full shapes prime_test_excludes min_abs_gap balanced', rows)
    total = sum(row[2] for row in rows)
    assert total == 2**LIMIT - 2
    print(f'{len(data)} corner bounds, {total:,} downsets, {sum(row[5] for row in rows)} balanced.')
    return data, rows


if __name__ == '__main__':
    check()
