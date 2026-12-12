"""Reproduce the two plots using only Python's standard library."""

from html import escape
from math import ceil, comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent

INK = '#132e42'
MUTED = '#496273'
TEAL = '#006e66'
GOLD = '#b84617'
PALE = '#b4c7cf'
GRID = '#dce4e5'
PAPER = '#fbfcfa'


class Figure:
    def __init__(self, title, caption, height):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img" aria-labelledby="title description">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="description">{escape(caption)}</desc>',
            f'<rect width="1120" height="{height}" rx="16" fill="{PAPER}"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(42, 48, title, 26, INK, weight=700)
        self.text(42, 80, caption, 17, MUTED)

    def text(self, x, y, label, size=15, color=MUTED, anchor='start', weight=400):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{escape(str(label))}</text>')

    def line(self, x, y, x1, y1, color, width=1):
        self.items.append(f'<path d="M{x:.2f},{y:.2f} L{x1:.2f},{y1:.2f}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    def mark(self, x, y, color, kind, r):
        if kind == 'circle':
            self.items.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')
        else:
            self.items.append(f'<path d="M{x:.2f},{y-r:.2f} l{r},{r} l-{r},{r} l-{r},-{r} Z" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')

    def finish(self, filename):
        (ROOT / 'figures' / filename).write_text(
            '\n'.join(self.items + ['</g>', '</svg>', '']), encoding='utf-8')


def cell(f, x, y, w, h, color):
    f.items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="{color}"/>')


def packing():
    """Show every pair (q,k) with q>K and 0<q²k≤N."""
    n, cutoff = 120, 4
    first, last = isqrt(n) + 1, (n-1)//cutoff
    labels = {}
    bases = range(cutoff+1, isqrt(n)+1)
    for q in bases:
        for k in range(1, n//(q*q)+1):
            u = n//q+k
            assert first <= u <= last and u not in labels
            assert q == n//u+1 and k == u-n//q
            labels[u] = (q, k)
    assert len(labels) == 12
    f = Figure('Twelve representations fit in nineteen positions',
               'For N = 120 and q > 4, each pair (q, k) gets its own position u. The colored cells show the value of k.', 530)
    f.text(44, 131, 'Base q', 16, INK, weight=700)
    for u in range(first, last+1):
        x = 151+49*(u-first)
        f.text(x, 131, u, 16, INK, 'middle', 700)
        for q in bases:
            y = 172+45*(q-5)
            if u == first:
                f.text(73, y+6, q, 17, INK, 'middle', 700)
            if u in labels and q == labels[u][0]:
                cell(f, x-21, y-18, 42, 36, GOLD if u == 22 else TEAL)
                f.text(x, y+6, labels[u][1], 17, PAPER, 'middle', 700)
            else:
                cell(f, x-21, y-18, 42, 36, '#eaf0f0')
    assert labels[22] == (6, 2)
    f.line(42, 435, 1078, 435, GRID)
    f.text(42, 471, 'Position 22', 18, GOLD, weight=700)
    f.text(193, 471, 'q = ⌊120 / 22⌋ + 1 = 6', 18, INK)
    f.text(486, 471, 'k = 22 − ⌊120 / 6⌋ = 2', 18, INK)
    f.text(805, 471, 'q² k = 36 × 2 = 72', 18, INK)
    f.text(42, 505, 'The same multiple can have more than one representation. Both 5² × 4 and 10² × 1 give 100.', 16)
    f.finish('positions.svg')


def valuation(n, p):
    assert n > 0
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def carries(n, p):
    incoming = total = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (2*digit + incoming) // p
        total += incoming
    return total


def flags(stop):
    """Mark positive n < stop with a repeated-prime deficit."""
    sieve = bytearray(isqrt(stop-1)+1)
    result = bytearray(stop)
    for p in range(2, len(sieve)):
        if sieve[p]:
            continue
        for t in range(p*p, len(sieve), p):
            sieve[t] = 1
        for n in range(p*p, stop, p*p):
            c = carries(n, p)
            if n <= 1024:
                assert c == valuation(comb(2*n, n), p)
            if c < valuation(n, p):
                result[n] = 1
    assert result[:10] == bytearray([0, 0, 0, 0, 1, 0, 0, 0, 1, 1])
    return result


def frequency():
    exponents = list(range(6, 21))
    bad = flags(2**max(exponents)+4)
    expanded = bytearray(len(bad))
    for n, value in enumerate(bad):
        if value:
            start = max(n-4, 0)
            expanded[start:n+1] = b'\x01'*(n+1-start)
    for a in range(2048):
        assert expanded[a] == any(bad[a:a+5])
    counts = [[sum(data[:2**e]) for e in exponents] for data in [bad, expanded]]
    assert [row[-1] for row in counts] == [59239, 267215]
    print('Singles and five-term windows', counts)
    rates = [[100*c/(2**e) for c, e in zip(row, exponents)] for row in counts]
    cap = 10*ceil(max(map(max, rates))/10)
    f = Figure('How often does a repeated prime cause a deficit?',
               'Each point counts starts from 0 to N − 1. The five-term test checks the start and the next four integers.', 570)
    x = lambda e: 106 + (e-6)*58
    y = lambda r: 463 - 323*r/cap
    for level in range(0, cap+1, 10):
        f.line(106, y(level), 918, y(level), GRID)
        f.text(89, y(level)+5, f'{level}%', 15, anchor='end')
    for e in exponents:
        f.text(x(e), 491, e, 15, anchor='middle')
    for series, color, label, kind in zip(rates, [TEAL, GOLD], ['One term', 'Five terms'], ['circle', 'diamond']):
        pts = [(x(e), y(r)) for e, r in zip(exponents, series)]
        for a, b in zip(pts, pts[1:]):
            f.line(*a, *b, color, 3)
        for a in pts:
            f.mark(*a, color, kind, 5)
        v = pts[-1][1]
        f.text(941, v-3, label, 16, color, weight=700)
        f.text(941, v+19, f'{series[-1]:.2f}%', 16, color)
    f.text(512, 520, 'Exponent e in N = 2ᵉ', 16, INK, 'middle', 700)
    f.text(42, 551, 'These are exact finite counts. The theorem gives a guarantee at much larger N.', 15)
    f.finish('frequency.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    packing()
    frequency()
