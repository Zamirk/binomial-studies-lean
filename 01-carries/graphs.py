"""Reproduce the two SVG figures from modular powers and integer divisions."""

from html import escape
from math import comb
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


def levels(p, n, limit):
    return [(p**k, pow(7, n, p**k), pow(5, n, p**k)) for k in range(1, limit+1)]


def certificate():
    for r, k in [(2, 6), (3, 2)]:
        assert all(pow(u, 48, r**k) == 1 for u in (5, 7))
    accepted = []
    for n in range(1, 49):
        a = sum(x < y for _, x, y in levels(2, n, 6))
        b = sum(x < y for _, x, y in levels(3, n, 2))
        if a >= 3 and b >= 2:
            accepted.append(n)
    assert accepted == [3, 27]
    for n in accepted:
        assert all(x < y for _, x, y in levels(2, n, 6)[3:] + levels(3, n, 2))
    print('The first six binary and first two ternary levels certify 3 and 27 modulo 48.')


def residue_plot():
    f = Figure('Five carries certify divisibility by 72',
               'At n = 3, compare 343 and 125 modulo each prime power. Each row contributes one factor.', 534)
    for x, label, color, kind in [(236, '343 mod m', TEAL, 'circle'), (442, '125 mod m', GOLD, 'diamond')]:
        f.mark(x, 118, color, kind, 8)
        f.text(x+17, 124, label, 17, color, weight=600)
    left, right = 218, 868
    for fraction, label in [(0, '0'), (0.25, '¼'), (0.5, '½'), (0.75, '¾'), (1, '1')]:
        x = left + fraction*(right-left)
        f.text(x, 164, label, 16, MUTED, 'middle')
        f.line(x, 175, x, 452, GRID)
    f.text(45, 164, 'Modulus m', 16)
    f.text(924, 164, 'Residues', 16)
    for row, (m, a, b) in enumerate(levels(2, 3, 6)[3:] + levels(3, 3, 2)):
        y = 201+53*row+(26 if row >= 3 else 0)
        x1 = left+(right-left)*a/m
        x2 = left+(right-left)*b/m
        f.text(45, y+6, ['2⁴ = 16', '2⁵ = 32', '2⁶ = 64', '3¹ = 3', '3² = 9'][row], 19, INK, weight=600)
        f.line(left, y, right, y, GRID, 1.5)
        f.line(x1, y, x2, y, PALE, 6)
        f.mark(x1, y, TEAL, 'circle', 8)
        f.mark(x2, y, GOLD, 'diamond', 9)
        f.text(924, y+6, f'{a} < {b}', 20, INK, weight=600)
    f.line(42, 347, 1068, 347, GRID, 2)
    f.text(543, 482, 'Residue divided by the modulus', 16, INK, 'middle', 600)
    f.text(42, 516, 'The same inequalities hold at n = 27. All five tests repeat every 48 exponents.', 16)
    f.finish('five-carries.svg')


def valuation(a, b, r):
    # Legendre's formula uses the three factorials.
    d, count = r, 0
    while d <= a:
        count += a//d - b//d - (a-b)//d
        d *= r
    # Compare against a direct base-r subtraction, including incoming borrows.
    x, y, out, borrows = a, b, 0, 0
    while x:
        x, u = divmod(x, r)
        y, v = divmod(y, r)
        out = int(u < v+out)
        borrows += out
    assert out == 0 and borrows == count
    if a <= 7**5:
        value = comb(a, b)
        assert value % r**count == 0 and value % r**(count+1) != 0
    return count


def sample_plot():
    rows = []
    for n in range(1, 145):
        a, b = 7**n, 5**n
        t, u = valuation(a, b, 2), valuation(a, b, 3)
        rows.append((n, min(t//3, u//2)))
    assert all(v >= 1 for n, v in rows if n % 24 == 3)
    assert [n for n, v in rows if not v] == [1, 2]
    print('Checked 288 valuations with two methods. Exponents 3 through 144 all give a multiple of 72.')
    f = Figure('How many factors of 72 occur?',
               'Each point gives the largest k for which 72ᵏ divides the binomial coefficient at exponent n.', 540)
    for x, label, color, kind in [(69, 'All sampled exponents', TEAL, 'circle'), (362, 'Proved class n = 3 + 24j', GOLD, 'diamond')]:
        f.mark(x, 116, color, kind, 7)
        f.text(x+16, 122, label, 16, color, weight=600)
    x = lambda n: 79+(n-1)*990/143
    top = ((max(v for _, v in rows)+9)//10)*10
    y = lambda k: 420-267*k/top
    for k in range(0, top+1, 10):
        f.line(79, y(k), 1069, y(k), GRID, 1.4)
        f.text(63, y(k)+5, k, 15, MUTED, 'end')
    for n in [1, 24, 48, 72, 96, 120, 144]:
        f.line(x(n), 420, x(n), 425, MUTED)
        f.text(x(n), 446, n, 15, MUTED, 'middle')
    for n, v in rows:
        special = n % 24 == 3
        f.mark(x(n), y(v), GOLD if special else TEAL,
               'diamond' if special else 'circle', 8 if special else 4.5)
    f.text(574, 477, 'Exponent n', 17, INK, 'middle', 600)
    f.text(42, 516, 'Every n from 3 to 144 works in this sample. The theorem covers the orange class for all j ≥ 0.', 16)
    f.finish('powers-of-72.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    certificate()
    residue_plot()
    sample_plot()
