"""Reproduce the two SVG figures from independently checked integer sums."""

from html import escape
from experiment import ROOT, PRIMES, check, save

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


def staircase(rows):
    f = Figure('The exact exponent of 3',
               'At every odd index from 3 onward the sum has exactly the predicted power of 3.', 530)
    f.line(45, 114, 75, 114, INK, 2.5)
    f.text(86, 120, 'Lower bound')
    f.mark(279, 114, TEAL, 'circle', 6.5)
    f.text(294, 120, 'Proved equality')
    f.mark(505, 114, GOLD, 'diamond', 7.5)
    f.text(521, 120, 'Extra powers')
    f.mark(705, 114, MUTED, 'circle', 4)
    f.text(719, 120, 'Other exact values')
    x = lambda m: 83 + (m - 1) * 24.3
    y = lambda v: 450 - 13.5 * v
    for v in range(0, 21, 5):
        f.line(74, y(v), 1075, y(v), GRID)
        f.text(61, y(v)+5, v, anchor='end')
    f.text(43, 156, 'v₃', 16, INK, weight=700)
    for m in range(1, 42, 4):
        f.text(x(m), 480, m, anchor='middle')
    f.text(574, 512, 'Index m', 16, INK, 'middle')
    values = [row for row in rows if row[0] == 3 and row[1] <= 41]
    last = 0
    for _, m, b, v, excess, _, mark in values:
        f.line(x(m)-12.15, y(last), x(m)-12.15, y(b), INK, 2.4)
        f.line(x(m)-12.15, y(b), x(m)+12.15, y(b), INK, 2.4)
        last = b
        if excess:
            f.line(x(m), y(b), x(m), y(v), GOLD, 1.8)
            f.mark(x(m), y(v), GOLD, 'diamond', 7.5)
        else:
            f.mark(x(m), y(v), TEAL if mark else MUTED, 'circle', 6.5 if mark else 4)
    f.text(x(28)-25, 173, 'At m = 28 the exponent is 20', 17, GOLD, 'end', 700)
    f.text(x(28)-25, 197, 'Seven above the bound of 13', 15, MUTED, 'end')
    f.finish('staircase.svg')


def stripes(rows):
    f = Figure('Where equality holds across nine primes',
               'Each row covers indices 1 to 53. The proved positions are spaced p − 1 columns apart.', 540)
    for left, color, shape, r, label in [
        (50, TEAL, 'circle', 6.8, 'Proved progression'),
        (316, MUTED, 'circle', 3.2, 'Other observed equality'),
        (601, GOLD, 'diamond', 7, 'Above the bound'),
    ]:
        f.mark(left, 114, color, shape, r)
        f.text(left + 15, 120, label)
    f.text(47, 159, 'p', 16, INK, 'middle', 700)
    x = lambda m: 88 + (m - 1) * 18.9
    y = lambda p: 182 + PRIMES.index(p) * 34
    for m in range(1, 54, 4):
        f.line(x(m), 168, x(m), 467, GRID)
        f.text(x(m), 158, m, anchor='middle')
    for p in PRIMES:
        f.text(47, y(p)+5, p, 16, INK, 'middle', 700)
        f.line(76, y(p), 1081, y(p), GRID)
    for p, m, _, _, excess, _, mark in rows:
        if m > 53:
            continue
        if mark:
            f.mark(x(m), y(p), TEAL, 'circle', 6.8)
        elif excess:
            f.mark(x(m), y(p), GOLD, 'diamond', 7)
        else:
            f.mark(x(m), y(p), MUTED, 'circle', 3.2)
    f.text(578, 510, 'Index m', 16, INK, 'middle')
    f.finish('progressions.svg')


if __name__ == '__main__':
    data = check()
    save(data)
    staircase(data)
    stripes(data)
