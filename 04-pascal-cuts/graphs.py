"""Reproduce the two SVG figures from exact integer sums."""

from html import escape
from experiment import ROOT, LIMIT, check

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


def cut(data):
    n, q = 10, 5
    _, _, above, base, half, gap = next(r for r in data if r[:2] == (n, q))
    from math import comb
    f = Figure('The bound is attained at row 10',
               'Keep columns 1 to 4. The dashed line separates two groups whose weights differ by 10.', 570)
    f.text(52, 124, 'Row', 15, MUTED, 'middle')
    for k in range(1, n):
        f.text(65+67*k, 124, k, 15, MUTED, 'middle')
    for r in range(2, n+1):
        y = 139+43*(r-2)
        f.text(52, y+24, r, 16, MUTED, 'middle')
        for k in range(1, r):
            x = 65+67*k
            cell(f, x-30, y, 60, 36, TEAL if k < q else '#dfe9eb')
            f.text(x, y+24, comb(r, k), 17, PAPER if k < q else INK, 'middle', 600)
    f.items.append(f'<path d="M366.5,134 V526" stroke="{GOLD}" stroke-width="2.5" stroke-dasharray="6 5"/>')
    f.line(755, 113, 755, 523, GRID, 1.5)
    for i, (name, value, color) in enumerate([
            ('Included weight', above + base, TEAL), ('Half the total', half, INK),
            ('Excluded weight', half + gap, INK), ('Shortfall from half', gap, GOLD)]):
        y = 151+98*i
        f.text(795, y, name, 17)
        f.text(795, y+45, f'{value:,}', 36, color, weight=700)
    f.text(42, 550, 'Each cell shows its binomial coefficient. The outer 1s are omitted.', 15)
    f.finish('sharp-cut.svg')


def counts(data):
    rows = [r for r in data if r[0] == LIMIT and 1 < r[1] < LIMIT]
    candidates = [r for r in rows if not r[3]]
    assert len(candidates) == 1
    _, r, count, _, closest, matches = candidates[0]
    f = Figure(f'The prime-power test leaves one boundary at row {LIMIT}',
               f'Of {sum(x[2] for x in rows):,} nonempty proper monotone cuts, only {count:,} pass this necessary test.', 522)
    for x, color, label in [(85, TEAL, 'Ruled out by the theorem'), (408, GOLD, 'Requires a separate check')]:
        cell(f, x, 107, 17, 17, color)
        f.text(x+26, 121, label, 16, INK)
    for tick in range(0, 25001, 5000):
        y = 403 - tick/100
        f.line(99, y, 1073, y, GRID)
        f.text(87, y+5, f'{tick:,}', 14, MUTED, 'end')
    for _, last, num, prime_test, _, _ in rows:
        x = 132+60.5*(last-2)
        h = max(1.0, num/100)
        cell(f, x-21, 403-h, 42, h, TEAL if prime_test else GOLD)
        f.text(x, 429, last, 16, MUTED if prime_test else GOLD, 'middle', 400 if prime_test else 700)
        if last == r:
            f.text(x, 390-h, f'{num:,}', 17, GOLD, 'middle', 700)
    f.text(586, 463, 'Last full row r', 17, INK, 'middle', 600)
    f.text(42, 500, f'At r = {r}, neither {r} nor {r+1} is a prime power. The closest cut misses half by {closest}.', 16)
    f.finish('boundary-counts.svg')


if __name__ == '__main__':
    corners, boundaries = check()
    cut(corners)
    counts(boundaries)
