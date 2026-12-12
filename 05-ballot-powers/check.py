"""Reproduce the divisibility checks and both graphs using Python's standard library."""
from csv import writer
from math import comb, log10
from pathlib import Path

OUT = Path(__file__).resolve().parent / "figures"
INK, GRAY, LINE = "#152e42", "#4b6475", "#d4e0e6"
BLUE, GREEN, RUST = "#225ea8", "#00796e", "#b7471b"


def verify(limit):
    """Check all prefixes, then record the quotients at the central index."""
    powers = range(1, 16, 2)
    rows = []
    count = 0
    for n in range(limit + 1):
        previous = 0
        totals = {p: 0 for p in powers}
        for m in range(n + 1):
            current = comb(n, m)
            diff = current - previous
            for p in powers:
                totals[p] += diff ** p
                assert totals[p] % current == 0, (n, m, p)
                count += 1
            assert totals[1] == current
            if m == n // 2:
                rows.append([n, m, current, *(totals[p] // current for p in (3, 5, 7))])
            previous = current
    assert rows[5] == [5, 2, 10, 19, 415, 9451]
    print(f"Checked {count:,} divisibility claims for n = 0 to {limit}.")
    return rows


class Figure:
    def __init__(self, title, caption):
        self.items = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="500" viewBox="0 0 1120 500" role="img">',
            f'<title>{title}</title><desc>{caption}</desc>',
            '<rect width="1120" height="500" rx="14" fill="#fafcfd"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(32, 45, title, 28, INK, 700)
        self.text(32, 78, caption, 17)
        self.line(32, 99, 1088, 99)

    def text(self, x, y, msg, size=16, color=GRAY, weight=400, anchor="start"):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" '
                          f'font-weight="{weight}" text-anchor="{anchor}">{msg}</text>')

    def line(self, a, b, x, y, color=LINE, width=1):
        self.items.append(f'<path d="M{a:.2f} {b:.2f} L{x:.2f} {y:.2f}" stroke="{color}" stroke-width="{width}"/>')

    def save(self, name):
        self.items.append("</g></svg>")
        (OUT / name).write_text("\n".join(self.items) + "\n", encoding="utf-8")


def reflection():
    n, m, d = 17, 12, 7
    residues = [comb(n, i) % d for i in range(m + 1)]
    diffs = [x - y for x, y in zip(residues, [0] + residues)]
    assert residues[-1] == 0 and sum(x ** 5 for x in diffs) == 0
    f = Figure("Why the odd powers cancel",
               "Row 17 through column 12. Reduce each coefficient modulo 7 before taking adjacent differences.")
    f.text(32, 142, "Column", 16, INK, 700)
    f.text(32, 184, "Residue", 16, INK, 700)
    f.text(32, 312, "Difference", 16, INK, 700)
    f.line(637, 113, 637, 431)
    f.line(152, 306, 1088, 306, "#94adbb", 1.5)
    for k, (res, delta) in enumerate(zip(residues, diffs)):
        x = 183 + k * 70 + (24 if k >= 7 else 0)
        f.text(x, 142, k, 16, GRAY, 400, "middle")
        f.text(x, 184, res, 22, INK, 700, "middle")
        color = GREEN if delta > 0 else RUST if delta < 0 else GRAY
        extent = abs(delta) * 24
        top = 306 - extent if delta > 0 else 306
        if delta:
            f.items.append(f'<rect x="{x-17}" y="{top}" width="34" height="{extent}" rx="3" fill="{color}"/>')
        f.text(x, top - 8 if delta >= 0 else 326 + extent,
               f"+{delta}" if delta > 0 else str(delta).replace("-", "−"), 17, color, 700, "middle")
    f.line(32, 443, 1088, 443)
    f.text(32, 476, "Each positive bar has a negative partner of the same size within its block.", 18, INK, 700)
    f.save("reflection.svg")


def growth(rows):
    f = Figure("How quickly do the integer quotients grow?",
               "At the middle of each row, divide the power sum by the central binomial coefficient. The vertical scale is logarithmic.")
    x = lambda n: 106 + n * 8.6
    y = lambda exponent: 420 - exponent * 1.55
    for e in range(0, 181, 30):
        f.line(106, y(e), 966, y(e))
        f.text(90, y(e) + 5, "1" if e == 0 else f"10^{e}", 15, GRAY, 400, "end")
    for n in range(0, 101, 10):
        f.text(x(n), 448, n, 15, GRAY, 400, "middle")
    for power, col, color in [(3, 3, BLUE), (5, 4, GREEN), (7, 5, RUST)]:
        points = " ".join(f"{x(row[0]):.2f},{y(log10(row[col])):.2f}" for row in rows[:101])
        f.items.append(f'<polyline points="{points}" stroke="{color}" stroke-width="3.5" stroke-linejoin="round" fill="none"/>')
        f.text(984, y(log10(rows[100][col])) + 6, f"p = {power}", 17, color, 700)
    f.text(537, 483, "Row n", 16, INK, 700, "middle")
    f.save("growth.svg")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    data = verify(180)
    with (OUT / "quotients.csv").open("w", newline="") as fp:
        csv = writer(fp, lineterminator="\n")
        csv.writerow(["n", "m", "central_binomial", "quotient_3", "quotient_5", "quotient_7"])
        csv.writerows(data)
    reflection()
    growth(data)
