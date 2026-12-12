"""Cross-check Levin's inequality with exact integer arithmetic and plot it."""
from csv import writer
from math import comb
from fractions import Fraction
from pathlib import Path

OUT = Path(__file__).resolve().parent / "figures"


def direct(n):
    """The two sides multiplied by the common sum of weights."""
    left = right = total = 0
    for k in range(1, n // 3 + 1):
        w = comb(2 * k - 1, k)
        left += 2 * w * comb(n - 1 - 2 * k, k)
        right += w * comb(n - 2 * k, k)
        total += w
    return total, left, right


def check(limit):
    a = [1, 1, 1, 3]
    for n in range(4, limit + 1):
        num = ((2*n - 1)*a[-1] - (n - 1)*a[-2]
               + (4*n - 6)*a[-3] - (4*n - 8)*a[-4])
        value, rem = divmod(num, n)
        assert not rem
        a.append(value)
    gap = [2*x - y for x, y in zip(a, a[1:])]
    changes = [y - x for x, y in zip(gap, gap[1:])]
    for n in range(limit - 5):
        rhs = ((n*n + 3*n - 4)*changes[n+2]
               + 4*(n+4)**2*changes[n+1]
               + (n+3)*(4*n+10)*changes[n]
               + 2*(n+3)*gap[n] + 2*(n+5)*gap[n+1])
        assert (n+6)*(n+5)*changes[n+4] == rhs
    rows = []
    for n in range(7, limit + 1):
        w, left, right = direct(n)
        assert w > 0 and right > 0
        assert left == a[n-1] - 1 and 2*right == a[n] - 1
        assert gap[n-1] == 1 + 2*(left - right)
        assert (left == right if n == 7 else left > right)
        rows.append((n, w, left, right, gap[n-1], Fraction(100*(left-right), right)))
    return rows


def plot(rows):
    data = {n:float(row[-1]) for n, *row in rows}
    ink, gray, grid, accent, warm = "#153149", "#476177", "#d4e0e6", "#006d68", "#ad4426"
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="500" viewBox="0 0 1120 500" role="img" aria-labelledby="title desc">',
             '<title id="title">Relative margin in Levin’s inequality</title>',
             '<desc id="desc">The two sides agree at 7. The relative margin rises to 16.67 percent at 8, oscillates and reaches 0.335 percent at 150. The panels use different scales.</desc>',
             '<rect width="100%" height="100%" rx="16" fill="#fafcfd"/>',
             '<g font-family="DejaVu Sans, Arial, sans-serif">']
    add = parts.append

    def text(x, y, msg, size=16, color=gray, weight=400, anchor="start"):
        add(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{msg}</text>')

    def line(x1, y1, x2, y2, color=grid, width=1):
        add(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" stroke="{color}" stroke-width="{width}"/>')

    def dot(x, y, color, radius=5):
        add(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{radius}" fill="{color}" stroke="white" stroke-width="1.5"/>')

    text(32, 44, "By how much does the left side exceed the right?", 28, ink, 700)
    text(32, 76, "Difference as a percentage of the right side. Each point uses exact binomial sums.", 18)
    line(32, 96, 1088, 96)
    line(550, 117, 550, 423)

    for x0, x1, lo, hi, top, xt, yt, title in [
        (86, 505, 7, 20, 18, (7, 8, 10, 12, 14, 16, 18, 20), (0, 4, 8, 12, 16), "First values"),
        (647, 1065, 21, 150, 3, (21, 40, 60, 80, 100, 125, 150), (0, 0.5, 1, 1.5, 2, 2.5, 3), "Larger values")
    ]:
        def X(n):
            return x0 + (n-lo)/(hi-lo)*(x1-x0)
        def Y(p):
            return 393 - p/top*218
        text(x0-49, 134, title, 21, ink, 700)
        text(x1, 134, f"n = {lo}–{hi}", 17, gray, 400, "end")
        for t in yt:
            line(x0, Y(t), x1, Y(t), gray if t == 0 else grid)
            text(x0-12, Y(t)+5, f"{t:g}%", 15, anchor="end")
        for n in xt:
            text(X(n), 418, str(n), 15, anchor="middle")
        if lo == 7:
            for n in range(lo, hi+1):
                line(X(n), Y(0), X(n), Y(data[n]), accent, 3)
                dot(X(n), Y(data[n]), warm if n == 7 else accent, 6)
            text(X(8)+14, Y(data[8])+4, "16.67%", 16, accent, 700)
            text(X(7)-4, Y(0)-15, "0%", 15, warm, 700, "middle")
        else:
            pts = " ".join(f"{X(n):.2f},{Y(data[n]):.2f}" for n in range(lo, hi+1))
            add(f'<polyline points="{pts}" stroke="{accent}" stroke-width="3" stroke-linejoin="round" fill="none"/>')
            for n in xt:
                dot(X(n), Y(data[n]), accent)
            text(X(150), Y(data[150])-18, "0.335%", 16, accent, 700, "end")
    line(32, 444, 1088, 444)
    text(32, 475, "Equality at 7", 17, warm, 700)
    text(200, 475, "Strict inequality for every n ≥ 8", 17, accent, 700)
    text(1088, 475, "The panels use different scales.", 16, gray, 400, "end")
    add("</g></svg>")
    (OUT / "margin.svg").write_text("\n".join(parts)+"\n", encoding="utf-8")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    rows = check(500)
    with (OUT / "margin.csv").open("w", newline="") as file:
        csv = writer(file, lineterminator="\n")
        csv.writerow(["n","weight_sum","weighted_left","weighted_right","D_at_n_minus_1","margin_percent_exact"])
        csv.writerows(rows)
    plot(rows)
    print("Both computations agree for 7 through 500. Equality occurs only at 7.")
