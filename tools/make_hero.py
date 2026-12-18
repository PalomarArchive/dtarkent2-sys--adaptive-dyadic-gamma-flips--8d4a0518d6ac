"""Generate the two-panel Page-1 TikZ figure for the SharkQuant V6 paper.

Panel (a): kernel endpoints of the tail test as functions of N, displayed on a
base-10 scale.  The plotted curves evaluate the real-variable formulas on a
half-integer mesh; at the positive integers N, where the checker evaluates
them, both endpoints are exact rationals.
Panel (b): the two books of the unused-allowance example.

Only the Python standard library is used.  Floating point arithmetic serves
only to place ink on the page; the quoted exact endpoint values (N = 64,
N = 79) are rationals.
"""
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIG = ROOT / "fig"
FIG.mkdir(parents=True, exist_ok=True)

# --------------------------------------------------------------------------
# Panel (a): tail-test kernel endpoints
# --------------------------------------------------------------------------
q = 625.0 / 8.0
p = 72.0
N0, N1 = 40.0, 140.0
L0, L1 = -160.0, -15.0
XOFF, YOFF = 1.05, 0.55
PW, PH = 6.05, 4.95


def XA(N):
    return XOFF + (N - N0) * PW / (N1 - N0)


def YA(l):
    return YOFF + (l - L0) * PH / (L1 - L0)


A = []
yq = YA(math.log10(math.exp(-q)))
yp = YA(math.log10(math.exp(-p)))
A.append(r"\fill[bandc] (%.3f,%.3f) rectangle (%.3f,%.3f);" % (XOFF, yq, XOFF + PW, yp))
A.append(r"\draw[black!45, densely dotted] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, yq, XOFF + PW, yq))
A.append(r"\draw[black!45, densely dotted] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, yp, XOFF + PW, yp))
A.append(r"\draw[black!50, dashed, line width=0.45pt] (%.3f,%.3f) -- (%.3f,%.3f);" % (XA(q), YOFF, XA(q), YOFF + PH))
pts = []
N = 79.0
while N <= N1 + 1e-9:
    l = N * math.log10(1.0 - q / N)
    pts.append("(%.3f,%.3f)" % (XA(N), YA(l)))
    N += 0.5
A.append(r"\draw[curve] plot[smooth] coordinates {%s};" % "".join(pts))
pts = []
N = N0
while N <= N1 + 1e-9:
    l = -N * math.log10(1.0 + p / N)
    pts.append("(%.3f,%.3f)" % (XA(N), YA(l)))
    N += 0.5
A.append(r"\draw[curved] plot[smooth] coordinates {%s};" % "".join(pts))
A.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, YOFF, XOFF + PW + 0.18, YOFF))
A.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, YOFF, XOFF, YOFF + PH + 0.18))
for N in [40, 60, 80, 100, 120, 140]:
    xx = XA(N)
    A.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (xx, YOFF, xx, YOFF - 0.045))
    A.append(r"\node[anchor=north, font=\scriptsize] at (%.3f,%.3f) {$%d$};" % (xx, YOFF - 0.11, N))
A.append(r"\node[anchor=north, font=\scriptsize] at (%.3f,%.3f) {$N$};" % (XOFF + PW / 2, YOFF - 0.42))
for l in [-140, -120, -100, -80, -60, -40, -20]:
    yy = YA(l)
    A.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, yy, XOFF - 0.04, yy))
    A.append(r"\node[anchor=east, font=\scriptsize] at (%.3f,%.3f) {$%d$};" % (XOFF - 0.10, yy, l))
A.append(r"\node[rotate=90, anchor=center, font=\scriptsize] at (%.3f,%.3f) {$\log_{10}$ of endpoint};" % (0.15, YOFF + PH / 2))
# N = 64: lower endpoint 0, marked on the axis
x64 = XA(64.0)
A.append(r"\draw[crossmark] (%.3f,%.3f) -- (%.3f,%.3f);" % (x64 - 0.07, YOFF - 0.07, x64 + 0.07, YOFF + 0.07))
A.append(r"\draw[crossmark] (%.3f,%.3f) -- (%.3f,%.3f);" % (x64 - 0.07, YOFF + 0.07, x64 + 0.07, YOFF - 0.07))
A.append(r"\draw[black!40, line width=0.3pt, ->] (%.3f,%.3f) -- (%.3f,%.3f);" % (2.05, 0.93, 2.46, 0.64))
A.append(r"\node[anchor=south west, font=\scriptsize, align=left] at (%.3f,%.3f) {$N=64$:\\ lower end $=0$};" % (1.11, 0.95))
# N = 79: lower endpoint (7/632)^79
y79 = YA(79.0 * math.log10(7.0 / 632.0))
A.append(r"\fill[accent2] (%.3f,%.3f) circle (0.055);" % (XA(79.0), y79))
A.append(r"\draw[black!35, line width=0.3pt] (%.3f,%.3f) -- (%.3f,%.3f);" % (XA(79.0) + 0.06, y79 + 0.05, 3.60, 1.04))
A.append(r"\node[anchor=west, font=\scriptsize] at (%.3f,%.3f) {$N=79$: $(7/632)^{79}>0$};" % (3.64, 1.10))
# curve labels, placed in clear regions
A.append(r"\node[anchor=east, font=\scriptsize, text=accent2] at (%.3f,%.3f) {upper $(1+p_t/N)^{-N}$};" % (7.02, 5.50))
A.append(r"\draw[accent2, line width=0.35pt, ->] (%.3f,%.3f) -- (%.3f,%.3f);" % (5.20, 5.33, 5.02, 5.21))
A.append(r"\node[anchor=west, font=\scriptsize, text=accent, align=left] at (%.3f,%.3f) {lower\\ $(\max(0,1-q_t/N))^N$};" % (4.55, 2.45))
A.append(r"\draw[accent, line width=0.35pt, ->] (%.3f,%.3f) -- (%.3f,%.3f);" % (4.50, 2.66, 3.99, 3.02))
A.append(r"\node[anchor=west, font=\scriptsize, align=left] at (%.3f,%.3f) {$e^{-q_t}\le e^{-E}$\\ $\phantom{e^{-q_t}}\le e^{-p_t}$};" % (1.11, 4.45))
A.append(r"\node[rotate=90, anchor=south, font=\scriptsize] at (%.3f,%.3f) {$N_c=q_t=625/8$};" % (3.33, 2.95))
A.append(r"\node[anchor=south, font=\small] at (%.3f,%.3f) {(a) Kernel endpoints at resolution $N$};" % (XOFF + PW / 2, 5.86))
A.append(r"\end{scope}")

# --------------------------------------------------------------------------
# Panel (b): the two books of the unused-allowance example
# --------------------------------------------------------------------------
XMIN, XMAX = -5.0, 5.0
YMIN, YMAX = -0.115, 0.250
PWB, PHB = 6.05, 4.95


def XB(x):
    return XOFF + (x - XMIN) * PWB / (XMAX - XMIN)


def YB(y):
    return YOFF + (y - YMIN) * PHB / (YMAX - YMIN)


def pden(v, x):
    return math.exp(-x * x / (2 * v)) / math.sqrt(2 * math.pi * v)


def gAB(x):
    return -2 * pden(9, x) + pden(4, x)


def gABC(x):
    return -2 * pden(9, x) + pden(4, x) + pden(3, x)


lo, hi = 0.0, 4.0
for _ in range(80):
    mid = 0.5 * (lo + hi)
    if gABC(mid) > 0:
        lo = mid
    else:
        hi = mid
xstar = 0.5 * (lo + hi)

B = []
B.append(r"\draw[black!55, densely dotted, line width=0.45pt] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, YB(0), XOFF + PWB, YB(0)))
pts = []
n = 401
for k in range(n):
    x = XMIN + (XMAX - XMIN) * k / (n - 1)
    pts.append("(%.3f,%.3f)" % (XB(x), YB(gAB(x))))
B.append(r"\draw[curved, dashed] plot[smooth] coordinates {%s};" % "".join(pts))
pts = []
for k in range(n):
    x = XMIN + (XMAX - XMIN) * k / (n - 1)
    pts.append("(%.3f,%.3f)" % (XB(x), YB(gABC(x))))
B.append(r"\draw[curve] plot[smooth] coordinates {%s};" % "".join(pts))
for s in (-1, 1):
    B.append(r"\fill[accent] (%.3f,%.3f) circle (0.052);" % (XB(s * xstar), YB(0)))
B.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, YOFF, XOFF + PWB + 0.18, YOFF))
B.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, YOFF, XOFF, YOFF + PHB + 0.18))
for x in [-4, -2, 0, 2, 4]:
    xx = XB(x)
    B.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (xx, YOFF, xx, YOFF - 0.045))
    B.append(r"\node[anchor=north, font=\scriptsize] at (%.3f,%.3f) {$%d$};" % (xx, YOFF - 0.11, x))
B.append(r"\node[anchor=north, font=\scriptsize] at (%.3f,%.3f) {$x$};" % (XOFF + PWB / 2, YOFF - 0.42))
for y in [-0.10, -0.05, 0.0, 0.05, 0.10, 0.15, 0.20]:
    yy = YB(y)
    B.append(r"\draw[axis] (%.3f,%.3f) -- (%.3f,%.3f);" % (XOFF, yy, XOFF - 0.04, yy))
    B.append(r"\node[anchor=east, font=\scriptsize] at (%.3f,%.3f) {$%s$};" % (XOFF - 0.10, yy, f"{y:.2f}"))
B.append(r"\node[rotate=90, anchor=center, font=\scriptsize] at (%.3f,%.3f) {$G_{\mathrm{AB}}$, $G_{\mathrm{ABC}}$};" % (0.15, YOFF + PHB / 2))
# legend: two short rows at top left, far from the curves
lx = XOFF + 0.07
for row, (style, label) in enumerate([
        (r"\draw[curve]", r"$G_{\mathrm{ABC}}$"),
        (r"\draw[curved, dashed]", r"$G_{\mathrm{AB}}$")]):
    yy = YB(0.236 - 0.025 * row)
    B.append(r"%s (%.3f,%.3f) -- (%.3f,%.3f);" % (style, lx, yy, lx + 0.45, yy))
    B.append(r"\node[anchor=west, font=\scriptsize] at (%.3f,%.3f) {%s};" % (lx + 0.53, yy, label))
# blue annotation, top right (above the bell and to the right of it)
B.append(r"\node[anchor=east, font=\scriptsize, align=right, text=accent] at (%.3f,%.3f) {refined $=2$, $2$ simple zeros $\pm x^\ast$};" % (XOFF + PWB, YB(0.236)))
B.append(r"\node[anchor=east, font=\scriptsize, text=accent] at (%.3f,%.3f) {$x^\ast\approx 2.301$};" % (XOFF + PWB, YB(0.211)))
B.append(r"\draw[black!40, line width=0.3pt, ->] (%.3f,%.3f) -- (%.3f,%.3f);" % (XB(3.02), YB(0.199), XB(2.35), YB(0.010)))
# red annotation, top right under the blue lines, clear of the bell
B.append(r"\node[anchor=west, font=\scriptsize, text=accent2] at (%.3f,%.3f) {refined $=2$, $0$ zeros};" % (lx, YB(0.186)))
B.append(r"\node[anchor=south, font=\small] at (%.3f,%.3f) {(b) The two books of the unused allowance};" % (XOFF + PWB / 2, 5.86))
B.append(r"\end{scope}")

out = [r"\begin{tikzpicture}[x=1cm,y=1cm]", r"\begin{scope}"]
out.extend(A)
out.append(r"\begin{scope}[shift={(8.20,0)}]")
out.extend(B)
out.append(r"\end{tikzpicture}")
(FIG / "hero.tex").write_text("\n".join(out), encoding="utf-8")
print("wrote", FIG / "hero.tex", "width ~", 8.20 + XOFF + PWB + 0.18)
print("xstar =", xstar, " gABC(0) =", gABC(0), " gABC(4) =", gABC(4))
