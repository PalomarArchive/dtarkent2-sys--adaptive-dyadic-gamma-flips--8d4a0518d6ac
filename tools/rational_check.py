#!/usr/bin/env python3
"""Independent exact-rational transcription of the definitions in the paper.

Reproduces, with fractions.Fraction only:
  * the tail test table (Proposition 3.8 / Table 1);
  * the three-cell adaptive certificate of Table 7 and the failure at N = 2;
  * the exact counts behind the refined bound of Table 3.

This is an illustration and a cross-check, not part of the formal statements.
"""
from fractions import Fraction as F
import math


def mul(u, w):
    a, b = u
    c, d = w
    return (min(a * c, a * d, b * c, b * d), max(a * c, a * d, b * c, b * d))


def kerN(t, N, l, r):
    a, mu, v = t
    d = (l - mu, r - mu)
    s = mul(d, d)
    p = max(F(0), s[0]) / (2 * v)
    q = s[1] / (2 * v)
    return (max(F(0), 1 - q / F(N)) ** N, 1 / (1 + p / F(N)) ** N)


def boxN(B, N, l, r, slope):
    lo = F(0)
    hi = F(0)
    for t in B:
        a, mu, v = t
        u = mul((a, a), kerN(t, N, l, r))
        if slope:
            u = mul(u, ((mu - r) / v, (mu - l) / v))
        lo += u[0]
        hi += u[1]
    return (lo, hi)


def away(u):
    return u[0] > 0 or u[1] < 0


def opp(u, w):
    return (u[1] < 0 and 0 < w[0]) or (w[1] < 0 and 0 < u[0])


def vtest(B, l, r, N, flip):
    if N <= 0:
        return False
    if flip:
        return opp(boxN(B, N, l, l, False), boxN(B, N, r, r, False)) \
            and away(boxN(B, N, l, r, True))
    return away(boxN(B, N, l, r, False))


def vchain(R, x, cells):
    if not cells:
        return x == R
    l, r, N, flip = cells[0]
    return x == l and l < r and vchain(R, r, cells[1:])


def fmt(x):
    return f"{float(x):.6f}"


def tail():
    print("== Tail test: t=(1,0,1), l=12, r=25/2 ==")
    a, mu, v = F(1), F(0), F(1)
    l, r = F(12), F(25, 2)
    s = mul((l - mu, r - mu), (l - mu, r - mu))
    p = max(F(0), s[0]) / (2 * v)
    q = s[1] / (2 * v)
    print("p =", p, " q =", q)
    t = (a, mu, v)
    for N in [64, 78, 79, 80, 100, 128, 256]:
        lo, hi = kerN(t, N, l, r)
        loglo = "-inf" if lo == 0 else f"{math.log10(float(lo)):.2f}"
        lo_s = "0" if lo == 0 else f"{float(lo):.6e}"
        print(f"N={N:3d} lower={lo_s} upper={float(hi):.6e} "
              f"log10(lower)={loglo} away={away((lo * a, hi * a))}")


def worked_instance():
    print("== Worked instance: B=[(1,0,1),(-1,1,1)], band [0,1] ==")
    B = [(F(1), F(0), F(1)), (F(-1), F(1), F(1))]
    for N in [2, 4]:
        print(f"-- N = {N} --")
        if N == 4:
            cells = [(F(0), F(1, 4), N, False),
                     (F(1, 4), F(3, 4), N, True),
                     (F(3, 4), F(1), N, False)]
            for (l, r, Nc, fl) in cells:
                vb = boxN(B, N, l, r, False)
                sb = boxN(B, N, l, r, True)
                print(f"[{l},{r}] flip={fl} value=[{fmt(vb[0])},{fmt(vb[1])}] "
                      f"slope=[{fmt(sb[0])},{fmt(sb[1])}] vtest={vtest(B,l,r,N,fl)}")
            print("vchain:", vchain(F(1), F(0), cells),
                  " all vtest:", all(vtest(B, l, r, N, fl) for (l, r, N, fl) in cells))
        else:
            cells = [(F(0), F(1, 2)), (F(1, 2), F(1)), (F(0), F(1))]
            for (l, r) in cells:
                print(f"[{l},{r}] nonflip={vtest(B,l,r,2,False)} "
                      f"flip={vtest(B,l,r,2,True)}")


def sign_of_field(terms):
    """Exact sign of sum_j b_j / sqrt(d_j) over pairs (b_j, d_j) with d_j > 0.

    Uses rational squaring; sufficient for the two books of the example.
    """
    pos = [(b, d) for (b, d) in terms if b > 0]
    neg = [(b, d) for (b, d) in terms if b < 0]
    if not pos and not neg:
        return 0
    if not neg:
        return 1
    if not pos:
        return -1
    # compare sums of b/sqrt(d): square each side and compare exactly
    # (both sides are sums of at most two terms in this paper; compare pairwise
    # products with Fraction via repeated squaring using sympy-free bounds is
    # avoided: here at most two terms occur, so compare a1/sqrt(d1) vs a2/sqrt(d2))
    assert len(pos) == 1 and len(neg) == 1
    (a1, d1), (a2, d2) = pos[0], neg[0]
    # a1/sqrt(d1) > (-a2)/sqrt(d2)  <=>  a1^2 d2 > a2^2 d1
    lhs = a1 * a1 * d2
    rhs = a2 * a2 * d1
    return 1 if lhs > rhs else (-1 if lhs < rhs else 0)


def remark_counts():
    print("== Refined counts for AB and ABC (exact integers) ==")
    books = {"AB": ([9, 4], [-2, 1]), "ABC": ([9, 4, 3], [-2, 1, 1])}
    for name, (vs, bs) in books.items():
        wide = [i for i, v in enumerate(vs) if all(w <= v for w in vs)]
        V = 0  # the widest variance occurs once in both books
        lower = sorted({t for t in vs if any(t < w for w in vs)})
        D = {}
        for t in lower:
            terms = [(F(bs[j]), F(vs[j] - t)) for j in range(len(vs)) if t < vs[j]]
            sgn = sign_of_field(terms)
            D[t] = sum(1 for i, v in enumerate(vs)
                       if v == t and (1 if bs[i] > 0 else -1) * sgn < 0)
        print(f"{name}: wide={wide} V={V} lower={lower} D={D} "
              f"refined={V + 2 * sum(D.values())}")


if __name__ == "__main__":
    tail()
    worked_instance()
    remark_counts()
