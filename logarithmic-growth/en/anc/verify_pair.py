#!/usr/bin/env python3
"""Independent checks for G_286 and G_466 (Python >= 3.9, standard library).

  python3 verify_pair.py
  python3 verify_pair.py main.tex [../ja/main.tex]

The first command derives the two group patterns and tests the finite
premises of the induction. It also checks a prefix by a separate forward
recurrence. Optional TeX inputs additionally test the actual numeric tables.
The source parser targets the manuscript layout, not arbitrary LaTeX.
Changing formatting may require updating the parser.

These tests complement the mathematical proof. They do not turn a finite
prefix into a proof by extrapolation or check the manuscript's prose.
"""
import hashlib
import re
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path
from types import SimpleNamespace

# (take all, leave one, leave two)
RULES = {
    286: ([1, 8, 9, 10, 11, 12, 16, 28, 32, 42, 128, 132, 276, 282, 286],
          [1, 11, 13, 20, 21, 60], [107, 115]),
    466: ([1, 2, 3, 6, 7, 10, 16, 24, 26, 34, 38, 42, 68, 194, 198,
           202, 460, 462, 466],
          [1, 7, 13, 32, 33, 45, 96], [199, 203]),
}
LAGS = {286: (117, 119), 466: (215, 225)}


def req(ok, msg="check failed"):
    if not ok:
        raise RuntimeError(msg)


def mex(options):
    return next(z for z in range(len(options) + 1) if z not in options)


def play(rules, limit):
    """Mark future parents of n as n becomes available. In a split n is
    the larger child; a=n is allowed. No child has size zero.
    """
    take, one, two = rules
    opts = [set() for _ in range(limit + 1)]
    for h in take:
        if 0 < h <= limit:
            opts[h].add(0)
    g = [0]
    for n in range(1, limit + 1):
        value = mex(opts[n])
        g.append(value)
        for h in one:
            if n + h <= limit:
                opts[n + h].add(value)
        for h in two:
            for a in range(1, min(n, limit - n - h) + 1):
                opts[n + a + h].add(value ^ g[a])
    return g


def derive(K):
    """Derive the background from the 6th row of the split-free prefix.
    Derive C and V from two rounds of actual sums of exceptional sites.
    Values U[x], W2[x], W3[x] below only store the two least significant bits.
    """
    take, one, two = RULES[K]
    literal = Path(__file__).with_name("game%d.octal" % K).read_text(encoding="ascii").strip()
    expected = "0." + "".join(str(sum(1 << j for j in range(3) if h in RULES[K][j]))
                               for h in range(1, K + 1))
    req(expected == literal, "digit string disagrees with the move sets")
    bits = set(take + one + two)
    req(min(bits) > 0 and max(bits) == K and len(bits) == (21 if K == 286 else 26))
    d = min(two)
    delta = {h - d for h in two}
    z = max(delta)
    req(len(delta) == 2 and all(h % 2 for h in two))
    R = min(h for h in one if h % 2 == 0)
    P = 2 * R
    req({h for h in one if h % 2 == 0} == {R, 3 * R})
    L = 132 if K == 286 else 225
    req(max(one) <= L and 6 * R <= L)
    g = play((take, one, []), L)

    def B(s):
        q, r = divmod(s - d - 1, R)
        return g[5 * R + r + 1] ^ (0 if q % 2 else 2)

    req(all(0 <= B(s) < 4 and B(s) % 2 == (s - d) % 2
            and B(s + R) == B(s) ^ 2 and B(s + P) == B(s) for s in range(P)))
    U = {n + d: g[n] - 4 for n in range(1, L + 1) if g[n] >= 4}
    A = {n + d: g[n] for n in range(1, L + 1) if g[n] < 4 and g[n] != B(n + d)}
    req(all(v in (0, 1) and x % 2 for x, v in U.items()))
    req(all(v == 2 and (x - d) % 2 == 0 and B(x) == 0 for x, v in A.items()))
    req(L - d - 1 < min(U) - d and L + d - max(one) >= max(A))
    req(2 * min(U) > L + d)

    def step(X, extra):
        # All same-group XORs, including equal pairs.
        low = defaultdict(set)
        for x, y, h in product(X, X, delta):
            low[x + y + h].add(X[x] ^ X[y])
        hits = {m for m, opts in low.items() if B(m) in opts}
        sites = sorted(hits | extra)
        new = {}
        for m in sites:
            new[m] = mex({new[m - h] for h in one if m - h in new})
            req(new[m] < 4)
            # Witnesses for all four labels of this earlier group.
            labels = set()
            for x, h in product(X, delta):
                y = m - x - h
                if y in X:
                    continue
                req(max(A) < y < min(sites))
                if X is not U:
                    req(y > max(U))
                labels.add(X[x] ^ B(y))
            req(labels == set(range(4)))
        return new

    extra = {n + d for n in take if n > L and B(n + d) == 0}
    W2 = step(U, extra)
    W3 = step(W2, set())
    C = min(W3) - min(W2)
    req(C > 0 and C % R == 0 and W3 == {x + C: v for x, v in W2.items()})
    V = {x - C: f for x, f in W2.items()}
    a, b = min(V), max(V)
    w = b - a
    req(C + a > L + d and w < min(P, d + 1))
    req(C + a - max(U) - z > max(A))
    req(C - w - z > max(max(U), b) and C + a > w)
    req(min(W2) - max(U) > max(one) and C - w > max(one))
    req(C + max(max(U), C // 2) + 8 < 2 * C - 17)
    req(-17 <= a <= b <= 0 and w == 13 and z <= 8 and w + z <= 21)
    req(all(x - P not in U for x in U if x + R > L + d))
    lag1, lag2 = LAGS[K]
    gap = lag2 - lag1
    req(0 < gap < min(min(W2) - max(U), C - w))
    req(all(x + gap not in X for X in (U, V) for x in X))
    req(0 < lag1 < lag2 <= L)
    for lag in (lag1, lag2):
        req(0 < lag - max(two) <= lag - d < min(U) - d)
        req([g[lag - h] for h in two] == [2, 0])

    def G(n):
        if n <= L:
            return g[n]
        m = n + d
        k, c = 2, C
        while c + a <= m:
            if m - c in V:
                return 4 * k + V[m - c]
            k, c = k + 1, 2 * c
        return B(m)

    stop = max(W3) - d + 17
    actual = play(RULES[K], stop)
    req(all(value == G(n) for n, value in enumerate(actual)))
    zeros = [n for n in range(1, max(W2) - d + 1) if B(n + d) == 0 and G(n) > 0]
    late = [t for t in V if B(t) == 0]
    if K == 286:
        req(zeros == [8, 12, 42, 128, 132, 276, 282, 286])
        req(late == [-17, -11, -7] and C % P == 0)
    else:
        req(zeros == [2, 6, 10, 68, 194, 198, 202, 460, 462, 466] and not late)
        req(all(any((B(s) == 0) != (B(s + p) == 0) for s in range(P))
                for p in range(1, P)))
        no = play((take, one, []), K + P + max(one))
        req(max(no) == 5 and no[K + 1:K + 1 + max(one)] == no[K + 1 + P:])
        req(all((v == 0) == (G(n) == 0) for n, v in enumerate(no)))
        req(all(no[n] == (4 if n in (460, 462, 466) else B(n + d))
                for n in range(L + 1, len(no))))
        for h in two:
            y = h + 262
            single = play((take, one, [h]), 862)
            req(all(v == no[n] if v < 4 else no[n] >= 4
                    for n, v in enumerate(single[:y])))
            req([single[t] for t in (68, 194, 38, 224, 64, 60)] == [4, 5, 4, 0, 2, 2])
            req([n for n in range(1, 262) if single[n] == 5] == [194, 198, 202])
            req({single[y - t] for t in one if single[y - t] < 4} == {0, 2, 3})
            req(not any(single[n] ^ single[262 - n] == 5 for n in range(1, 262)))
            req(all(single[y - t] != 5 for t in one) and single[y] == 5)
            req(single[862 - h - y] == 5 and G(862) == 0 and single[862] > 0)
            if h == 199:
                req(single[38] ^ single[223] == 5 and single[460] != 5)
        exceptional = {x - d for x in set(A) | set(U)} | {460, 462, 466}
        req(not any(x - y in (12, 20, 44) for x, y in product(exceptional, repeat=2)))
    print("G_%d: C=%d, offsets=%s; identities and direct test to %d PASS"
          % (K, C, list(V), stop))
    return SimpleNamespace(K=K, L=L, C=C, R=R, U=U, A=A, B=B, G=G, V=V, d=d,
                           take=take, one=one, two=two, W2=W2)


A, B = derive(286), derive(466)


def nums(line):
    return list(map(int, re.findall(r'-?\d+', line)))


def tab(line):
    return line.split('\\\\')[0].split('&')


def check_tables(tex):
    """Read the numbers as printed in one TeX source."""
    lines = [line.strip() for line in tex.splitlines()]

    def matching(pattern):
        return [tab(s) for s in lines if re.search(pattern, s)]

    rows = matching(r'^(?:\\\(\\game[AB]\\\))?&\$-?\d+\$&')
    req(len(rows) == 13, 'witness table shape')
    count = 0
    for x, block in [(A, rows[:6]), (B, rows[6:])]:
        e = max(x.two) - x.d
        for t, cols in zip(sorted(x.V), block):
            req(len(cols) == 11 and nums(cols[1]) == [t], (cols, t))
            for origin, W, offset in [(2, x.U, x.C), (6, x.V, 0)]:
                for label in range(4):
                    cell = cols[origin + label]
                    loc, = nums(cell)
                    h = e if '*' in cell else 0
                    mate = offset + t - loc - h
                    req(loc in W and mate not in W and W[loc] ^ x.B(mate) == label,
                        ('incorrect witness', x.K, t, label, cell, mate))
                    if offset:
                        req(max(x.A) < mate < min(x.W2))
                    else:
                        req(abs(mate) <= 21)
                    count += 1
            labels = {x.V[t - h] for h in x.one if t - h in x.V}
            req(nums(cols[-1]) == sorted(labels) and mex(labels) == x.V[t],
                ('local', x.K, t))
    print('  %d high witnesses and 13 local sets PASS' % count)

    parity = matching(r'&[0-3]&\\\(-?\d+')
    req(len(parity) == 6, 'parity table shape')
    for x, block in [(A, parity[:2]), (B, parity[2:])]:
        for z, cells in enumerate(block):
            sums = {i + j + h - x.d for i, j, h in product(x.V, x.V, x.two)
                    if x.V[i] ^ x.V[j] == z and (i + j + h - x.d + z) % 2 == 1}
            req([z] == nums(cells[1]) and nums(cells[2]) == sorted(sums)
                and nums(cells[3]) == sorted(s for s in sums if x.B(s) == z),
                ('parity list', x.K, z))
    initial = matching(r'^\\game[AB]&-\d')
    req(len(initial) == 2)
    for x, row in zip([A, B], initial):
        takeoffs = [h + x.d - x.C for h in x.take if h > x.L and x.B(h + x.d) == 0]
        hits = {i + j + h - x.d - x.C for i, j, h in product(x.U, x.U, x.two)
                if x.U[i] ^ x.U[j] == x.B(i + j + h - x.d)}
        req(nums(row[1]) == takeoffs and nums(row[2]) == sorted(hits))
        req(set(takeoffs) | hits == set(x.V))
    print('  parity lists, retained sums, terminal and group-1 hits PASS')

    keys = [r'd-\sigma,\D', r'R,\ C-2\sigma', 'E', r'A-\sigma',
            r'U_0-\sigma', r'U_1-\sigma', 'V', r'f_t,\ t\in V']
    for column, x, letter in [(1, A, 'A'), (2, B, 'B')]:
        data = [[x.d, 0, x.two[1] - x.d], [x.R, x.C],
                [r for r in range(1, x.R + 1) if x.B(r + x.d) & 2],
                sorted(x.A), [u for u in sorted(x.U) if x.U[u] == 0],
                [u for u in sorted(x.U) if x.U[u] == 1],
                list(x.V), list(x.V.values())]
        for key, expected in zip(keys, data):
            line, = [s for s in lines if s.startswith('\\(' + key + '\\)&')]
            req(nums(tab(line)[column]) == expected, ('game data', key))
        frag = tex.split('label{eq:rules' + letter + '}')[1].split('\\end{equation}')[0]
        for i, actual in enumerate([x.take, x.one, x.two]):
            key = 'D_' + str(i) + ('&=\\{' if i != 2 else '=\\{')
            raw = frag.split(key)[1].split('\\}')[0]
            req(nums(raw) == actual, ('rules', letter, i))
    both = matching(r'^\\game[AB]&\d{3}&\d{3}&\(')
    req(len(both) == 2)
    for x, c in zip([A, B], both):
        req((int(c[1]), int(c[2])) == LAGS[x.K])
        for j, lag in enumerate(LAGS[x.K]):
            req(nums(c[3 + j]) == [x.G(lag - h) for h in x.two] == [2, 0])
    print('  game rules, parameters, coefficients and low donors PASS')

    special = matching(r'^[0-9,]+&[0-9,]+&(?:0,1,6|2)&[02]&')
    req(len(special) == 2)
    for col, x in enumerate([A, B]):
        for row in special:
            for r in nums(row[col]):
                indices = [q * x.R + r for q in range(7)]
                req(nums(row[2]) == [q for q, n in enumerate(indices) if n in x.take])
                req([int(v) for v in row[3:]] == [x.G(n) for n in indices])
    exc, = matching(r'^n&21&43&53&')
    alt, = matching(r'^\\text\{.*&1,11&21,13&1,13&11,13')
    req(len(exc) == len(alt) == 5)
    pairs = {n: nums(alt[col]) for col in range(1, 5) for n in nums(exc[col])}
    for x in (A, B):
        limit = 220 if x is A else 638
        take = x.take[:-3] if x is A else x.take
        g = play((take, x.one, []), limit)
        req(all(g[n] == x.G(n) for n in range(x.L + 1)))
        for n in range(1, limit + 1):
            def opts(*rem):
                req(all(h in x.one for h in rem))
                return {g[n - h] for h in rem if h < n}

            if n <= x.R:
                if n % 2:
                    if x is A:
                        req(n in [1, 9, 11] or 0 in opts(11 if n in [13, 17] else 1))
                    else:
                        other = {11: 7, 25: 7, 27: 7, 17: 13}
                        req(n in [1, 3, 7] or 0 in opts(other.get(n, 1)))
                    req(g[n] == 1)
                else:
                    req(1 in opts(1) and g[n] == 2 * (n in x.take))
                continue
            if n % 2 == 0:
                req(opts(1, x.R + 1) == {1, 3})
                req(all(g[n - h] in (1, 3) for h in x.one if h < n and h % 2))
                continue
            req(opts(x.R, 3 * x.R) == {g[n] ^ 2})
            if x is A:
                req(opts(*pairs.get(n, (1, 21))) == {0, 2}, ('A odd', n))
            elif n <= 45:
                special_pair = {33: (1, 7), 35: (7, 33), 39: (7, 33), 43: (13, 33)}
                req(opts(*special_pair.get(n, (1, 33))) == {0, 2}, ('B odd', n))
            else:
                req(opts(1, 33) == {0, 2} or opts(13, 45) == {0, 2}, ('B late', n))
    print('  exceptional columns and initial calculation PASS')

    req(A.B(148) == 1 and A.B(-13) == 2)
    req(B.B(32 + B.d) == 0 and B.B(64 + B.d) == 2)
    req(all(B.B(B.C + t) == (0 if t in [-13, -11, -7] else 1) for t in B.V))
    req(B.G(862) == 0 and B.G(6) == 2)
    for x, letter in [(A, 'A'), (B, 'B')]:
        fig, = [s for s in lines if '/{\\(\\game' + letter + '\\)}/{' in s]
        got = [tuple(map(int, row)) for row in re.findall(r'(-?\d+)/(\d+)/(\d+)', fig)]
        want = [(t, x.B(2 * x.C + t), x.G(2 * x.C + t - x.d)) for t in x.V]
        req(got == want, ('figure', letter, got, want))
    print('  background examples and all 13 plotted pairs PASS')


if __name__ == '__main__':
    for name in sys.argv[1:]:
        raw = Path(name).read_bytes()
        print(Path(name).name, hashlib.sha256(raw).hexdigest())
        check_tables(raw.decode('utf8'))
