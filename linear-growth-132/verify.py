"""Regression checks for One splitting digit and three-heap arithmetic.
Python >=3.10, standard library, no command-line arguments. Run without -O.
The manuscript proves the assertions for all sizes. Finite tests here are
intended to detect transcription errors, not to substitute for those proofs.
"""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled; remove -O")
ROOT = Path(__file__).resolve().parent
D0 = {1, 5, 23}
D1 = {5, 7, 9, 12, 15, 43, 45, 84, 108, 132}
W = (2, 0, 2, 4, 0, 2, 0, 4, 2, 0, 2, 4, 5, 4, 0, 4, 5, 4)
RAW = (ROOT / "linear132.octal").read_bytes().decode("ascii")


def h(n):
    if n in (0, 3):
        return 0
    t, r = divmod(n-1, 12)
    r += 1
    if r in (10, 12):
        return W[t % 18]
    return (r % 2) + 2 * ((t % 2) ^ (r in (3, 8)))


def g(j, n):
    a = h(n)
    p = 216*j
    return a + (4*max(0, (n-94)//p) if a >= 4 else 0) + (n in (p-14, p-12))


def mex(opts):
    v = 0
    while v in opts:
        v += 1
    return v


def code(k):
    out = ["0"] * max(132, 216*k-87)
    for weight, steps in [(1, D0), (2, D1), (4, {216*k-87})]:
        for s in steps:
            out[s-1] = str(int(out[s-1])+weight)
    return "".join(out)


def simulate(digits, bound):
    sets = [[i for i, v in enumerate(digits, 1) if int(v) & bit] for bit in (1, 2, 4)]
    a, b, c = sets
    v = [0]
    for n in range(1, bound+1):
        options = {0} if n in a else set()
        options.update(v[n-s] for s in b if s < n)
        for d in c:
            options.update(v[x] ^ v[n-d-x] for x in range(1, (n-d)//2+1))
        v.append(mex(options))
    return v


def game_checks():
    assert RAW == code(1)
    fixed = RAW[:128] + "0" + RAW[129:]
    assert len(RAW) == 132 and RAW[128] == "4" and RAW[-1] == "2"
    hh = simulate(fixed, 5000)
    assert hh == list(map(h, range(5001))) and max(hh) == 5
    assert h(3) == 0 != h(219)
    assert all(h(n) == h(n+216) for n in range(4, 220))
    assert all(any((h(n) == 0) != (h(n+p) == 0) for n in range(4, 220))
               for p in range(1, 216))
    for k in (1, 2, 3, 7):
        p = k*216
        digits = code(k)
        assert sum(c != "0" for c in digits) == 13
        if k > 1:
            assert digits == fixed + "0"*(p-220) + "4"
        bound = p*3+400
        raw = simulate(digits, bound)
        assert raw == [g(k, n) for n in range(bound+1)]
        assert next(n for n, v in enumerate(raw) if v != hh[n]) == p-14
        assert all(min(v, 4) == min(hh[n], 4) for n, v in enumerate(raw))
        assert all(raw[n+p] == raw[n] + 4*(raw[n] >= 4)
                   for n in range(p-11, bound-p+1))
        assert raw[p-12] == 6 and raw[2*p-12] == 9
        for e in range(1, k+2):
            wins = [g(k, n) != g(k, n+216*e) for n in range(p+94, 2*p+94)]
            period = p if e < k else 216
            assert sum(wins) == 16*min(k, e)
            assert all(wins[n] == wins[n % period] for n in range(p))
            assert all(any(wins[n] != wins[(n+q) % period] for n in range(period))
                       for q in range(1, period) if period % q == 0)
        n = p-14
        for pos in ((n, 154), (n, 46, 1)):
            xorh, xorg = 0, 0
            for i in pos:
                xorh ^= hh[i]
                xorg ^= raw[i]
            assert xorh == 0 and xorg != 0
        print(f"ordinary recurrence k={k}: n=0..{bound}; first change={p-14}; "
              f"length={len(digits)}, support=13, d={p-87}: PASS")


def test(j, a, b, c):
    assert j >= 1 and min(a, b, c) >= 0
    # Use the heap values, not an arithmetic shortcut.
    return (g(j, 216*a+94) ^ g(j, 216*b+94)) == g(j, 216*c+94)


def div(j, a):
    return test(j, 2*a-1, 2*a, 0)


def two(j, a):
    return g(j, 216*a+94) == g(j, 216*(a+j-1)+94)


def arithmetic_checks():
    count = 0
    for j in range(1, 54):
        for x in range(300):
            assert g(j, 216*x+94) == 4*(1+x//j)
            assert two(j, x) == div(j, x+j) == (x % j == 0)
        for x, y, z in product(range(11), repeat=3):
            assert test(j, j*(4*x), j*(4*y+1), j*(4*z+2)) == ((x ^ y) == z)
            count += 1
    for x, y in product(range(54), repeat=2):
        assert (two(x+1, y) and two(y+1, x)) == (x*y == 0)
    print(f"quotient, two-heap divisibility, zero products and {count} XOR tests: PASS")


def power(q):
    return q >= 2 and test(1, q-2, q-1, 2*q-2)


def cap(b, q):
    j = b-1
    a = q-3*j-1
    return b >= 2 and a >= 0 and power(q) and test(j, a, a+j, 2*a+2*j)


def five_checks():
    for b in range(2, 501):
        for i in range(1, 34):
            q = 1 << i
            assert not cap(b, q) or q <= b*b
        assert cap(b, b*b) == ((b & (b-1)) == 0)
    count = 0
    for x, y in product(range(16), repeat=2):
        X, Y = 2*x+1, 2*y+2
        us = [u for u in range(max(X, Y), X+Y+1) if test(u, X, Y, 2*u)]
        assert us == [max(X, Y)]
        u = us[0]
        v = X+Y-u
        qs = [1 << i for b in range(max(2, (u+1)//2), u+1)
              for i in range(1, 18) if cap(b, 1 << i)]
        assert qs
        for z in range(512):
            Z = 4*z+4*x+2*y+2
            holds = (Z <= 4*max(qs) and div(4*u, 4*Z) and div(4*u+1, 4*Z+v))
            assert holds == (x*y == z)
            count += 1
    print(f"quadratic cap b=2..500 and {count} five-atom multiplication tests: PASS")


def shift_checks():
    count = 0
    for A in range(1, 9):
        for B in range(A+1, A+8):
            for D in range(B+1, 2*B):
                for a, b, c, d, old in product(range(2), repeat=5):
                    eq = A*(D*a-B*c-(D-B)*old)+B*D*(b-d)
                    assert (eq == 0) == (a == c == old and b == d)
                    count += 1
    for A, B, D in ((1, 2, 3), (6, 15, 22), (4, 5, 9)):
        H = 1 << ((A+B)*(A+D)).bit_length()
        for w in range(1, 4):
            T = H**w
            for i, j in product(range(1, 5), repeat=2):
                eq = (A*T+D)*(A*H**i+B) == (A*T+B)*(A*H**j+D)
                assert eq == (i == j == w)
            for x in list(range(101)) + [T**4+T-1, T**5-1]:
                u = H.bit_length()-1
                mask = (H**(x.bit_length()+1)-1)//(H-1)
                beta = [(x >> i) & mask for i in range(u)]
                assert sum(b << i for i, b in enumerate(beta)) == x
                assert all((A*T+D)*(A*T*b+B*b) == (A*T+B)*(A*T*b+D*b) for b in beta)
    print(f"affine shift: {count} local implications, synchronisation and sparse lift: PASS")


def packed_checks():
    count = 0
    for T in (4, 8, 16, 32, 64, 128):
        for x, y in product(range(T//2), repeat=2):
            h = max(1, x.bit_length())
            Q = T**h
            M = (Q-1)//(T-1)
            def pack(f):
                return sum(f(i)*T**i for i in range(h))
            A = pack(lambda i: x >> i)
            D = A//T
            R = pack(lambda i: (x >> i) & 1)
            B = pack(lambda i: y << i)
            C = B & (T*R-R)
            S = pack(lambda i: (x >> i)*(y << i))
            E = S//T
            good = (all(v < Q and (v & (T*M//2)) == 0 for v in (A, D, R, B, C, S, E))
                    and A == x+T*D and A == 2*D+R and (R & M) == R
                    and B == ((2*T*B+y) & (Q-1)) and S == E+C)
            for z in range(T//2):
                assert (good and S == z+T*E) == (x*y == z)
                count += 1
    print(f"packed multiplication: {count} triples on canonical digit witnesses: PASS")


if __name__ == "__main__":
    game_checks()
    arithmetic_checks()
    five_checks()
    shift_checks()
    packed_checks()
