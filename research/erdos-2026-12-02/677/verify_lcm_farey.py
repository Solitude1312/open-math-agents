"""Independent Farey-interval check for the bounded search on Erdős 677."""
from fractions import Fraction
from math import gcd, lcm, prod
import sys


def positive_ratios(k):
    """Actual one-interval defects modulo each prime power, then take quotients."""
    values = {1}
    for p in range(2, k):
        if any(p % q == 0 for q in range(2, p)):
            continue
        power = p
        while p * power < k:
            power *= p
        factors = set()
        for start in range(power):
            entries = range(start + 1, start + k + 1)
            value = prod(entries) // lcm(*entries)
            factor = 1
            while value % p == 0:
                value //= p
                factor *= p
            factors.add(factor)
        values = {a * b for a in values for b in factors}
    return sorted({Fraction(a, b) for a in values for b in values if a > b})


def root_floor(value, k):
    low, high = 0, 1 << ((value.bit_length() + k - 1) // k)
    while high - low > 1:
        m = (high + low) // 2
        if m**k <= value:
            low = m
        else:
            high = m
    return high if high**k <= value else low


def floor_and_next(top, bottom, order):
    """Consecutive Farey terms bracketing top/bottom, including an exact lower end."""
    a, b = top // bottom, 1
    c, d = a + 1, 1
    while b + d <= order:
        left_gap = b * top - a * bottom
        right_gap = c * bottom - d * top
        if left_gap >= right_gap:
            jumps = min((order - b) // d, left_gap // right_gap)
            a, b = a + jumps * c, b + jumps * d
        elif left_gap:
            jumps = min((order - d) // b, (right_gap - 1) // left_gap)
            c, d = c + jumps * a, d + jumps * b
        else:
            jumps = (order - d) // b
            c, d = c + jumps * a, d + jumps * b
    return a, b, c, d


def window_fractions(lower, upper, dmin, dmax):
    a, b, c, d = floor_and_next(lower.numerator, lower.denominator, dmax)
    if b >= dmin and a * lower.denominator == b * lower.numerator:
        yield a, b
    while c * upper.denominator <= d * upper.numerator:
        if d >= dmin:
            yield c, d
        t = (dmax + b) // d
        a, b, c, d = c, d, t * c - a, t * d - b


def scan(k, bound):
    shifts = tuple(range(1 - k, k, 2))

    def polynomial(t):
        return prod(t + s for s in shifts)

    ratios = positive_ratios(k)
    checked, equal = 0, []
    # If X < 2k, Y/X < alpha < k. Directly check every possible later interval.
    for n in range(k):
        x = 2 * n + k + 1
        if x >= 2 * k:
            break
        for m in range(n + k, k * x):
            if lcm(*range(n + 1, n + k + 1)) == lcm(*range(m + 1, m + k + 1)):
                equal.append((n, m))
    scale = 4 * bound**2
    for ratio in ratios:
        A, B = ratio.as_integer_ratio()
        t = root_floor(A * scale**k // B, k)
        lower_root, upper_root = Fraction(t, scale), Fraction(t + 1, scale)
        error = Fraction(2 * (k**2 - 1), 9) * (upper_root - 1 / upper_root)
        denominator = 1
        while denominator <= bound:
            upper_den = min(2 * denominator - 1, bound)
            lower = max(Fraction(1), lower_root - error / denominator**2)
            for u, v in window_fractions(lower, upper_root, denominator, upper_den):
                if u <= v or B * u**k >= A * v**k:
                    continue
                # The original integer ratio differs by <= error / (g*v)^2.
                sep = lower_root - Fraction(u, v)
                if sep > 0 and sep * v**2 > error:
                    continue
                checked += 1
                gmin = max((2 * k + v - 1) // v, (2 * k + u - v - 1) // (u - v))
                gmax = bound // v
                if gmin > gmax:
                    continue
                # A necessary ratio condition at the left endpoint usually suffices.
                def compare(g):
                    return B * polynomial(g * u) - A * polynomial(g * v)
                if compare(gmin) < 0:
                    continue
                if k % 2 == 0:
                    # Reduction of the even polynomial mod g^2, independent of u and v.
                    from math import isqrt
                    gmax = min(gmax, isqrt(abs((A - B) * polynomial(0))))
                if gmin > gmax or compare(gmax) > 0:
                    continue
                lo, hi = gmin, gmax
                while lo < hi:
                    mid = (lo + hi) // 2
                    if compare(mid) > 0:
                        lo = mid + 1
                    else:
                        hi = mid
                if compare(lo) or (lo * u - k - 1) % 2 or (lo * v - k - 1) % 2:
                    continue
                n, m = (lo * v - k - 1) // 2, (lo * u - k - 1) // 2
                if lcm(*range(n + 1, n + k + 1)) == lcm(*range(m + 1, m + k + 1)):
                    equal.append((n, m))
            denominator *= 2
    print(f"k={k} X<={bound} ratios={len(ratios)} reduced_candidates={checked} collisions={equal}", flush=True)


def check_intervals():
    from random import Random
    rng = Random(677)
    for i in range(300):
        lower = Fraction(rng.randrange(100), rng.randrange(1, 25))
        upper = lower + Fraction(rng.randrange(20), rng.randrange(1, 25))
        dmin = rng.randrange(1, 8)
        dmax = rng.randrange(dmin, 32)
        expected = {(a, b) for b in range(dmin, dmax + 1)
                    for a in range(-(-b * lower.numerator // lower.denominator),
                                   b * upper.numerator // upper.denominator + 1)
                    if gcd(a, b) == 1}
        assert expected == set(window_fractions(lower, upper, dmin, dmax))
    print("300 Farey interval checks passed", flush=True)


if __name__ == "__main__":
    check_intervals()
    power, *lengths = map(int, sys.argv[1:])
    for k in lengths:
        scan(k, 10**power)
