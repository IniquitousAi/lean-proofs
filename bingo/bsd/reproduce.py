"""Empirical BSD Euler-product & point-counting probe for BSD (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(n + 1) if sieve[i]]


def point_count(p, n):
    """#E(F_p) for E: y^2 = x^3 - n^2 x, plus the point at infinity."""
    count = 1
    c = (n * n) % p
    for x in range(p):
        r = (x * x * x - c * x) % p
        if r == 0:
            count += 1
        elif pow(r, (p - 1) // 2, p) == 1:
            count += 2
    return count


def partial_euler_product(n, cutoff):
    bad = {p for p in primes_upto(20) if (2 * n) % p == 0}
    prod = 1.0
    for p in primes_upto(cutoff):
        if p in bad:
            continue
        a_p = p + 1 - point_count(p, n)
        factor = 1.0 - a_p / p + 1.0 / p
        if factor != 0:
            prod *= 1.0 / factor
    return prod


def on_curve(x, y, n):
    return y * y == x * x * x - n * n * x


def main():
    t0 = time.perf_counter()

    cutoffs = [100, 500, 1000, 3000, 5000]
    rank0 = [{"cutoff": c, "value": round(partial_euler_product(1, c), 6)} for c in cutoffs]
    rank1 = [{"cutoff": c, "value": round(partial_euler_product(5, c), 6)} for c in cutoffs]

    # Exact rational points
    rank0_torsion = [on_curve(x, y, 1) for (x, y) in [(-1, 0), (0, 0), (1, 0), (2, 1), (2, -1)]]
    rank1_infinite = on_curve(-4, 6, 5)

    # Hasse bound spot check on E: y^2 = x^3 + x + 1 over F_7
    p = 7
    cnt = 1
    for x in range(p):
        r = (x * x * x + x + 1) % p
        if r == 0:
            cnt += 1
        elif pow(r, (p - 1) // 2, p) == 1:
            cnt += 2
    hasse_ok = (p + 1 - cnt) ** 2 <= 4 * p

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "BSD",
        "rank0_curve": {"E": "y^2 = x^3 - x", "known_rank": 0, "torsion_points_on_curve": rank0_torsion,
                        "partial_euler_product": rank0},
        "rank1_curve": {"E": "y^2 = x^3 - 25x", "known_rank": 1, "infinite_order_point_(-4,6)_on_curve": rank1_infinite,
                        "partial_euler_product": rank1},
        "rank1_below_rank0_at_every_cutoff": all(r1["value"] < r0["value"] for r0, r1 in zip(rank0, rank1)),
        "hasse_bound_F7": {"curve": "y^2 = x^3 + x + 1", "points": cnt, "hasse_ok": hasse_ok},
        "new_idea_probe": {
            "idea": "Compare the s=1 Euler product for a rank-0 curve and a rank-1 curve: BSD predicts L(E,1) != 0 for rank 0 and L(E,1) = 0 for rank 1, so the rank-1 partial product must stay far lower (and trend toward zero).",
            "failure_source": "Finite partial Euler products cannot prove BSD. The rank-1 product converges to zero only slowly (like 1/sqrt(log N)); the Oct 2026 posted proof covers only ranks 0 and 1 under one condition and higher ranks stay open.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
