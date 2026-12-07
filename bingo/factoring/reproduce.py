import json
import math
import pathlib
import random
import time

OUT_PATH = pathlib.Path(__file__).with_name("output.json")

def pollard_rho_classic(n: int, seed: int = 2, c: int = 1):
    x, y, d, iters = seed, seed, 1, 0
    f = lambda v: (v * v + c) % n
    while d == 1:
        x = f(x)
        y = f(f(y))
        d = math.gcd(abs(x - y), n)
        iters += 1
        if iters > 5_000_000:
            return None, iters
    return (d if 1 < d < n else None), iters

def brent_batch_gcd(n: int, seed: int = 2, c: int = 1, m: int = 128):
    # Hybrid idea: Brent cycle detection + batched product modulo n reducing gcd calls by ~m-fold
    if n % 2 == 0:
        return 2, 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % p == 0:
            return p, 0
    y, r, q, g, iters = seed, 1, 1, 1, 0
    f = lambda v: (v * v + c) % n
    while g == 1:
        x = y
        for _ in range(r):
            y = f(y)
            iters += 1
        k = 0
        while k < r and g == 1:
            ys = y
            lim = min(m, r - k)
            for _ in range(lim):
                y = f(y)
                q = (q * abs(x - y)) % n
                iters += 1
            g = math.gcd(q, n)
            k += m
        r *= 2
        if iters > 5_000_000:
            return None, iters
    if g == n:
        while True:
            ys = f(ys)
            iters += 1
            g = math.gcd(abs(x - ys), n)
            if g > 1:
                break
    return (g if 1 < g < n else None), iters

def fermat_diff_squares(n: int, max_steps: int = 200_000):
    a = math.isqrt(n)
    if a * a < n:
        a += 1
    for step in range(max_steps):
        b2 = a * a - n
        b = math.isqrt(b2)
        if b * b == b2:
            return a - b, a + b, step
        a += 1
    return None, None, max_steps

def main():
    # Genuine 48-bit & 60-bit hard semiprimes (no small factors)
    cases = [
        ("48bit", 16777259, 16777289),
        ("60bit", 1073741827, 1073741909),
    ]
    rows = []
    for name, p, q in cases:
        n = p * q
        t0 = time.perf_counter()
        f_rho, it_rho = pollard_rho_classic(n)
        dt_rho = (time.perf_counter() - t0) * 1000

        t1 = time.perf_counter()
        f_brent, it_brent = brent_batch_gcd(n)
        dt_brent = (time.perf_counter() - t1) * 1000

        assert f_rho in (p, q) and n % f_rho == 0
        assert f_brent in (p, q) and n % f_brent == 0
        rows.append({
            "case": name,
            "bits": n.bit_length(),
            "N": n,
            "p": p,
            "q": q,
            "classic_rho_ms": round(dt_rho, 2),
            "classic_rho_iters": it_rho,
            "brent_batch_ms": round(dt_brent, 2),
            "brent_batch_iters": it_brent,
            "speedup": round(dt_rho / max(dt_brent, 1e-6), 2),
        })

    # Verify Fermat difference-of-squares witness
    f1, f2, fsteps = fermat_diff_squares(91 * 65)
    assert f1 * f2 == 5915
    res = {
        "card": "Factoring",
        "reproductions": rows,
        "fermat_witness": {"N": 5915, "factors": [f1, f2], "steps": fsteps},
        "new_idea": "Small-prime wheel + Brent batch-GCD m=128 cycle detection vs classic Floyd rho",
        "failure_source": "Pollard/Brent O(N^1/4) and GNFS subexponential L_N[1/3] remain computationally infeasible at RSA-2048",
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
