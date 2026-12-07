"""Empirical Schoning randomized 3-SAT walk ((4/3)^n) vs 2^n exhaustive search reproduction (Step 3)."""
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def eval_clauses(clauses, assign):
    for c in clauses:
        ok = False
        for lit in c:
            v = abs(lit) - 1
            val = assign[v]
            if (lit > 0 and val) or (lit < 0 and not val):
                ok = True
                break
        if not ok:
            return False, c
    return True, None


def schoning_walk(clauses, n, rng, max_steps=400):
    assign = [rng.choice([False, True]) for _ in range(n)]
    for step in range(1, max_steps + 1):
        ok, bad = eval_clauses(clauses, assign)
        if ok:
            return True, step
        lit = rng.choice(bad)
        v = abs(lit) - 1
        assign[v] = not assign[v]
    return False, max_steps


def main():
    t0 = time.perf_counter()
    rng = random.Random(2001)  # Impagliazzo-Paturi ETH year
    rows = []
    for n in (10, 14, 18):
        # Plant a known satisfying assignment with critical-density random clauses (m = 4.26*n)
        secret = [rng.choice([False, True]) for _ in range(n)]
        m = round(4.26 * n)
        clauses = []
        while len(clauses) < m:
            vs = rng.sample(range(1, n + 1), 3)
            c = [v if rng.random() < 0.5 else -v for v in vs]
            if any((lit > 0 and secret[abs(lit) - 1]) or (lit < 0 and not secret[abs(lit) - 1]) for lit in c):
                clauses.append(c)

        # Measure Schoning restarts/flips needed
        flips = 0
        restarts = 0
        found = False
        while not found:
            restarts += 1
            ok, st = schoning_walk(clauses, n, rng, max_steps=3 * n)
            flips += st
            if ok:
                found = True

        brute_worst = 1 << n
        schoning_bound = round((4.0 / 3.0) ** n, 1)
        rows.append({
            "n": n,
            "m": m,
            "schoning_restarts": restarts,
            "schoning_flips": flips,
            "theory_4_3_n": schoning_bound,
            "brute_2_n": brute_worst,
        })

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "ETH",
        "schoning_vs_brute": rows,
        "new_idea_probe": {
            "idea": "Benchmark Schoning (4/3)^n random walk vs 2^n exhaustive 3-SAT to inspect the c > 0 in 2^(c*n) ETH exponent floor",
            "failure_source": "Schoning & PPSZ shrink the exponent base from 2^n toward ~1.307^n, yet stay strictly exponential 2^(Omega(n)); claimed 2^(o(n)) fall-2026 Lean proofs lack external confirmation against actual ETH.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
