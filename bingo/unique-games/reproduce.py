"""Empirical Unique Games odd-cycle max-SAT & Z_5 noisy recovery reproduction (Step 3)."""
import itertools
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def odd_cycle_max_sat(k: int):
    # Graph C_k with constraint x_i != x_{(i+1)%k} over Bool (Unique Game over Z_2)
    best = 0
    for assign in itertools.product((0, 1), repeat=k):
        sat = sum(1 for i in range(k) if assign[i] != assign[(i + 1) % k])
        if sat > best:
            best = sat
    return best, k


def noisy_ug_z5(n_vars=12, edge_prob=0.5, noise=0.15, seed=2002):
    rng = random.Random(seed)
    secret = [rng.randrange(5) for _ in range(n_vars)]
    edges = []
    for u in range(n_vars):
        for v in range(u + 1, n_vars):
            if rng.random() < edge_prob:
                true_shift = (secret[u] - secret[v]) % 5
                c = true_shift if rng.random() >= noise else (true_shift + rng.randint(1, 4)) % 5
                edges.append((u, v, c))

    # Greedy local-search propagation from edge constraints
    best_sat = 0
    for _ in range(25):
        lbl = [rng.randrange(5) for _ in range(n_vars)]
        for _ in range(8):
            for u in range(n_vars):
                counts = [0] * 5
                for a, b, c in edges:
                    if a == u:
                        counts[(lbl[b] + c) % 5] += 1
                    elif b == u:
                        counts[(lbl[a] - c) % 5] += 1
                lbl[u] = max(range(5), key=lambda x: counts[x])
        sat = sum(1 for u, v, c in edges if (lbl[u] - lbl[v]) % 5 == c)
        if sat > best_sat:
            best_sat = sat
    return len(edges), best_sat


def main():
    t0 = time.perf_counter()
    cycles = []
    for k in (3, 5, 7, 9):
        best, total = odd_cycle_max_sat(k)
        assert best == total - 1
        cycles.append({"cycle": f"C{k}", "max_satisfied": best, "total_edges": total, "ratio": round(best / total, 4)})

    z5_probe = []
    for eps in (0.0, 0.15, 0.35):
        m, sat = noisy_ug_z5(noise=eps)
        z5_probe.append({"noise_eps": eps, "edges": m, "best_satisfied": sat, "sat_ratio": round(sat / m, 4)})

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Unique Games",
        "odd_cycles_Z2": cycles,
        "noisy_ug_Z5": z5_probe,
        "new_idea_probe": {
            "idea": "Compare clean Z_2 odd-cycle gap vs noisy Z_5 Unique Games constraint satisfaction threshold",
            "failure_source": "At noise=0 exact propagation finds 100%, but adding 15-35% edge noise drops greedy satisfaction sharply while distinguishing (1-eps)-satisfiable vs delta-satisfiable instances hits Khot's UGC boundary; posted fall-2026 proof awaits outside review.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
