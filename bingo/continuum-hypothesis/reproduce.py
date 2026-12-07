"""Empirical Cantor diagonalization & finite power-set gap reproduction (Step 3)."""
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def main():
    t0 = time.perf_counter()
    rng = random.Random(1963)

    # 1. Cantor diagonal witness against arbitrary candidate enumerations f: {0..n-1} -> {0,1}^n
    diag_checks = []
    for n in (4, 8, 16, 32):
        table = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
        diag = [1 - table[i][i] for i in range(n)]
        diff_indices = [sum(1 for j in range(n) if diag[j] != row[j]) for row in table]
        assert diag not in table and all(d >= 1 for d in diff_indices)
        diag_checks.append({"n": n, "min_hamming_from_table": min(diff_indices), "not_in_table": True})

    # 2. Strict finite cardinality gap |P(S)| = 2^n > n for n = 0..20
    gaps = [{"n": n, "two_pow_n": 1 << n, "gap": (1 << n) - n} for n in range(21)]
    assert all(g["gap"] > 0 for g in gaps)

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Continuum Hypothesis",
        "cantor_diagonal_witnesses": diag_checks,
        "max_finite_gap_n20": gaps[-1],
        "new_idea_probe": {
            "idea": "Verify constructive Cantor anti-diagonal separation alongside ZFC forcing independence barrier",
            "failure_source": "Cantor proves 2^{aleph_0} > aleph_0 cleanly, but ZFC inner models (Godel L gives c=aleph_1) and Cohen forcing extensions (c=aleph_2+) satisfy identical ZFC axioms, leaving 2^{aleph_0} = aleph_1 undecidable without a newly accepted axiom.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
