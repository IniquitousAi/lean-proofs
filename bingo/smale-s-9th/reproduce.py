"""Empirical Klee-Minty simplex worst-case pivot count (2^d - 1) reproduction (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def simplex_klee_minty(d: int):
    """Run exact Dantzig pivot-rule Simplex on d-dimensional Klee-Minty cube:
    max sum_{j=1}^d 2^{d-j} x_j
    s.t. 2 sum_{j=1}^{i-1} 2^{i-j} x_j + x_i <= 5^i   (i = 1..d), x >= 0.
    """
    # Tableau has d rows (constraints) + 1 objective row, d original + d slack + 1 RHS columns
    total_vars = 2 * d
    tab = []
    for i in range(1, d + 1):
        row = [0.0] * (total_vars + 1)
        for j in range(1, i):
            row[j - 1] = float(2 ** (i - j + 1))
        row[i - 1] = 1.0
        row[d + i - 1] = 1.0
        row[-1] = float(5 ** i)
        tab.append(row)

    # Objective row (negated reduced costs for maximization)
    obj = [0.0] * (total_vars + 1)
    for j in range(1, d + 1):
        obj[j - 1] = -float(2 ** (d - j))
    tab.append(obj)

    pivots = 0
    while True:
        # Dantzig rule: pick most negative reduced cost in objective row
        enter = min(range(total_vars), key=lambda c: tab[-1][c])
        if tab[-1][enter] >= -1e-9:
            break
        # Minimum ratio test
        leave = None
        best_ratio = float("inf")
        for r in range(d):
            a = tab[r][enter]
            if a > 1e-12:
                ratio = tab[r][-1] / a
                if ratio < best_ratio:
                    best_ratio = ratio
                    leave = r
        assert leave is not None, "Unbounded LP"
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(d + 1):
            if r != leave:
                factor = tab[r][enter]
                if factor != 0.0:
                    tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(total_vars + 1)]
        pivots += 1
        if pivots > (1 << (d + 2)):
            raise RuntimeError("Pivot limit exceeded")

    return pivots, tab[-1][-1]


def main():
    t0 = time.perf_counter()
    rows = []
    for d in range(3, 8):
        pivots, opt = simplex_klee_minty(d)
        expected = (1 << d) - 1
        assert pivots == expected, f"Expected {expected}, got {pivots} for d={d}"
        assert abs(opt - float(5 ** d)) < 1e-6
        rows.append({"d": d, "pivots": pivots, "expected_2d_minus_1": expected, "opt_value": int(round(opt))})

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Smale's 9th",
        "klee_minty_rows": rows,
        "new_idea_probe": {
            "idea": "Execute exact Dantzig Simplex on deformed Klee-Minty cubes d=3..7 to measure exponential 2^d-1 vertex visits vs polynomial polyhedral diameter",
            "failure_source": "Simplex visits all 2^d-1 vertices on Klee-Minty while IPMs still scale with matrix bit-size/condition number log(chi_bar); Nov 2026 strongly-polynomial LP preprint only machine-checked part of its claim externally.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
