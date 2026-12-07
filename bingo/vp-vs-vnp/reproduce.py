"""Empirical permanent-vs-determinant gap probe for the VP vs VNP card (Step 3)."""
import itertools
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def perm_det(mat):
    n = len(mat)
    det = 0
    perm = 0
    for cols in itertools.permutations(range(n)):
        prod = 1
        for row, col in enumerate(cols):
            prod *= mat[row][col]
        perm += prod
        # sign of the permutation
        sign = 1
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if cols[i] > cols[j]:
                    inv += 1
        if inv % 2:
            sign = -1
        det += sign * prod
    return perm, det


def det_gf2(mat):
    """Determinant over GF(2): the sign -1 equals +1, so det equals the permanent mod 2."""
    n = len(mat)
    a = [[v % 2 for v in row] for row in mat]
    det = 1
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col]), None)
        if pivot is None:
            return 0
        a[col], a[pivot] = a[pivot], a[col]
        for r in range(n):
            if r != col and a[r][col]:
                for c in range(col, n):
                    a[r][c] ^= a[col][c]
    return det


def main():
    t0 = time.perf_counter()

    ones = []
    for n in range(2, 8):
        mat = [[1] * n for _ in range(n)]
        perm, det = perm_det(mat)
        ones.append({"n": n, "permanent": perm, "determinant": det, "n_factorial": perm})

    rng = random.Random(1206)
    gap = []
    for n in (3, 4, 5, 6):
        zero_det = 0
        total = 200
        max_perm = 0
        for _ in range(total):
            mat = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
            perm, det = perm_det(mat)
            max_perm = max(max_perm, perm)
            if det == 0:
                zero_det += 1
        gap.append({"n": n, "trials": total, "det_zero_fraction": round(zero_det / total, 4),
                    "max_permanent": max_perm})

    gf2 = []
    for n in (2, 3, 4, 5, 6):
        agree = 0
        total = 300
        for _ in range(total):
            mat = [[rng.randint(0, 3) for _ in range(n)] for _ in range(n)]
            perm, _ = perm_det(mat)
            if perm % 2 == det_gf2(mat) % 2:
                agree += 1
        gf2.append({"n": n, "trials": total, "perm_equals_det_mod_2": agree == total})

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "VP vs VNP",
        "all_ones_matrices": ones,
        "random_0_1_cancellation": gap,
        "gf2_permanent_equals_determinant": gf2,
        "new_idea_probe": {
            "idea": "Test the algebraic reason VP vs VNP is hard: determinant cancels duplicate rows, permanent does not, and over GF(2) the sign vanishes so permanent = determinant.",
            "failure_source": "No public failure source describes a poly-time permanent algorithm; Valiant (1979) proved #P-hardness of the permanent, and the determinant's alternating sign is exactly what the permanent lacks. The gap is structural, not a missing trick.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
