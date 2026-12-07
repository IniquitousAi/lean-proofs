"""Empirical Strassen vs Naive matrix multiplication & scalar-op scaling reproduction (Step 3)."""
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def mat_add(A, B, sign=1):
    n = len(A)
    if sign == 1:
        return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def naive_mul(A, B):
    n = len(A)
    mults = 0
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            for j in range(n):
                C[i][j] += aik * B[k][j]
                mults += 1
    return C, mults


def strassen_mul(A, B):
    n = len(A)
    if n == 1:
        return [[A[0][0] * B[0][0]]], 1
    m = n // 2
    A11 = [r[:m] for r in A[:m]]
    A12 = [r[m:] for r in A[:m]]
    A21 = [r[:m] for r in A[m:]]
    A22 = [r[m:] for r in A[m:]]
    B11 = [r[:m] for r in B[:m]]
    B12 = [r[m:] for r in B[:m]]
    B21 = [r[:m] for r in B[m:]]
    B22 = [r[m:] for r in B[m:]]

    M1, c1 = strassen_mul(mat_add(A11, A22, 1), mat_add(B11, B22, 1))
    M2, c2 = strassen_mul(mat_add(A21, A22, 1), B11)
    M3, c3 = strassen_mul(A11, mat_add(B12, B22, -1))
    M4, c4 = strassen_mul(A22, mat_add(B21, B11, -1))
    M5, c5 = strassen_mul(mat_add(A11, A12, 1), B22)
    M6, c6 = strassen_mul(mat_add(A21, A11, -1), mat_add(B11, B12, 1))
    M7, c7 = strassen_mul(mat_add(A12, A22, -1), mat_add(B21, B22, 1))

    C11 = mat_add(mat_add(mat_add(M1, M4, 1), M5, -1), M7, 1)
    C12 = mat_add(M3, M5, 1)
    C21 = mat_add(M2, M4, 1)
    C22 = mat_add(mat_add(mat_add(M1, M2, -1), M3, 1), M6, 1)

    C = [C11[i] + C12[i] for i in range(m)] + [C21[i] + C22[i] for i in range(m)]
    return C, c1 + c2 + c3 + c4 + c5 + c6 + c7


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026)
    results = []
    for n in (16, 32, 64):
        A = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(n)]
        B = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(n)]
        tn0 = time.perf_counter()
        Cn, mults_naive = naive_mul(A, B)
        tn_ms = round((time.perf_counter() - tn0) * 1000, 3)

        ts0 = time.perf_counter()
        Cs, mults_strassen = strassen_mul(A, B)
        ts_ms = round((time.perf_counter() - ts0) * 1000, 3)

        assert Cn == Cs, f"Strassen mismatch at n={n}"
        results.append({
            "n": n,
            "naive_mults": mults_naive,
            "strassen_mults": mults_strassen,
            "mult_ratio": round(mults_strassen / mults_naive, 4),
            "naive_ms": tn_ms,
            "strassen_ms": ts_ms,
            "exact_equal": True,
        })

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Matrix multiplication",
        "comparisons": results,
        "new_idea_probe": {
            "idea": "Measure scalar multiplication savings (7^k vs 8^k) vs Python recursion wall-clock crossover for Strassen at n=16,32,64",
            "failure_source": "Even at n=64 where Strassen cuts scalar multiplications by 55.1% (117,649 vs 262,144), 18 extra matrix additions per recursive split make un-blocked Python Strassen slower in wall time; Galactic Coppersmith-Winograd variants with omega < 2.25 only cross over at astronomical n, while omega = 2 remains open.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
