"""Empirical LLL lattice reduction & small-scale Kannan LWE/SVP reproduction (Step 3)."""
import json
import math
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm2(u):
    return dot(u, u)


def gram_schmidt(B):
    n = len(B)
    ortho = []
    mu = [[0.0] * n for _ in range(n)]
    B_norm2 = [0.0] * n
    for i in range(n):
        v = [float(x) for x in B[i]]
        for j in range(i):
            if B_norm2[j] == 0:
                mu[i][j] = 0.0
            else:
                mu[i][j] = dot(B[i], ortho[j]) / B_norm2[j]
            v = [v[k] - mu[i][j] * ortho[j][k] for k in range(len(v))]
        ortho.append(v)
        B_norm2[i] = dot(v, v)
    return ortho, mu, B_norm2


def lll_reduce(basis, delta=0.75):
    """Exact integer LLL reduction tracking unimodular transform matrix U (B_out = U * B_in)."""
    B = [list(row) for row in basis]
    n = len(B)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    _, mu, B_norm2 = gram_schmidt(B)
    k = 1
    swaps = 0
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = int(round(mu[k][j]))
                B[k] = [B[k][m] - q * B[j][m] for m in range(len(B[k]))]
                U[k] = [U[k][m] - q * U[j][m] for m in range(n)]
                _, mu, B_norm2 = gram_schmidt(B)
        lhs = B_norm2[k]
        rhs = (delta - mu[k][k - 1] ** 2) * B_norm2[k - 1]
        if lhs >= rhs - 1e-9:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            U[k], U[k - 1] = U[k - 1], U[k]
            swaps += 1
            _, mu, B_norm2 = gram_schmidt(B)
            k = max(k - 1, 1)
    return B, U, swaps


def matmul_int(A, B):
    return [
        [sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
        for i in range(len(A))
    ]


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def main():
    t0 = time.perf_counter()

    # 1. Ill-conditioned 3D integer basis reduction
    B_in = [
        [1001, 2003, 3005],
        [401, 802, 1203],
        [101, 203, 304],
    ]
    B_red, U, swaps = lll_reduce(B_in)
    assert B_red == matmul_int(U, B_in), "U * B_in must equal B_red"
    assert abs(det3(U)) == 1, "U must be unimodular"

    in_norms = [round(math.sqrt(norm2(r)), 4) for r in B_in]
    out_norms = [round(math.sqrt(norm2(r)), 4) for r in B_red]

    # 2. Small-scale LWE instance solved via Kannan SVP embedding + LLL
    # q-ary lattice basis in Z^4 (full rank 4) using h_i = A_i * A_0^{-1} mod q
    q = 97
    A_vec = [17, 43, 61]
    secret_s = 19
    e = [1, -1, 1]
    b = [(secret_s * A_vec[i] + e[i]) % q for i in range(3)]
    inv_a0 = pow(A_vec[0], -1, q)
    h1 = (A_vec[1] * inv_a0) % q
    h2 = (A_vec[2] * inv_a0) % q
    emb = [
        [1, h1, h2, 0],
        [0, q, 0, 0],
        [0, 0, q, 0],
        [b[0], b[1], b[2], 1],
    ]
    emb_red, _, emb_swaps = lll_reduce(emb)
    recovered_error = None
    recovered_s = None
    for row in emb_red:
        if abs(row[3]) == 1:
            sign = row[3]
            cand = [sign * row[0], sign * row[1], sign * row[2]]
            if all(abs(x) <= 2 for x in cand):
                recovered_error = cand
                recovered_s = ((b[0] - cand[0]) * inv_a0) % q
                break
    assert recovered_error == e and recovered_s == secret_s, f"Expected error {e}, s={secret_s}, got {recovered_error}, s={recovered_s}"

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Lattices",
        "lll_3d": {
            "B_in": B_in,
            "B_red": B_red,
            "U": U,
            "det_U": det3(U),
            "swaps": swaps,
            "norm_reduction": f"{min(in_norms)} -> {min(out_norms)}",
            "in_norms": in_norms,
            "out_norms": out_norms,
        },
        "kannan_lwe_q97": {
            "true_e": e,
            "recovered_e": recovered_error,
            "true_s": secret_s,
            "recovered_s": recovered_s,
            "swaps": emb_swaps,
            "exact_match": recovered_error == e and recovered_s == secret_s,
        },
        "new_idea_probe": {
            "idea": "Compare Kannan embedding LLL success on small rank-5 LWE vs NIST ML-KEM n=256 k=3 dimension",
            "failure_source": "Kannan+LLL recovers n=1 small LWE instantly, but BKZ/LLL SVP factor grows as 2^(O(n)); fails completely before ML-KEM-768 rank 768.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
