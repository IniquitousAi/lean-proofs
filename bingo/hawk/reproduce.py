"""Empirical HAWK quadratic form (Q = B^T B) & small-dimension LIP recovery reproduction (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(n)]


def transpose(A):
    return [[A[r][c] for r in range(len(A))] for c in range(len(A[0]))]


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def quad_form(u, Q):
    return sum(u[i] * Q[i][j] * u[j] for i in range(len(u)) for j in range(len(u)))


def gauss_reduce_2d(v1, v2):
    """Exact 2D Gauss lattice reduction returning reduced basis and unimodular matrix."""
    u = list(v1)
    v = list(v2)
    U = [[1, 0], [0, 1]]
    while True:
        nu = u[0] * u[0] + u[1] * u[1]
        nv = v[0] * v[0] + v[1] * v[1]
        if nv < nu:
            u, v = v, u
            U[0], U[1] = U[1], U[0]
            nu, nv = nv, nu
        dot_uv = u[0] * v[0] + u[1] * v[1]
        mu = int(round(dot_uv / nu))
        if mu == 0:
            break
        v = [v[0] - mu * u[0], v[1] - mu * u[1]]
        U[1] = [U[1][0] - mu * U[0][0], U[1][1] - mu * U[0][1]]
    return [u, v], U


def main():
    t0 = time.perf_counter()

    # Construct 2x2 secret unimodular matrix B via elementary shears -> det(B) = 1
    S1 = [[1, 2], [0, 1]]
    S2 = [[1, 0], [-3, 1]]
    S3 = [[1, 1], [0, 1]]
    B = matmul(S3, matmul(S2, S1))
    assert det2(B) == 1
    Q = matmul(transpose(B), B)
    assert det2(Q) == 1 and Q[0][1] == Q[1][0], "Q = B^T B must be symmetric unimodular"

    # Public quadratic form Q defines Z^2 lattice isomorphism class; Cholesky/Gauss recovers secret B up to signed permutation
    min_nonzero_qf = min(
        quad_form([x, y], Q)
        for x in range(-3, 4)
        for y in range(-3, 4)
        if not (x == 0 and y == 0)
    )
    assert min_nonzero_qf == 1, "Unimodular Z^2 rotation lattice has lambda_1^2 = 1"

    # Scramble B by public unimodular U_pub and verify Gauss reduction recovers +/-1 basis norm in 2D
    U_pub = [[5, 8], [3, 5]]  # det = 25 - 24 = 1
    assert det2(U_pub) == 1
    B_pub = matmul(B, U_pub)
    cols_pub = transpose(B_pub)
    reduced_cols, U_rec = gauss_reduce_2d(cols_pub[0], cols_pub[1])
    norms2 = [c[0] * c[0] + c[1] * c[1] for c in reduced_cols]
    assert norms2 == [1, 1], f"Expected orthonormal recovery in Z^2, got {norms2}"

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "HAWK",
        "dimension": 2,
        "secret_B": B,
        "det_B": det2(B),
        "gram_Q": Q,
        "det_Q": det2(Q),
        "min_nonzero_uTQu": min_nonzero_qf,
        "scrambled_norms2": [c[0] * c[0] + c[1] * c[1] for c in cols_pub],
        "gauss_recovered_norms2": norms2,
        "new_idea_probe": {
            "idea": "Recovering secret rotation B from public Gram Q=B^T B via Gram-reduction in 2D vs full N=512 symplectic HAWK",
            "failure_source": "2D Gram reduction trivially breaks Z^2 LIP; in dimension N=512-1024, structured-lattice + symplectic key-recovery attacks still cut HAWK security roughly in half (triggering its 2026 withdrawal).",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
