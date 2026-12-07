"""Empirical Prange Information Set Decoding (ISD) reproduction over GF(2) (Step 3)."""
import json
import math
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def gf2_rref_solve(A_cols, target):
    """Solve M * x = target over GF(2) where A_cols is list of k column bitmasks (length m)."""
    k = len(A_cols)
    # Represent rows as integer bitmasks over k variables + 1 RHS bit (bit k)
    m = len(target)
    rows = []
    for r in range(m):
        mask = 0
        for c in range(k):
            if (A_cols[c] >> r) & 1:
                mask |= (1 << c)
        if target[r]:
            mask |= (1 << k)
        rows.append(mask)

    pivots = []
    r_idx = 0
    for c in range(k):
        piv = None
        for r in range(r_idx, m):
            if (rows[r] >> c) & 1:
                piv = r
                break
        if piv is None:
            return None
        rows[r_idx], rows[piv] = rows[piv], rows[r_idx]
        for r in range(m):
            if r != r_idx and ((rows[r] >> c) & 1):
                rows[r] ^= rows[r_idx]
        pivots.append(c)
        r_idx += 1

    # Check consistency of remaining rows
    for r in range(r_idx, m):
        if (rows[r] >> k) & 1:
            return None

    x = [0] * k
    for i, c in enumerate(pivots):
        x[c] = (rows[i] >> k) & 1
    return x


def prange_isd(H_cols, s, n, k, t, rng):
    """Run Prange's Information Set Decoding for weight-t error e with H*e = s (mod 2)."""
    r = n - k
    trials = 0
    while True:
        trials += 1
        info_cols = rng.sample(range(n), k)
        non_info = [c for c in range(n) if c not in info_cols]
        # Prange guesses e has weight 0 on info_cols and weight <= t on non_info (r x r square system)
        sub_cols = [H_cols[c] for c in non_info]
        x = gf2_rref_solve(sub_cols, s)
        if x is not None and sum(x) <= t:
            e = [0] * n
            for idx, col in enumerate(non_info):
                e[col] = x[idx]
            return e, trials


def main():
    t0 = time.perf_counter()
    rng = random.Random(42)
    n, k, t = 24, 12, 2
    r = n - k  # 12

    # Build systematic-plus-random parity-check matrix H (12 x 24) over GF(2)
    # Guarantee full rank by using [P | I_12] where P is deterministic pseudorandom 12x12
    H_cols = []
    for c in range(k):
        mask = 0
        for row in range(r):
            if rng.random() < 0.5:
                mask |= (1 << row)
        H_cols.append(mask)
    for row in range(r):
        H_cols.append(1 << row)

    # Plant secret weight-2 error and run 25 independent Prange ISD solves
    planted_trials = []
    verified = 0
    runs = 25
    for _ in range(runs):
        pos = rng.sample(range(n), t)
        e_true = [1 if i in pos else 0 for i in range(n)]
        s = [0] * r
        for row in range(r):
            bit = 0
            for col in range(n):
                if e_true[col] and ((H_cols[col] >> row) & 1):
                    bit ^= 1
            s[row] = bit

        e_found, tr = prange_isd(H_cols, s, n, k, t, rng)
        # Verify H * e_found == s and weight(e_found) <= t
        s_chk = [
            sum(e_found[col] & ((H_cols[col] >> row) & 1) for col in range(n)) % 2
            for row in range(r)
        ]
        assert s_chk == s and sum(e_found) <= t
        verified += 1
        planted_trials.append(tr)

    # Theoretical Prange expected iterations when error avoids k=12 info-set: C(n,t)/C(n-k,t) = C(24,2)/C(12,2)
    p_success_ideal = math.comb(n - k, t) / math.comb(n, t)
    theoretical_mean = 1.0 / p_success_ideal  # 276 / 66 = 4.1818... (slightly higher with non-invertible submatrices)
    measured_mean = sum(planted_trials) / len(planted_trials)
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    res = {
        "card": "Code-based",
        "code_params": {"n": n, "k": k, "t": t, "runs": runs, "verified": verified},
        "prange_isd": {
            "measured_mean_trials": round(measured_mean, 3),
            "min_trials": min(planted_trials),
            "max_trials": max(planted_trials),
            "theoretical_combinatorial_mean": round(theoretical_mean, 3),
            "prob_error_in_parity_cols": round(p_success_ideal, 4),
        },
        "new_idea_probe": {
            "idea": "Compare Prange ISD n=24,k=12,t=2 trial count vs Classic McEliece parameters",
            "failure_source": "At Classic McEliece 348864 (n=3488, k=2720, t=64), C(n,t)/C(n-k,t) scales exponentially (>2^140 operations).",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
