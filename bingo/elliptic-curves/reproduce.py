import json
import math
import pathlib
import random
import time

OUT_PATH = pathlib.Path(__file__).with_name("output.json")

# Short Weierstrass curve y^2 = x^3 + 7 (mod p), secp256k1 form
def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R, A = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def point_order(G, p):
    Q, n = G, 1
    while Q is not None:
        Q = ec_add(Q, G, p)
        n += 1
    return n

def bsgs_ecdlp(G, Q, n, p):
    m = math.isqrt(n) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = ec_add(cur, G, p)
    mG = ec_mul(m, (G[0], (-G[1]) % p), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % n, i + m
        gamma = ec_add(gamma, mG, p)
    return None, m

def pollard_rho_dp(G, Q, n, p, dp_mask: int, max_steps: int = 200_000):
    # Distinguished-points Pollard rho: 3-partition R-adding walk
    R = [ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p) for a, b in ((1, 0), (0, 1), (1, 1))]
    AB = [(1, 0), (0, 1), (1, 1)]
    rng = random.Random(42)
    dp_table = {}
    steps = 0
    for walk in range(256):
        a = rng.randrange(1, n)
        b = rng.randrange(1, n)
        X = ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p)
        for _ in range(max(128, int(math.isqrt(n)) * 4)):
            steps += 1
            if X is not None and (X[0] & dp_mask) == 0:
                if X in dp_table:
                    a0, b0 = dp_table[X]
                    db = (b - b0) % n
                    if db != 0 and math.gcd(db, n) == 1:
                        k = ((a0 - a) * pow(db, -1, n)) % n
                        return k, steps
                    break  # identical walk trajectory; restart from fresh seed
                else:
                    dp_table[X] = (a, b)
            idx = 0 if X is None else (X[0] % 3)
            X = ec_add(X, R[idx], p)
            da, db = AB[idx]
            a = (a + da) % n
            b = (b + db) % n
    return None, steps

def main():
    # Find prime-order subgroup generator on y^2 = x^3 + 7 (mod p)
    p = 10007
    G, n = None, None
    def largest_prime_factor(v):
        d = 2
        best = 1
        tmp = v
        while d * d <= tmp:
            while tmp % d == 0:
                best = max(best, d)
                tmp //= d
            d += 1
        return max(best, tmp)
    for x in range(1, 50):
        rhs = (pow(x, 3, p) + 7) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs and y != 0:
            P0 = (x, y)
            ord_0 = point_order(P0, p)
            lpf = largest_prime_factor(ord_0)
            if lpf > 100:
                G = ec_mul(ord_0 // lpf, P0, p)
                n = lpf
                break

    secret = 6317 % n
    Q = ec_mul(secret, G, p)

    t0 = time.perf_counter()
    k_bsgs, steps_bsgs = bsgs_ecdlp(G, Q, n, p)
    dt_bsgs = (time.perf_counter() - t0) * 1000

    rho_results = []
    for mask in (0x1, 0x3):
        t1 = time.perf_counter()
        k_rho, steps_rho = pollard_rho_dp(G, Q, n, p, mask)
        dt_rho = (time.perf_counter() - t1) * 1000
        assert k_rho == secret, (k_rho, secret)
        rho_results.append({"dp_mask": hex(mask), "recovered_k": k_rho, "steps": steps_rho, "ms": round(dt_rho, 2)})

    assert k_bsgs == secret
    res = {
        "card": "Elliptic curves",
        "curve": f"y^2 = x^3 + 7 (mod {p})",
        "G": list(G),
        "order_n": n,
        "secret_k": secret,
        "bsgs": {"recovered_k": k_bsgs, "steps": steps_bsgs, "ms": round(dt_bsgs, 2)},
        "pollard_rho_dp": rho_results,
        "new_idea": "Distinguished-point mask width trade-off (0x1 vs 0x3) in low-memory Pollard rho",
        "failure_source": "Generic ECDLP complexity remains O(sqrt(n)) ~ 2^128 on 256-bit curves like secp256k1; quantum Shor needs thousands of logical qubits",
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
