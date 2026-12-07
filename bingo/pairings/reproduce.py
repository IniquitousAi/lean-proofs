"""Empirical supersingular Weil-pairing / MOV reduction reproduction over F_{43^2} (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


# Represent F_{p^2} = F_p[i] / (i^2 + 1) with p = 43 (p ≡ 3 mod 4)
P = 43


class Fp2:
    def __init__(self, a, b=0):
        self.a = a % P
        self.b = b % P

    def __eq__(self, o):
        return isinstance(o, Fp2) and self.a == o.a and self.b == o.b

    def __add__(self, o):
        return Fp2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Fp2(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Fp2(-self.a, -self.b)

    def __mul__(self, o):
        return Fp2(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        denom = (self.a * self.a + self.b * self.b) % P
        inv_d = pow(denom, -1, P)
        return Fp2(self.a * inv_d, -self.b * inv_d)

    def __truediv__(self, o):
        return self * o.inv()

    def __pow__(self, e):
        res = Fp2(1, 0)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __repr__(self):
        return f"({self.a} + {self.b}i)"


def ec_add(pt1, pt2):
    """Add points on y^2 = x^3 + x over F_{43^2} (a=1, b=0)."""
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = (Fp2(3) * x1 * x1 + Fp2(1)) / (Fp2(2) * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_mul(k, pt):
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def line_val(pt1, pt2, Q):
    """Evaluate chord/tangent line through pt1, pt2 at point Q = (xq, yq)."""
    xq, yq = Q
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2 and y1 == -y2:
        return xq - x1
    if x1 == x2 and y1 == y2:
        lam = (Fp2(3) * x1 * x1 + Fp2(1)) / (Fp2(2) * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    return yq - y1 - lam * (xq - x1)


def miller_tate(P_pt, Q_pt, m):
    """Miller's algorithm + final exponentiation for reduced Tate pairing e_m(P, Q) in F_{p^2}*."""
    f = Fp2(1, 0)
    T = P_pt
    bits = bin(m)[2:]
    for bit in bits[1:]:
        l_tt = line_val(T, T, Q_pt)
        T2 = ec_add(T, T)
        if T2 is None:
            f = f * f * l_tt
        else:
            v_t2 = Q_pt[0] - T2[0]
            f = (f * f * l_tt) / v_t2
        T = T2
        if bit == "1" and T is not None:
            l_tp = line_val(T, P_pt, Q_pt)
            TP = ec_add(T, P_pt)
            if TP is None:
                f = f * l_tp
            else:
                v_tp = Q_pt[0] - TP[0]
                f = (f * l_tp) / v_tp
            T = TP
        elif bit == "1":
            T = P_pt
    # Final exponentiation: (p^2 - 1) / m = (43^2 - 1) / 11 = 1848 / 11 = 168
    return f ** ((P * P - 1) // m)


def find_points():
    # Curve E(F_43): y^2 = x^3 + x has order p+1 = 44 = 4 * 11, so subgroup order m = 11
    m = 11
    P_pt = None
    for x in range(P):
        rhs = (x * x * x + x) % P
        for y in range(P):
            if (y * y) % P == rhs:
                cand = (Fp2(x, 0), Fp2(y, 0))
                if ec_mul(m, cand) is None:
                    P_pt = cand
                    break
        if P_pt:
            break
    # Distortion map psi(x, y) = (-x, i*y) maps E[11](F_p) linearly independently into E[11](F_{p^2})
    Q_pt = (-P_pt[0], Fp2(0, 1) * P_pt[1])
    assert ec_mul(m, Q_pt) is None
    return P_pt, Q_pt, m


def main():
    t0 = time.perf_counter()
    P_pt, Q_pt, m = find_points()
    g = miller_tate(P_pt, Q_pt, m)
    assert g != Fp2(1, 0), "Pairing must be non-degenerate"
    assert (g ** m) == Fp2(1, 0), "Pairing output must lie in mu_11"

    # Bilinearity check: e(a*P, b*Q) == e(P, Q)^(a*b mod m)
    a, b = 4, 7
    aP = ec_mul(a, P_pt)
    bQ = ec_mul(b, Q_pt)
    lhs = miller_tate(aP, bQ, m)
    rhs = g ** ((a * b) % m)
    assert lhs == rhs

    # MOV reduction: solve R = k * P (with secret k = 9) via DLP in mu_11
    k_secret = 9
    R = ec_mul(k_secret, P_pt)
    u = miller_tate(R, Q_pt, m)
    recovered_k = None
    cur = Fp2(1, 0)
    for k in range(m):
        if cur == u:
            recovered_k = k
            break
        cur = cur * g
    assert recovered_k == k_secret

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Pairings",
        "curve": "y^2 = x^3 + x over F_43 (k=2, m=11)",
        "base_pairing_g": repr(g),
        "bilinearity_4P_7Q": {"lhs": repr(lhs), "rhs": repr(rhs), "equal": lhs == rhs},
        "mov_ecdlp_reduction": {"true_k": k_secret, "recovered_k": recovered_k, "order": m},
        "new_idea_probe": {
            "idea": "Compare MOV transfer cost on supersingular k=2 (F_{p^2}) vs TNFS on pairing-friendly BN/BLS12 curves",
            "failure_source": "Raising embedding degree k >= 12 (BLS12-381/446) pushes F_{p^k} NFS well past 2^128; small-k MOV only breaks low-degree curves.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
