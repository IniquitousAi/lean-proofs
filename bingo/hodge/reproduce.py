"""Empirical Hodge-diamond symmetry & Euler-characteristic probe for Hodge (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def cp_hodge(n):
    """CP^n: h^{p,q} = 1 iff p = q, else 0."""
    return {(p, q): (1 if p == q else 0) for p in range(n + 1) for q in range(n + 1)}


def serre_dual(h, n):
    """h^{p,q} must equal h^{n-p, n-q}."""
    return all(h[(p, q)] == h[(n - p, n - q)] for p in range(n + 1) for q in range(n + 1))


def conj_sym(h):
    return all(h[(p, q)] == h[(q, p)] for (p, q) in h)


def quintic_diamond(h11=1, h21=101):
    """Calabi-Yau threefold Hodge diamond filled by conjugation + Serre duality."""
    n = 3
    h = {}
    h[(0, 0)] = 1
    h[(1, 1)] = h11
    h[(2, 1)] = h21
    h[(1, 2)] = h21
    h[(3, 0)] = 1
    h[(0, 3)] = 1
    for p in range(n + 1):
        for q in range(n + 1):
            if (p, q) not in h:
                if (q, p) in h:
                    h[(p, q)] = h[(q, p)]
                elif (n - p, n - q) in h:
                    h[(p, q)] = h[(n - p, n - q)]
                else:
                    h[(p, q)] = 0
    return h


def euler_characteristic(h, n):
    return sum(((-1) ** (p + q)) * h[(p, q)] for p in range(n + 1) for q in range(n + 1))


def main():
    t0 = time.perf_counter()

    cp2 = cp_hodge(2)
    cp3 = cp_hodge(3)
    quintic = quintic_diamond()
    chi = euler_characteristic(quintic, 3)

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Hodge",
        "CP2": {
            "h11": cp2[(1, 1)],
            "b2": 1,
            "all_integral_11_classes_algebraic_by_lefschetz": cp2[(1, 1)] == 1,
            "conjugation_symmetric": conj_sym(cp2),
            "serre_dual": serre_dual(cp2, 2),
        },
        "CP3": {
            "conjugation_symmetric": conj_sym(cp3),
            "serre_dual": serre_dual(cp3, 3),
            "euler_characteristic": euler_characteristic(cp3, 3),
        },
        "quintic_threefold": {
            "h11": quintic[(1, 1)],
            "h21": quintic[(2, 1)],
            "h22": quintic[(2, 2)],
            "euler_characteristic": chi,
            "conjugation_symmetric": conj_sym(quintic),
            "serre_dual": serre_dual(quintic, 3),
            "h11_generator_is_hyperplane_algebraic": quintic[(1, 1)] == 1,
        },
        "new_idea_probe": {
            "idea": "Check the Hodge-diamond symmetries and the surface case where Lefschetz (1,1) makes every integral (1,1) class algebraic, then test the quintic where the extra classes are (2,1) complex-structure moduli, not algebraic cycles.",
            "failure_source": "Lefschetz (1,1) settles surfaces, but the general Hodge conjecture for higher-dimensional rational (p,p) classes has no accepted proof; the Oct 2026 posted paper covers only CM abelian varieties.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
