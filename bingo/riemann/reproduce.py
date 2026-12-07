"""Empirical Riemann-zero & functional-equation probe for the Riemann card (Step 3)."""
import json
import pathlib
import time

import mpmath as mp

OUT = pathlib.Path(__file__).resolve().with_name("output.json")
mp.mp.dps = 40


def main():
    t0 = time.perf_counter()

    zeros = []
    for n in range(1, 11):
        z = mp.zetazero(n)
        zeros.append({
            "n": n,
            "re": mp.nstr(z.real, 12),
            "im": mp.nstr(z.imag, 12),
            "abs_re_minus_half": mp.nstr(abs(z.real - mp.mpf("0.5")), 5),
        })

    eq_err = []
    for s in (mp.mpf("0.3") + 5j, mp.mpf("0.7") + 9j, mp.mpf("0.25") + 14j):
        lam = lambda w: mp.power(mp.pi, -w / 2) * mp.gamma(w / 2) * mp.zeta(w)
        eq_err.append(mp.nstr(abs(lam(s) - lam(1 - s)), 5))

    eta_err = []
    for s in (mp.mpf("2"), mp.mpf("1.5") + 1j, mp.mpf("0.5") + 14.134725j):
        eta = (1 - mp.power(2, 1 - s)) * mp.zeta(s)
        # alternating Dirichlet series directly
        alt = mp.nsum(lambda n: (1 if int(n) % 2 == 1 else -1) / mp.power(n, s), [1, mp.inf])
        eta_err.append(mp.nstr(abs(eta - alt), 5))

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Riemann",
        "first_10_nontrivial_zeros": zeros,
        "all_on_critical_line": all(mp.mpf(z["abs_re_minus_half"]) < mp.mpf("1e-8") for z in zeros),
        "functional_equation_max_error": mp.nstr(max(mp.mpf(e) for e in eq_err), 5),
        "eta_vs_zeta_max_error": mp.nstr(max(mp.mpf(e) for e in eta_err), 5),
        "new_idea_probe": {
            "idea": "Numerically check that the completed zeta Lambda(s)=pi^(-s/2)Gamma(s/2)zeta(s) is symmetric under s -> 1-s and that the first 10 nontrivial zeros sit on Re=1/2, the fixed line of that reflection.",
            "failure_source": "A finite numerical check cannot prove RH. Public attempts (e.g. finite computations up to large heights) verify zeros on the line but leave the universal statement open; no proof or disproof is accepted.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
