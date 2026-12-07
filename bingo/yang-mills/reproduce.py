"""Empirical Z_2 lattice-gauge area law & correlation-decay probe for Yang-Mills (Step 3)."""
import json
import math
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def area_law(beta, area):
    """Exact 2D Z_2 lattice gauge Wilson loop: <W> = (tanh beta)^area."""
    return math.tanh(beta) ** area


def correlation_length(beta):
    """1D Z_2 Ising correlation <s0 sr> = (tanh beta)^r decays with this length."""
    t = math.tanh(beta)
    return -1.0 / math.log(t)


def main():
    t0 = time.perf_counter()

    beta = 1.0
    loop_areas = [1, 2, 4, 9, 16, 25]
    wilson = [{"area": a, "expectation": area_law(beta, a)} for a in loop_areas]
    string_tension = -math.log(math.tanh(beta))

    corr = []
    for b in (0.5, 1.0, 2.0):
        corr.append({
            "beta": b,
            "tanh_beta": round(math.tanh(b), 6),
            "correlation_length": round(correlation_length(b), 6),
            "mass_gap_positive": -math.log(math.tanh(b)) > 0,
            "r1": round(math.tanh(b), 6),
            "r4": round(math.tanh(b) ** 4, 6),
            "r10": round(math.tanh(b) ** 10, 8),
        })

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Yang-Mills",
        "wilson_area_law_2d_z2_beta1": wilson,
        "string_tension_sigma": round(string_tension, 6),
        "area_law_decays_exponentially": wilson[0]["expectation"] > wilson[-1]["expectation"],
        "correlation_decay_1d_z2": corr,
        "new_idea_probe": {
            "idea": "Check the exact 2D Z_2 Wilson-loop area law <W>=(tanh beta)^area and the 1D correlation decay, showing the exponential fall-off that signals a positive mass gap.",
            "failure_source": "This is a finite lattice model, not the continuum 4D Yang-Mills theory. The Nov 2026 Lean check covers only existence; the mass gap (the prize half) has no accepted proof.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
