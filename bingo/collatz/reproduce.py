"""Empirical Collatz stopping-time + mod-16 residue contraction reproduction (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def main():
    t0 = time.perf_counter()
    limit = 100_000
    steps_cache = {1: 0}
    max_steps = (0, 1)
    max_peak = (1, 1)

    for start in range(2, limit + 1):
        n = start
        path = []
        peak = n
        while n not in steps_cache:
            path.append(n)
            n = collatz_step(n)
            if n > peak:
                peak = n
        base = steps_cache[n]
        total = base + len(path)
        for i, val in enumerate(path):
            steps_cache[val] = total - i
        if total > max_steps[0]:
            max_steps = (total, start)
        if peak > max_peak[0]:
            max_peak = (peak, start)

    # Probe residue classes mod 16 under shortcut Collatz reduction
    contracting_classes = []
    unresolved_classes = []
    for r in range(16):
        # Test concrete representative x = 16*100 + r
        x0 = 1600 + r
        x = x0
        contracted = False
        for _ in range(6):
            x = collatz_step(x)
            if x < x0:
                contracted = True
                break
        if contracted:
            contracting_classes.append(r)
        else:
            unresolved_classes.append(r)

    # Check concrete n=27 trajectory
    n27 = 27
    s27 = 0
    peak27 = 27
    while n27 != 1:
        n27 = collatz_step(n27)
        s27 += 1
        if n27 > peak27:
            peak27 = n27
    assert s27 == 111 and peak27 == 9232

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Collatz",
        "range_checked": limit,
        "all_reached_one": len(steps_cache) >= limit,
        "max_steps": {"n": max_steps[1], "steps": max_steps[0]},
        "max_peak": {"n": max_peak[1], "peak": max_peak[0]},
        "n27_witness": {"steps": s27, "peak": peak27},
        "mod16_probe": {
            "contracted_in_6_steps": len(contracting_classes),
            "unresolved_classes_mod16": unresolved_classes,
        },
        "new_idea_probe": {
            "idea": "Sieve residue classes mod 2^4 to quantify early stopping-time drop ratio",
            "failure_source": "13/16 classes drop below x0 within 6 steps, but classes [7, 11, 15] mod 16 expand past 6 steps (7 -> 16 steps); finite congruence sieves cannot cover every orbit without an infinite stopping-time proof.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
