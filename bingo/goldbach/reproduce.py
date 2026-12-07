"""Empirical Goldbach partition & Hardy-Littlewood comet reproduction up to 100,000 (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def sieve(limit: int):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * len(range(p * p, limit + 1, p))
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return is_p, primes


def main():
    t0 = time.perf_counter()
    limit = 100_000
    is_p, primes = sieve(limit)

    max_min_p = (0, 0, 0)
    evens_checked = 0
    for n in range(4, limit + 1, 2):
        found = None
        for p in primes:
            if p > n // 2:
                break
            if is_p[n - p]:
                found = p
                break
        assert found is not None, f"Counterexample at {n}"
        evens_checked += 1
        if found > max_min_p[0]:
            max_min_p = (found, n, n - found)

    # Probe Hardy-Littlewood Goldbach comet multiplicity r(2n) for 2n in [9000..10000]
    counts_mod6 = {0: [], 2: [], 4: []}
    for n in range(9000, 10002, 2):
        cnt = 0
        for p in primes:
            if p > n // 2:
                break
            if is_p[n - p]:
                cnt += 1
        counts_mod6[n % 6].append(cnt)

    mean_mod6 = {str(k): round(sum(v) / len(v), 2) for k, v in counts_mod6.items()}
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Goldbach",
        "range_checked": limit,
        "evens_checked": evens_checked,
        "counterexamples": 0,
        "largest_minimal_prime": {"p": max_min_p[0], "two_n": max_min_p[1], "q": max_min_p[2]},
        "comet_mean_pairs_9k_to_10k_by_mod6": mean_mod6,
        "new_idea_probe": {
            "idea": "Measure minimal prime gap & Goldbach comet multiplicity ratio for 2n ≡ 0 mod 6 vs 2,4 mod 6",
            "failure_source": f"Multiples of 6 average ~2x more prime pairs ({mean_mod6['0']} vs {mean_mod6['2']}/{mean_mod6['4']}), explaining comet bands empirically, while binary sieve parity barrier blocks circle-method proof for every 2n.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
