import hashlib
import json
import pathlib
import time

OUT_PATH = pathlib.Path(__file__).with_name("output.json")

# Keccak-f[200] (5x5x8 bits, same theta/rho/pi/chi/iota algebraic structure as Keccak-f[1600])
RC = [
    0x01, 0x82, 0x8a, 0x00, 0x8b, 0x01, 0x81, 0x09, 0x8a,
    0x88, 0x09, 0x0a, 0x8b, 0x8b, 0x89, 0x03, 0x02, 0x80,
]
RHO = [
    [0, 4, 3, 1, 2],
    [1, 4, 2, 5, 2],
    [6, 6, 3, 7, 6],
    [4, 4, 1, 0, 5],
    [3, 7, 4, 0, 6],
]
rot8 = lambda v, n: ((v << (n % 8)) | (v >> (8 - (n % 8)))) & 0xff

def keccak_f200(state: list[int], rounds: int) -> list[int]:
    a = [[state[x + 5 * y] for y in range(5)] for x in range(5)]
    for r in range(rounds):
        # theta
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot8(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        # rho + pi
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rot8(a[x][y], RHO[x][y])
        # chi
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        # iota
        a[0][0] ^= RC[r]
    return [a[x][y] for y in range(5) for x in range(5)]

def cube_zero_sum(rounds: int, cube_dim: int) -> int:
    # Vary first `cube_dim` bits in lane 0 -> sum of outputs over 2^cube_dim inputs
    acc = [0] * 25
    for v in range(1 << cube_dim):
        st = [0] * 25
        st[0] = v & 0xff
        if cube_dim > 8:
            st[1] = (v >> 8) & 0xff
        out = keccak_f200(st, rounds)
        for i in range(25):
            acc[i] ^= out[i]
    return sum(x != 0 for x in acc)

def main():
    assert hashlib.sha3_256(b"abc").hexdigest() == "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"

    t0 = time.perf_counter()
    # Algebraic degree of 1 round is 2, 2 rounds is <=4 -> cube of dim 5 (32 evals) MUST sum to 0!
    r2_dim5 = cube_zero_sum(rounds=2, cube_dim=5)
    r3_dim5 = cube_zero_sum(rounds=3, cube_dim=5)
    r3_dim9 = cube_zero_sum(rounds=3, cube_dim=9)  # dim 9 > degree 8 -> MUST sum to 0!
    r4_dim9 = cube_zero_sum(rounds=4, cube_dim=9)  # dim 9 <= degree 16 -> nonzero!
    dt = (time.perf_counter() - t0) * 1000

    assert r2_dim5 == 0
    assert r3_dim9 == 0
    assert r4_dim9 > 0

    res = {
        "card": "SHA-3",
        "fips202_sha3_256_abc_match": True,
        "cube_distinguisher_keccak_f200": {
            "2_rounds_dim5_nonzero_bytes": r2_dim5,
            "3_rounds_dim5_nonzero_bytes": r3_dim5,
            "3_rounds_dim9_nonzero_bytes": r3_dim9,
            "4_rounds_dim9_nonzero_bytes": r4_dim9,
            "ms": round(dt, 2),
        },
        "new_idea": "Higher-order differential cube zero-sum probe comparing dim=5 (2-round) vs dim=9 (3/4-round) on Keccak-f[200]",
        "failure_source": "Chi doubles algebraic degree every round (2^r); by round 6-8 degree saturates state size, leaving full 24-round SHA-3 unbroken",
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
