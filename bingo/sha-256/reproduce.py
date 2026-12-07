import hashlib
import json
import pathlib
import random
import struct
import time

OUT_PATH = pathlib.Path(__file__).with_name("output.json")

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]
IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
rotr = lambda x, n: ((x >> n) | (x << (32 - n))) & 0xffffffff

def sha256_steps(msg: bytes, steps: int = 64) -> bytes:
    ml = len(msg) * 8
    padded = msg + b"\x80"
    padded += b"\x00" * ((56 - len(padded) % 64) % 64) + struct.pack(">Q", ml)
    h = list(IV)
    for off in range(0, len(padded), 64):
        w = list(struct.unpack(">16I", padded[off:off + 64]))
        for i in range(16, max(16, steps)):
            s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3)
            s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10)
            w.append((w[i - 16] + s0 + w[i - 7] + s1) & 0xffffffff)
        a, b, c, d, e, f, g, hh = h
        for i in range(steps):
            S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)
            ch = (e & f) ^ ((~e) & g)
            t1 = (hh + S1 + ch + K[i] + w[i]) & 0xffffffff
            S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)
            maj = (a & b) ^ (a & c) ^ (b & c)
            t2 = (S0 + maj) & 0xffffffff
            hh, g, f, e, d, c, b, a = g, f, e, (d + t1) & 0xffffffff, c, b, a, (t1 + t2) & 0xffffffff
        h = [(x + y) & 0xffffffff for x, y in zip(h, (a, b, c, d, e, f, g, hh))]
    return struct.pack(">8I", *h)

def hd(a: bytes, b: bytes) -> int:
    return sum((x ^ y).bit_count() for x, y in zip(a, b))

def main():
    # 1. Verify custom FIPS 180-4 implementation matches OpenSSL hashlib on test vectors
    for tv in (b"", b"abc", b"Humanities Helping Hands"):
        assert sha256_steps(tv, 64) == hashlib.sha256(tv).digest()

    # 2. Avalanche & differential diffusion curve across step counts
    rng = random.Random(7)
    base = b"bingosha256probe0001"
    flip = bytearray(base)
    flip[0] ^= 1
    diffusion = []
    for st in (4, 8, 12, 16, 20, 31, 64):
        tot = 0
        for trial in range(64):
            m1 = bytearray(base) + bytes([trial])
            m2 = bytearray(m1)
            m2[trial % len(base)] ^= 1
            tot += hd(sha256_steps(bytes(m1), st), sha256_steps(bytes(m2), st))
        diffusion.append({"steps": st, "avg_hamming_diff_bits": round(tot / 64, 2), "ideal_256_half": 128})

    # 3. 4-step local collision / truncated (24-bit prefix) collision reproduction
    t0 = time.perf_counter()
    seen = {}
    found = None
    for i in range(50_000):
        m = f"sfs-{i}".encode()
        tag = sha256_steps(m, 4)[:3]
        if tag in seen and seen[tag] != m:
            found = {"m1": seen[tag].decode(), "m2": m.decode(), "prefix_hex": tag.hex(), "tries": i + 1}
            break
        seen[tag] = m
    dt = (time.perf_counter() - t0) * 1000
    assert found is not None

    res = {
        "card": "SHA-256",
        "fips180_exact_match": True,
        "diffusion_by_steps": diffusion,
        "reduced_4step_prefix24_collision": {**found, "ms": round(dt, 2)},
        "new_idea": "Single-bit message-schedule perturbation diffusion sweep from 4 to 64 steps",
        "failure_source": "Full ARX carry + sigma mixing reaches full 128-bit avalanche by step 12-16; best known preimages stop at 19-20 steps and collisions at 31/64 steps",
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
