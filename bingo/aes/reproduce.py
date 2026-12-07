import json
import pathlib
import random
import time

OUT_PATH = pathlib.Path(__file__).with_name("output.json")

SBOX = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
]
INV_SBOX = [0] * 256
for _i, _v in enumerate(SBOX):
    INV_SBOX[_v] = _i
RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]

def xtime(a):
    return ((a << 1) ^ 0x1b) & 0xff if (a & 0x80) else (a << 1) & 0xff

def key_expansion(key: bytes):
    w = [list(key[i:i+4]) for i in range(0, 16, 4)]
    for i in range(4, 44):
        temp = list(w[i - 1])
        if i % 4 == 0:
            temp = [SBOX[b] for b in (temp[1:] + temp[:1])]
            temp[0] ^= RCON[i // 4 - 1]
        w.append([w[i - 4][j] ^ temp[j] for j in range(4)])
    return [sum(w[4*r:4*r+4], []) for r in range(11)]

def shift_rows(s):
    return [
        s[0], s[5], s[10], s[15],
        s[4], s[9], s[14], s[3],
        s[8], s[13], s[2], s[7],
        s[12], s[1], s[6], s[11],
    ]

def mix_columns(s):
    out = [0] * 16
    for c in range(4):
        a0, a1, a2, a3 = s[4*c:4*c+4]
        t = a0 ^ a1 ^ a2 ^ a3
        out[4*c]     = a0 ^ t ^ xtime(a0 ^ a1)
        out[4*c + 1] = a1 ^ t ^ xtime(a1 ^ a2)
        out[4*c + 2] = a2 ^ t ^ xtime(a2 ^ a3)
        out[4*c + 3] = a3 ^ t ^ xtime(a3 ^ a0)
    return out

def aes_encrypt_rounds(pt: bytes, rk: list[list[int]], rounds: int = 10) -> list[int]:
    s = [pt[i] ^ rk[0][i] for i in range(16)]
    for r in range(1, rounds + 1):
        s = [SBOX[b] for b in s]
        s = shift_rows(s)
        if r < rounds or rounds < 10 and False:
            pass
        if r < rounds:
            s = mix_columns(s)
        s = [s[i] ^ rk[r][i] for i in range(16)]
    return s

def make_lambda_set(base: list[int], active_idx: int = 0) -> list[bytes]:
    out = []
    for v in range(256):
        b = list(base)
        b[active_idx] = v
        out.append(bytes(b))
    return out

def main():
    # 1. Verify full 10-round AES-128 against FIPS 197 Appendix B test vector
    rk_nist = key_expansion(bytes.fromhex("2b7e151628aed2a6abf7158809cf4f3c"))
    ct_nist = bytes(aes_encrypt_rounds(bytes.fromhex("3243f6a8885a308d313198a2e0370734"), rk_nist, 10))
    assert ct_nist.hex() == "3925841d02dc09fbdc118597196a0b32"

    # 2. Genuine 4-round Square/Integral attack recovering ALL 16 bytes of round key K4
    secret_key = bytes.fromhex("00112233445566778899aabbccddeeff")
    rk = key_expansion(secret_key)
    true_k4 = rk[4]

    t0 = time.perf_counter()
    # Generate 3 distinct Lambda-sets (768 chosen plaintexts total) to filter false key candidates uniquely
    lambda_cts = [
        [aes_encrypt_rounds(pt, rk, 4) for pt in make_lambda_set([s * 17] * 16, 0)]
        for s in range(1, 4)
    ]
    recovered_k4 = []
    for byte_pos in range(16):
        cands = set(range(256))
        for cts in lambda_cts:
            survivors = set()
            for guess in cands:
                xor_sum = 0
                for ct in cts:
                    xor_sum ^= INV_SBOX[ct[byte_pos] ^ guess]
                if xor_sum == 0:
                    survivors.add(guess)
            cands = survivors
        assert len(cands) == 1, (byte_pos, cands)
        recovered_k4.append(next(iter(cands)))
    dt = (time.perf_counter() - t0) * 1000
    assert recovered_k4 == true_k4

    # 3. New idea test: probe 5-round integral balance XOR sum (must vanish with no distinguisher)
    cts_5r = [aes_encrypt_rounds(pt, rk, 5) for pt in make_lambda_set([0x42] * 16, 0)]
    r5_nonzero_bytes = 0
    for pos in range(16):
        s_val = 0
        for ct in cts_5r:
            s_val ^= INV_SBOX[ct[pos] ^ rk[5][pos]]
        if s_val != 0:
            r5_nonzero_bytes += 1

    res = {
        "card": "AES",
        "fips197_exact_match": True,
        "square_4round_attack": {
            "chosen_plaintexts": 768,
            "true_k4_hex": bytes(true_k4).hex(),
            "recovered_k4_hex": bytes(recovered_k4).hex(),
            "exact_16_of_16_match": recovered_k4 == true_k4,
            "ms": round(dt, 2),
        },
        "new_idea": "5-round Square integral zero-sum balance probe across all 16 byte positions",
        "r5_nonzero_balanced_bytes": f"{r5_nonzero_bytes}/16 nonzero (integral distinguisher breaks down at round 5)",
        "failure_source": "MixColumns branch number 5 spreads active byte to all 4 columns by round 4-5; best full AES-128 biclique attack is only ~4x faster than 2^128 brute force",
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
