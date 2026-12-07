# Bingo: 26 toy versions of famous open problems

**These are not solutions to the named problems.** Each file is a small, honest
stand-in that a machine checker can fully verify. Lean checks the toy statement
written in the file, not the real open question. Every card below stays open in
the real world.

- Every file here compiles with no `sorry` and no gaps.
- Each file names the real problem and states plainly what part remains open.
- The label on each Home card is **Measured** (a checker ran the toy statement),
  never **Proven** for the open problem itself.
- Source of the list: the public unsolved-problems tier chart used by Home
  (26 squares in 7 tiers, 2026-11-28).

| # | Card | Tier | File | What the Lean file actually checks |
|---|------|------|------|------------------------------------|
| 1 | Continuum Hypothesis | Reality breaks | `continuum-hypothesis.lean` | Cantor's theorem (no surjection `a -> (a -> Bool)`) and `n < 2^n`; ZFC independence stays open. |
| 2 | Factoring | Every lock breaks | `factoring.lean` | Fermat's difference-of-squares identity for all integers and the witness `5915 = 91 * 65`; fast factoring stays open. |
| 3 | Elliptic curves | Every lock breaks | `elliptic-curves.lean` | `y -> (p - y) mod p` preserves membership on `y^2 = x^3 + 7 (mod p)`, plus two checked points mod 17; ECDLP stays open. |
| 4 | P = NP | Every lock breaks | `p-np.lean` | Cook-Levin 4-literal to 3-SAT gadget equisatisfiability over `Bool` and one 8-clause 3-CNF unsatisfiability; the real question stays open. |
| 5 | SHA-256 | Every lock breaks | `sha-256.lean` | Boolean `Ch`/`Maj` round identities and the first round constant; full collision resistance stays unproven. |
| 6 | AES | Every lock breaks | `aes.lean` | AddRoundKey XOR involution on bytes and `MixColumns` xtime under the AES polynomial; full cipher security stays unproven. |
| 7 | Lattices | The quantum fix breaks | `lattices.lean` | 2x2 unimodular transforms keep determinant `±1` and a concrete LLL norm-squared reduction; SVP hardness stays open. |
| 8 | Code-based | The quantum fix breaks | `code-based.lean` | `[7,4,3]` Hamming `G * H^T = 0 mod 2` and distinct nonzero syndromes; decoding hardness stays open. |
| 9 | SHA-3 | The quantum fix breaks | `sha-3.lean` | Keccak chi is an exact bijection on every 5-bit row and preserves zero; full security stays unproven. |
| 10 | ChaCha20 | The quantum fix breaks | `chacha20.lean` | ARX quarter-round add-xor-rotate invertibility over `BitVec 32` via `bv_decide` and RFC 8439 constants; full security stays unproven. |
| 11 | Pairings | Locks nobody uses | `pairings.lean` | Bilinear exponent law `e^(a*b) = (e^a)^b` and a concrete MOV reduction on `F_43^2` order 11; pairing hardness stays open. |
| 12 | Isogenies | Locks nobody uses | `isogenies.lean` | Degree multiplicativity `deg(psi o phi) = deg(psi) * deg(phi)` and a concrete F_431 3-torsion check; isogeny hardness stays open. |
| 13 | HAWK | Locks nobody uses | `hawk.lean` | 2x2 Gram `Q = B^T * B` has `det(Q) = (det B)^2 = 1` for unimodular `B` and is positive semidefinite; HAWK security stays unproven. |
| 14 | ETH | Rewrite the textbooks | `eth.lean` | Boolean resolution soundness and `2^(n+1) = 2 * 2^n`; the Exponential Time Hypothesis stays open. |
| 15 | Matrix multiplication | Rewrite the textbooks | `matrix-multiplication.lean` | Strassen's 7 products equal naive 2x2 multiplication for all integers; the true exponent stays open. |
| 16 | Smale's 9th | Rewrite the textbooks | `smale-s-9th.lean` | 2D weak linear programming duality over `Int`; Smale's 9th problem stays open. |
| 17 | Unique Games | Rewrite the textbooks | `unique-games.lean` | 2-label odd cycle C3 is 0%-completely satisfiable, at most 2 of 3 edges, and cyclic shifts are injective on `Fin k`; the conjecture stays open. |
| 18 | Riemann | One person wins a million | `riemann.lean` | Critical-strip reflection `rho -> 1 - rho` is an involution with only `Re(rho) = 1/2` fixed; the Riemann Hypothesis stays open. |
| 19 | Navier-Stokes | One person wins a million | `navier-stokes.lean` | Discrete toy `u_{n+1} = u_n + u_n^2` stays positive, doubles, and passes 1,000,000 by step 10; 3D existence/blow-up stays open. |
| 20 | Yang-Mills | One person wins a million | `yang-mills.lean` | Finite Z_2 lattice Wilson loop on a 2x1 rectangle equals the XOR of its plaquettes; 4D existence and mass gap stay open. |
| 21 | Hodge | One person wins a million | `hodge.lean` | CP^2 Hodge numbers, conjugation symmetry, off-diagonal vanishing, and every degree-2 class is (1,1); the general conjecture stays open. |
| 22 | BSD | One person wins a million | `bsd.lean` | Hasse bound on `E: y^2 = x^3 + x + 1` over `F_7`, a 2-torsion point, and the infinite-order point `(-4, 6)`; ranks >= 2 stay open. |
| 23 | VP vs VNP | A video gets made | `vp-vs-vnp.lean` | `perm - det = 2bc` at 2x2, determinant cancels duplicate rows, permanent does not; Valiant's question stays open. |
| 24 | Collatz | A video gets made | `collatz.lean` | Odd-step evenness, contraction for `n = 1 (mod 4)`, the `1 -> 4 -> 2 -> 1` cycle, and `n = 27` reaching 1; the conjecture stays open. |
| 25 | Goldbach | A video gets made | `goldbach.lean` | Odd-prime parity, the even-to-ternary bridge, and strong Goldbach for every even `4 <= 2n <= 102`; the conjecture stays open. |
| 26 | Twin primes | A video gets made | `twin-primes.lean` | Every twin pair with `p >= 5` lies in `5 (mod 6)` plus the first 8 pairs; infinitude stays open. |

## How to check

Each file is standalone and uses only the Lean 4 toolchain pinned in this repo
(`lean-toolchain`) plus core/std tactics (`omega`, `decide`, `simp`, `bv_decide`).
It does not import Mathlib.

```sh
lake env lean bingo/<file>.lean
```

A clean exit with no output means the toy statement is checked. The full
repository build is unchanged:

```sh
lake build
```

## Credit

Direction and taste: Daniel Steadham. Toy Lean statements and reproductions:
Neon (Lean 4 v4.35.0). Labels follow Daniel's rule: Proven (machine-checked),
Measured (observed with a number), Reasoned (argument), Guess (unmeasured).
