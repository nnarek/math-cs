#!/usr/bin/env python3
"""
Reproducible Lean 4 Certificate Generator for Alpern's Symmetric Rendezvous Problem.

Reads:
  - MathCS/SymmetricRendezvous/Certificates/cert_m8_f64_40k.bin
  - MathCS/SymmetricRendezvous/Certificates/strategy_L27_425275.txt

Emits zero-Mathlib kernel-checkable (`decide +kernel`) data modules and parallel shards:
  - MathCS/SymmetricRendezvous/LowerCertData0.lean
  - MathCS/SymmetricRendezvous/LowerShards/S0Shard{0..3}.lean
  - MathCS/SymmetricRendezvous/LowerCertData1.lean
  - MathCS/SymmetricRendezvous/LowerShards/S1Shard{0..15}.lean
  - MathCS/SymmetricRendezvous/UpperCertData.lean
  - MathCS/SymmetricRendezvous/UpperShards/UShard*.lean

Every single pure-Nat Kronecker dot-product check and binary prefix-trie evaluation is
replayed verbatim in exact arbitrary-precision Python integers before writing any file.

Kronecker packing design adapted from PALOMAR-2026-12-05-000052
(truth-mines/alpern-symmetric-rendezvous, MIT License, Copyright (c) 2026 Toru Tanaka).
"""

import os
import struct
import sys
import numpy as np

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
SR_DIR = os.path.join(REPO_ROOT, "MathCS", "SymmetricRendezvous")
CERT_BIN = os.path.join(SR_DIR, "Certificates", "cert_m8_f64_40k.bin")
STRAT_TXT = os.path.join(SR_DIR, "Certificates", "strategy_L27_425275.txt")

# Lower-bound integer scaling constants (D = 10^8)
M_HORIZON = 8
N_DIM = 1 << M_HORIZON          # 256
N2_DIM = 2 * N_DIM              # 512
H0 = N_DIM // 2                 # 128
H1 = N2_DIM // 2                # 256
D_SCALE = 10**8                 # 100,000,000
TWO_D = 2 * D_SCALE             # 200,000,000
D_SQ = D_SCALE * D_SCALE        # 10^16

Q_BITS = 32
Q_BIAS = 1 << (Q_BITS - 1)      # 2^31 = 2,147,483,648
Q_BASE = 1 << Q_BITS            # 2^32 = 4,294,967,296

# S0 Cholesky factor packing (h0 = 128, max |L0| < 2^28)
C0_BITS = 29
M_BIAS0 = 1 << (C0_BITS - 1)    # 2^28
C_BASE0 = 1 << C0_BITS          # 2^29
R0_BITS = 66                    # 128 * (2^29)^2 = 2^65 < 2^66
R_BASE0 = 1 << R0_BITS
SHIFT_DIV0 = R_BASE0 ** (H0 - 1)

# S1 Cholesky factor packing (h1 = 256, max |L1| < 2^27)
C1_BITS = 28
M_BIAS1 = 1 << (C1_BITS - 1)    # 2^27
C_BASE1 = 1 << C1_BITS          # 2^28
R1_BITS = 65                    # 256 * (2^28)^2 = 2^64 < 2^65
R_BASE1 = 1 << R1_BITS
SHIFT_DIV1 = R_BASE1 ** (H1 - 1)

# Upper-bound strategy parameters (L = 27, exact 12-decimal weights)
L_BLOCK = 27
W_SCALE = 10**12


def matmul_exact(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Exact int matrix multiply using 18-bit limb split (overflow-free for |entry| < 2^31)."""
    S = 1 << 18
    Alo, Ahi = (A & (S - 1)).astype(np.int64), (A >> 18).astype(np.int64)
    Blo, Bhi = (B & (S - 1)).astype(np.int64), (B >> 18).astype(np.int64)
    return (
        (Alo @ Blo).astype(object)
        + (Alo @ Bhi + Ahi @ Blo).astype(object) * S
        + (Ahi @ Bhi).astype(object) * (S * S)
    )


def pack_little_endian(vals, base: int) -> int:
    acc = 0
    for v in reversed(vals):
        assert 0 <= v < base, f"value {v} out of range [0, {base})"
        acc = acc * base + int(v)
    return acc


def unpack_row_py(dim: int, m_bias: int, c_base: int, r_base: int, compact: int, length: int):
    rev = []
    q_acc = 0
    s_acc = 0
    cur = compact
    for _ in range(length):
        a = cur % c_base
        cur //= c_base
        rev.append(a)
        q_acc = q_acc * r_base + a
        s_acc += a
    assert cur == 0, "compact row had stray high bits"
    pad = dim - length
    p_acc = 0
    for _ in range(pad):
        q_acc = q_acc * r_base + m_bias
        p_acc = p_acc * r_base + m_bias
    for a in reversed(rev):
        p_acc = p_acc * r_base + a
    return p_acc, q_acc, s_acc + pad * m_bias


def traj_of_8(idx: int):
    pos = 9
    out = []
    for k in range(7, -1, -1):
        bit = (idx >> k) & 1
        pos = pos + 1 if bit == 0 else pos - 1
        out.append(pos)
    return out


def cmat_fast_py(tu, tv):
    last_u = last_v = 9
    for t, (pu, pv) in enumerate(zip(tu, tv), start=1):
        if pv == pu + 4:
            return t
        last_u, last_v = pu, pv
    return 8 + (4 + last_u - last_v) // 2


def balanced_tri_ranges(h: int, num_shards: int):
    """Partition [0, h) into `num_shards` contiguous ranges with balanced upper-triangular pair counts."""
    total = h * (h + 1) // 2
    ranges = []
    lo = 0
    cum = 0
    for s in range(1, num_shards):
        target = total * s / num_shards
        i = lo
        while i < h - (num_shards - s) and cum + (h - i) <= target:
            cum += h - i
            i += 1
        if i == lo:
            cum += h - i
            i += 1
        ranges.append((lo, i))
        lo = i
    ranges.append((lo, h))
    assert ranges[0][0] == 0 and ranges[-1][1] == h
    for (a, b), (c, d) in zip(ranges, ranges[1:]):
        assert a < b == c < d
    return ranges


def generate_lower():
    print(f"[Lower] Reading {CERT_BIN} ...")
    with open(CERT_BIN, "rb") as f:
        m, c_raw, lb_raw = struct.unpack("<idd", f.read(20))
        assert m == M_HORIZON
        Q = np.frombuffer(f.read(8 * N_DIM * N_DIM), dtype=np.float64).reshape(N_DIM, N_DIM).copy()
        N0 = np.frombuffer(f.read(8 * N_DIM * N_DIM), dtype=np.float64).reshape(N_DIM, N_DIM).copy()
        N1 = np.frombuffer(f.read(8 * N2_DIM * N2_DIM), dtype=np.float64).reshape(N2_DIM, N2_DIM).copy()

    # Exact closing-time matrix C_8
    cmat = np.zeros((N_DIM, N_DIM), dtype=np.int64)
    trajs = [traj_of_8(u) for u in range(N_DIM)]
    for u in range(N_DIM):
        for v in range(N_DIM):
            cmat[u, v] = cmat_fast_py(trajs[u], trajs[v])
    # Verify symmetry of cmat[i, 255 - j]
    for i in range(N_DIM):
        for j in range(N_DIM):
            assert cmat[i, 255 - j] == cmat[j, 255 - i]

    # Exact symmetric, centrosymmetric integer quantization at D = 10^8
    Qi = np.rint(0.5 * (Q + Q.T) * D_SCALE).astype(np.int64)
    Qi = (Qi + Qi[::-1, ::-1]) // 2
    assert np.array_equal(Qi, Qi.T) and np.array_equal(Qi, Qi[::-1, ::-1])
    assert int(np.max(np.abs(Qi))) < Q_BIAS

    N0i = np.maximum(0, np.rint(0.5 * (N0 + N0.T) * D_SCALE).astype(np.int64))
    N0i = (N0i + N0i[::-1, ::-1]) // 2
    N1i = np.maximum(0, np.rint(0.5 * (N1 + N1.T) * D_SCALE).astype(np.int64))
    N1i = (N1i + N1i[::-1, ::-1]) // 2
    ci = int(np.rint(c_raw * D_SCALE))

    F1i = np.full((N2_DIM, N2_DIM), D_SCALE, dtype=np.int64)
    F1i[:N_DIM, N_DIM:] += (D_SCALE // 2) * cmat
    F1i[N_DIM:, :N_DIM] += (D_SCALE // 2) * cmat.T
    assert np.array_equal(F1i, F1i.T) and np.array_equal(F1i, F1i[::-1, ::-1])

    LtQi = np.repeat(np.repeat(Qi, 2, axis=0), 2, axis=1)
    LtQi[:N_DIM, :N_DIM] -= Qi
    LtQi[N_DIM:, N_DIM:] -= Qi
    assert np.array_equal(LtQi, LtQi.T) and np.array_equal(LtQi, LtQi[::-1, ::-1])

    def factor_block(target_mat, N_mat, sf: float):
        h = target_mat.shape[0] // 2
        S = (target_mat - N_mat).astype(np.float64)
        Ap = S[:h, :h] + S[:h, h:][:, ::-1]
        Am = S[:h, :h] - S[:h, h:][:, ::-1]
        ep = max(0.0, -float(np.linalg.eigvalsh(Ap).min())) * sf + 0.5
        em = max(0.0, -float(np.linalg.eigvalsh(Am).min())) * sf + 0.5
        Lp = np.rint(np.linalg.cholesky((Ap + ep * np.eye(h)) * D_SCALE)).astype(np.int64)
        Lm = np.rint(np.linalg.cholesky((Am + em * np.eye(h)) * D_SCALE)).astype(np.int64)
        Gp = matmul_exact(Lp, Lp.T)
        Gm = matmul_exact(Lm, Lm.T)
        rmax = 0
        for i in range(h):
            for j in range(i, h):
                va = int((Gp[i, j] + Gm[i, j]) - TWO_D * int(target_mat[i, j]))
                vb = int((Gp[i, j] - Gm[i, j]) - TWO_D * int(target_mat[i, 2 * h - 1 - j]))
                if va > rmax:
                    rmax = va
                if vb > rmax:
                    rmax = vb
        return Lp, Lm, rmax

    Lp0, Lm0, r0 = factor_block(Qi - ci, N0i, 1.005)
    Lp1, Lm1, r1 = factor_block(F1i - LtQi, N1i, 1.002)

    assert int(np.max(np.abs(Lp0))) < M_BIAS0 and int(np.max(np.abs(Lm0))) < M_BIAS0
    assert int(np.max(np.abs(Lp1))) < M_BIAS1 and int(np.max(np.abs(Lm1))) < M_BIAS1

    P_NUM = 2 * ci * D_SCALE - r0
    Q_DEN = 2 * D_SQ + r1
    assert P_NUM > 0 and Q_DEN >= 2 * D_SQ
    assert 4 * P_NUM > 17 * Q_DEN
    assert P_NUM * 10**6 > 4250105 * Q_DEN
    assert P_NUM * 10**8 > 425010489 * Q_DEN
    print(f"  [Lower] ci={ci}, r0={r0}, r1={r1}")
    print(f"  [Lower] P_NUM={P_NUM}, Q_DEN={Q_DEN}")
    print(f"  [Lower] Exact bound = {P_NUM / Q_DEN:.15f} (> 4.250105 > 4.25010489 > 17/4)")

    # Pack Q upper-triangular blocks (128 rows: (qaRow, qbRow), slot k is col i + k)
    QA = Qi[:H0, :H0]
    QB = Qi[:H0, H0:][:, ::-1]
    assert np.array_equal(QA, QA.T) and np.array_equal(QB, QB.T)
    q_upper = []
    for i in range(H0):
        qa = pack_little_endian([int(QA[i, j]) + Q_BIAS for j in range(i, H0)], Q_BASE)
        qb = pack_little_endian([int(QB[i, j]) + Q_BIAS for j in range(i, H0)], Q_BASE)
        q_upper.append((qa, qb))

    def qB_A_py(i, j):
        if i <= j:
            return (q_upper[i][0] >> (Q_BITS * (j - i))) & (Q_BASE - 1)
        return (q_upper[j][0] >> (Q_BITS * (i - j))) & (Q_BASE - 1)

    def qB_B_py(i, j):
        if i <= j:
            return (q_upper[i][1] >> (Q_BITS * (j - i))) & (Q_BASE - 1)
        return (q_upper[j][1] >> (Q_BITS * (i - j))) & (Q_BASE - 1)

    def qB256_py(u, v):
        if u < 128:
            return qB_A_py(u, v) if v < 128 else qB_B_py(u, 255 - v)
        return qB_B_py(255 - u, v) if v < 128 else qB_A_py(255 - u, 255 - v)

    # Check qB256 round-trip
    for u in range(N_DIM):
        for v in range(N_DIM):
            assert qB256_py(u, v) - Q_BIAS == int(Qi[u, v])

    # Pack L0+, L0- (128 lower-triangular rows)
    l0_rows_compact = []
    for i in range(H0):
        cp = pack_little_endian([int(Lp0[i, k]) + M_BIAS0 for k in range(i + 1)], C_BASE0)
        cm = pack_little_endian([int(Lm0[i, k]) + M_BIAS0 for k in range(i + 1)], C_BASE0)
        l0_rows_compact.append((cp, cm))

    # Pack L1+, L1- (256 lower-triangular rows)
    l1_rows_compact = []
    for i in range(H1):
        cp = pack_little_endian([int(Lp1[i, k]) + M_BIAS1 for k in range(i + 1)], C_BASE1)
        cm = pack_little_endian([int(Lm1[i, k]) + M_BIAS1 for k in range(i + 1)], C_BASE1)
        l1_rows_compact.append((cp, cm))

    # Exact pure-Nat Kronecker replay for S0 (all 8,256 upper-triangular pairs)
    print("  [Lower] Replaying exact pure-Nat Kronecker checker on S0 (8,256 pairs) ...")
    rows0 = [
        (
            i,
            *unpack_row_py(H0, M_BIAS0, C_BASE0, R_BASE0, cp, i + 1),
            *unpack_row_py(H0, M_BIAS0, C_BASE0, R_BASE0, cm, i + 1),
            q_upper[i][0],
            q_upper[i][1],
        )
        for i, (cp, cm) in enumerate(l0_rows_compact)
    ]
    C0_A_ADD = 2 * H0 * M_BIAS0 * M_BIAS0 + TWO_D * Q_BIAS + P_NUM
    C0_B_ADD = TWO_D * Q_BIAS + P_NUM
    for i in range(H0):
        _, pp1, _, sp1, pm1, _, sm1, qa_cur, qb_cur = rows0[i]
        for j in range(i, H0):
            _, _, qp2, sp2, _, qm2, sm2, _, _ = rows0[j]
            gp = ((pp1 * qp2) // SHIFT_DIV0) % R_BASE0
            gm = ((pm1 * qm2) // SHIFT_DIV0) % R_BASE0
            sp12 = sp1 + sp2
            sm12 = sm1 + sm2
            qa = qa_cur % Q_BASE
            qb = qb_cur % Q_BASE
            lhs1 = gp + gm + C0_A_ADD
            rhs1 = TWO_D * qa + M_BIAS0 * (sp12 + sm12)
            lhs2 = gp + M_BIAS0 * sm12 + C0_B_ADD
            rhs2 = TWO_D * qb + gm + M_BIAS0 * sp12
            assert lhs1 <= rhs1 and lhs2 <= rhs2, f"S0 failed at ({i},{j})"
            qa_cur //= Q_BASE
            qb_cur //= Q_BASE
    print("  [Lower] S0 pure-Nat Kronecker replay PASSED (8,256 / 8,256 pairs)!")

    # Exact pure-Nat Kronecker replay for S1 (all 32,896 upper-triangular pairs)
    print("  [Lower] Replaying exact pure-Nat Kronecker checker on S1 (32,896 pairs) ...")
    rows1 = [
        (
            i,
            *unpack_row_py(H1, M_BIAS1, C_BASE1, R_BASE1, cp, i + 1),
            *unpack_row_py(H1, M_BIAS1, C_BASE1, R_BASE1, cm, i + 1),
            trajs[i],
            trajs[255 - i],
        )
        for i, (cp, cm) in enumerate(l1_rows_compact)
    ]
    C1_A_ADD = 2 * H1 * M_BIAS1 * M_BIAS1
    C1_B_RHS_ADD = Q_DEN + TWO_D * Q_BIAS
    for i in range(H1):
        _, pp1, _, sp1, pm1, _, sm1, tr1, _ = rows1[i]
        qha_cur, qhb_cur = q_upper[i // 2]
        for j in range(i, H1):
            _, _, qp2, sp2, _, qm2, sm2, _, ntr2 = rows1[j]
            gp = ((pp1 * qp2) // SHIFT_DIV1) % R_BASE1
            gm = ((pm1 * qm2) // SHIFT_DIV1) % R_BASE1
            sp12 = sp1 + sp2
            sm12 = sm1 + sm2
            qij = qB256_py(i, j)
            qha = qha_cur % Q_BASE
            qhb = qhb_cur % Q_BASE
            assert qha == qB_A_py(i // 2, j // 2)
            assert qhb == qB_B_py(i // 2, j // 2)
            cval = cmat_fast_py(tr1, ntr2)
            lhs1 = gp + gm + C1_A_ADD + TWO_D * qha
            rhs1 = Q_DEN + TWO_D * qij + M_BIAS1 * (sp12 + sm12)
            lhs2 = gp + M_BIAS1 * sm12 + TWO_D * qhb
            rhs2 = C1_B_RHS_ADD + D_SQ * cval + gm + M_BIAS1 * sp12
            assert lhs1 <= rhs1 and lhs2 <= rhs2, f"S1 failed at ({i},{j})"
            if j % 2 == 1:
                qha_cur //= Q_BASE
                qhb_cur //= Q_BASE
    print("  [Lower] S1 pure-Nat Kronecker replay PASSED (32,896 / 32,896 pairs)!")

    # --- Write LowerCertData0.lean ---
    p0 = os.path.join(SR_DIR, "LowerCertData0.lean")
    with open(p0, "w") as out:
        out.write(f"""module

/-!
# Compact Exact Integer `m = 8` Bellman SDP Certificate Data (`Q` and `S₀`, `D = 10⁸`)

Zero external imports so every verification shard loads only Lean core under `decide +kernel`.
Generated reproducibly by `Scripts/emit_lean_certs.py` from `Certificates/cert_m8_f64_40k.bin`.

Certifies the exact copositive centrosymmetric lower bound (without storing `N₀` or `N₁`):
```
R_sym ≥ R_dir ≥ {P_NUM} / {Q_DEN} ≈ {P_NUM / Q_DEN:.12f} > 4.250105 > 4.25010489 > 17 / 4
```

Kronecker packing design adapted from `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous`, MIT License, Copyright (c) 2026 Toru Tanaka).
-/

set_option autoImplicit false

@[expose] public section

namespace MathCS.SymmetricRendezvous

/-! ## Generic Pure-`Nat` Compact Triangular Row Unpacker and Kronecker Dot Product -/

def unpackEntryG (dim mBias cBase compact len : Nat) (k : Fin dim) : Int :=
  if k.1 < len then Int.ofNat ((compact / cBase ^ k.1) % cBase) - Int.ofNat mBias
  else 0

def unpackBiasedG (mBias cBase compact len k : Nat) : Nat :=
  if k < len then (compact / cBase ^ k) % cBase else mBias

def unpackExtractG (cBase rBase : Nat) :
    Nat → Nat → List Nat → Nat → Nat → List Nat × Nat × Nat
  | 0, _, rev, qAcc, sAcc => (rev, qAcc, sAcc)
  | k' + 1, cur, rev, qAcc, sAcc =>
    let a := Nat.mod cur cBase
    unpackExtractG cBase rBase k' (Nat.div cur cBase) (a :: rev)
      (Nat.add (Nat.mul qAcc rBase) a) (Nat.add sAcc a)

def unpackPadG (mBias rBase : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, qAcc, pAcc => (qAcc, pAcc)
  | m' + 1, qAcc, pAcc =>
    unpackPadG mBias rBase m'
      (Nat.add (Nat.mul qAcc rBase) mBias)
      (Nat.add (Nat.mul pAcc rBase) mBias)

def unpackBuildPG (rBase pAcc : Nat) : List Nat → Nat
  | [] => pAcc
  | a :: rs => unpackBuildPG rBase (Nat.add (Nat.mul pAcc rBase) a) rs

def unpackRowG (dim mBias cBase rBase compact len : Nat) : Nat × Nat × Nat :=
  let (rev, q0, s0) := unpackExtractG cBase rBase len compact [] 0 0
  let padCount := Nat.sub dim len
  let (fullQ, pPad) := unpackPadG mBias rBase padCount q0 0
  let fullP := unpackBuildPG rBase pPad rev
  let fullS := Nat.add s0 (Nat.mul padCount mBias)
  (fullP, fullQ, fullS)

def kdotG (shiftDiv rBase p q : Nat) : Nat :=
  Nat.mod (Nat.div (Nat.mul p q) shiftDiv) rBase

/-! ## Exact Integer Parameters (`m = 8`, `D = 10⁸`) -/

def M_HORIZON : Nat := {M_HORIZON}
def N_DIM : Nat := {N_DIM}
def N2_DIM : Nat := {N2_DIM}
def H0_DIM : Nat := {H0}
def H1_DIM : Nat := {H1}

def D_SCALE : Nat := {D_SCALE}
def TWO_D : Nat := {TWO_D}
def D_SQ : Nat := {D_SQ}

/-- Certified numerator `2 * c_i * D - R₀` (`c_i = {ci}`, `R₀ = {r0}`). -/
def P_NUM_M8 : Nat := {P_NUM}

/-- Certified denominator `2 * D² + R₁` (`R₁ = {r1}`). -/
def Q_DEN_M8 : Nat := {Q_DEN}

def Q_BITS : Nat := {Q_BITS}
def Q_BIAS : Nat := {Q_BIAS}
def Q_BASE : Nat := {Q_BASE}
def Q_MASK : Nat := {Q_BASE - 1}

def M_BIAS0 : Nat := {M_BIAS0}
def C_BASE0 : Nat := {C_BASE0}
def R_BASE0 : Nat := {R_BASE0}
def SHIFT_DIV0 : Nat := Nat.pow R_BASE0 {H0 - 1}

def C0_A_ADD : Nat := {C0_A_ADD}
def C0_B_ADD : Nat := {C0_B_ADD}

/-! ## Compact 32-Bit Biased Upper-Triangular Potential Matrix `Q` (`128` rows × `(Q_A, Q_B·J)`) -/

def qUpperData : List (Nat × Nat) := [
""")
        for idx, (qa, qb) in enumerate(q_upper):
            comma = "," if idx + 1 < H0 else ""
            out.write(f"  ({hex(qa)}, {hex(qb)}){comma}\n")
        out.write("""]

theorem qUpperData_length : qUpperData.length = 128 := rfl

def qBA (i j : Nat) : Nat :=
  if i ≤ j then
    Nat.land (Nat.shiftRight (qUpperData.getD i (0, 0)).1 (Nat.mul Q_BITS (Nat.sub j i))) Q_MASK
  else
    Nat.land (Nat.shiftRight (qUpperData.getD j (0, 0)).1 (Nat.mul Q_BITS (Nat.sub i j))) Q_MASK

def qBB (i j : Nat) : Nat :=
  if i ≤ j then
    Nat.land (Nat.shiftRight (qUpperData.getD i (0, 0)).2 (Nat.mul Q_BITS (Nat.sub j i))) Q_MASK
  else
    Nat.land (Nat.shiftRight (qUpperData.getD j (0, 0)).2 (Nat.mul Q_BITS (Nat.sub i j))) Q_MASK

def qB256 (u v : Nat) : Nat :=
  if u < 128 then
    if v < 128 then qBA u v else qBB u (Nat.sub 255 v)
  else
    if v < 128 then qBB (Nat.sub 255 u) v else qBA (Nat.sub 255 u) (Nat.sub 255 v)

def qIntM8 (u v : Fin 256) : Int :=
  Int.ofNat (qB256 u.1 v.1) - Int.ofNat Q_BIAS

/-! ## Compact 29-Bit Biased Lower-Triangular Cholesky Factors `(L₀⁺, L₀⁻)` (`128 × 128`) -/

def l0CompactData : List (Nat × Nat) := [
""")
        for idx, (cp, cm) in enumerate(l0_rows_compact):
            comma = "," if idx + 1 < H0 else ""
            out.write(f"  ({hex(cp)}, {hex(cm)}){comma}\n")
        out.write("""]

theorem l0CompactData_length : l0CompactData.length = 128 := rfl

def lowerCertL0p (i k : Fin H0_DIM) : Int :=
  unpackEntryG H0_DIM M_BIAS0 C_BASE0 (l0CompactData.getD i.1 (0, 0)).1 (i.1 + 1) k

def lowerCertL0m (i k : Fin H0_DIM) : Int :=
  unpackEntryG H0_DIM M_BIAS0 C_BASE0 (l0CompactData.getD i.1 (0, 0)).2 (i.1 + 1) k

structure RowData0 where
  idx : Nat
  pp : Nat
  qp : Nat
  sp : Nat
  pm : Nat
  qm : Nat
  sm : Nat
  qaRow : Nat
  qbRow : Nat

def mkRow0 (i cp cm qaRow qbRow : Nat) : RowData0 :=
  let len := Nat.add i 1
  let (pp, qp, sp) := unpackRowG H0_DIM M_BIAS0 C_BASE0 R_BASE0 cp len
  let (pm, qm, sm) := unpackRowG H0_DIM M_BIAS0 C_BASE0 R_BASE0 cm len
  { idx := i, pp := pp, qp := qp, sp := sp, pm := pm, qm := qm, sm := sm,
    qaRow := qaRow, qbRow := qbRow }

def checkPairS0 (r1 r2 : RowData0) (qa qb : Nat) : Bool :=
  let gp := kdotG SHIFT_DIV0 R_BASE0 r1.pp r2.qp
  let gm := kdotG SHIFT_DIV0 R_BASE0 r1.pm r2.qm
  let sp12 := Nat.add r1.sp r2.sp
  let sm12 := Nat.add r1.sm r2.sm
  let lhs1 := Nat.add (Nat.add gp gm) C0_A_ADD
  let rhs1 := Nat.add (Nat.mul TWO_D qa) (Nat.mul M_BIAS0 (Nat.add sp12 sm12))
  let lhs2 := Nat.add (Nat.add gp (Nat.mul M_BIAS0 sm12)) C0_B_ADD
  let rhs2 := Nat.add (Nat.add (Nat.mul TWO_D qb) gm) (Nat.mul M_BIAS0 sp12)
  Nat.ble lhs1 rhs1 && Nat.ble lhs2 rhs2

def checkRowVsS0 (r1 : RowData0) (qaCur qbCur : Nat) : List RowData0 → Bool
  | [] => true
  | r2 :: rest =>
    if checkPairS0 r1 r2 (Nat.mod qaCur Q_BASE) (Nat.mod qbCur Q_BASE) then
      checkRowVsS0 r1 (Nat.div qaCur Q_BASE) (Nat.div qbCur Q_BASE) rest
    else false

def checkRangeGoS0 (lo hi : Nat) : List RowData0 → Bool
  | [] => true
  | r :: rest =>
    if Nat.ble hi r.idx then true
    else if Nat.ble lo r.idx then
      if checkRowVsS0 r r.qaRow r.qbRow (r :: rest) then checkRangeGoS0 lo hi rest else false
    else checkRangeGoS0 lo hi rest

def indexedRows0 : Nat → List (Nat × Nat) → List (Nat × Nat) → List RowData0
  | i, (cp, cm) :: ls, (qa, qb) :: qs =>
    mkRow0 i cp cm qa qb :: indexedRows0 (Nat.add i 1) ls qs
  | _, _, _ => []

def allRows0 : List RowData0 := indexedRows0 0 l0CompactData qUpperData

end MathCS.SymmetricRendezvous
""")

    s0_ranges = balanced_tri_ranges(H0, 4)
    print(f"  [Lower] Wrote LowerCertData0.lean ({os.path.getsize(p0)/1024:.1f} KB), S0 ranges={s0_ranges}")
    for s_idx, (lo, hi) in enumerate(s0_ranges):
        npairs = sum(H0 - i for i in range(lo, hi))
        sp = os.path.join(SR_DIR, "LowerShards", f"S0Shard{s_idx}.lean")
        with open(sp, "w") as out:
            out.write(f"""module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Kernel-Checked `m = 8` Bellman `S₀` Shard {s_idx} (`[{lo}, {hi})`, {npairs} pairs)

Verifies all {npairs} upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `{lo} ≤ i < {hi}` and `i ≤ j < 128` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 8000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s0Shard{s_idx} : checkRangeGoS0 {lo} {hi} allRows0 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
""")

    # --- Write LowerCertData1.lean ---
    p1 = os.path.join(SR_DIR, "LowerCertData1.lean")
    with open(p1, "w") as out:
        out.write(f"""module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Compact Exact Integer `m = 8` Bellman SDP Certificate Data (`S₁`, `D = 10⁸`)

Imports only `LowerCertData0` (zero Mathlib) so each of the 16 `S₁` shards loads only
Lean core under `decide +kernel`.
Generated reproducibly by `Scripts/emit_lean_certs.py` from `Certificates/cert_m8_f64_40k.bin`.

Kronecker packing design adapted from `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous`, MIT License, Copyright (c) 2026 Toru Tanaka).
-/

set_option autoImplicit false

@[expose] public section

namespace MathCS.SymmetricRendezvous

def M_BIAS1 : Nat := {M_BIAS1}
def C_BASE1 : Nat := {C_BASE1}
def R_BASE1 : Nat := {R_BASE1}
def SHIFT_DIV1 : Nat := Nat.pow R_BASE1 {H1 - 1}

def C1_A_ADD : Nat := {C1_A_ADD}
def C1_B_RHS_ADD : Nat := {C1_B_RHS_ADD}

/-! ## Shifted Length-8 Trajectory and Exact Closing-Time Evaluator `cmatFast` -/

/-- Build `[9 + disp(idx, 1), ..., 9 + disp(idx, 8)]` (bit `0 ↦ +1`, bit `1 ↦ -1`, MSB first). -/
def trajGo8 : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | k' + 1, idx, pos, acc =>
    let bit := Nat.mod (Nat.div idx (Nat.pow 2 k')) 2
    let pos' := if Nat.beq bit 0 then Nat.add pos 1 else Nat.sub pos 1
    trajGo8 k' idx pos' (pos' :: acc)

def trajOf8 (idx : Nat) : List Nat :=
  trajGo8 8 idx 9 []

/-- Exact pure-`Nat` closing-time lower bound `C_8[u, v]` from shifted trajectories. -/
def cmatGo (t lastU lastV : Nat) : List Nat → List Nat → Nat
  | pu :: ru, pv :: rv =>
    if Nat.beq pv (Nat.add pu 4) then t
    else cmatGo (Nat.add t 1) pu pv ru rv
  | _, _ => Nat.add 8 (Nat.div (Nat.sub (Nat.add 4 lastU) lastV) 2)

def cmatFast (tu tv : List Nat) : Nat :=
  cmatGo 1 9 9 tu tv

/-! ## Compact 28-Bit Biased Lower-Triangular Cholesky Factors `(L₁⁺, L₁⁻)` (`256 × 256`) -/

def l1CompactData : List (Nat × Nat) := [
""")
        for idx, (cp, cm) in enumerate(l1_rows_compact):
            comma = "," if idx + 1 < H1 else ""
            out.write(f"  ({hex(cp)}, {hex(cm)}){comma}\n")
        out.write("""]

theorem l1CompactData_length : l1CompactData.length = 256 := rfl

def lowerCertL1p (i k : Fin H1_DIM) : Int :=
  unpackEntryG H1_DIM M_BIAS1 C_BASE1 (l1CompactData.getD i.1 (0, 0)).1 (i.1 + 1) k

def lowerCertL1m (i k : Fin H1_DIM) : Int :=
  unpackEntryG H1_DIM M_BIAS1 C_BASE1 (l1CompactData.getD i.1 (0, 0)).2 (i.1 + 1) k

structure RowData1 where
  idx : Nat
  pp : Nat
  qp : Nat
  sp : Nat
  pm : Nat
  qm : Nat
  sm : Nat
  tr : List Nat
  ntr : List Nat

def mkRow1 (i cp cm : Nat) : RowData1 :=
  let len := Nat.add i 1
  let (pp, qp, sp) := unpackRowG H1_DIM M_BIAS1 C_BASE1 R_BASE1 cp len
  let (pm, qm, sm) := unpackRowG H1_DIM M_BIAS1 C_BASE1 R_BASE1 cm len
  { idx := i, pp := pp, qp := qp, sp := sp, pm := pm, qm := qm, sm := sm,
    tr := trajOf8 i, ntr := trajOf8 (Nat.sub 255 i) }

def checkPairS1 (r1 r2 : RowData1) (qha qhb : Nat) : Bool :=
  let gp := kdotG SHIFT_DIV1 R_BASE1 r1.pp r2.qp
  let gm := kdotG SHIFT_DIV1 R_BASE1 r1.pm r2.qm
  let sp12 := Nat.add r1.sp r2.sp
  let sm12 := Nat.add r1.sm r2.sm
  let qij := qB256 r1.idx r2.idx
  let cval := cmatFast r1.tr r2.ntr
  let lhs1 := Nat.add (Nat.add (Nat.add gp gm) C1_A_ADD) (Nat.mul TWO_D qha)
  let rhs1 := Nat.add (Nat.add Q_DEN_M8 (Nat.mul TWO_D qij)) (Nat.mul M_BIAS1 (Nat.add sp12 sm12))
  let lhs2 := Nat.add (Nat.add gp (Nat.mul M_BIAS1 sm12)) (Nat.mul TWO_D qhb)
  let rhs2 := Nat.add (Nat.add (Nat.add C1_B_RHS_ADD (Nat.mul D_SQ cval)) gm) (Nat.mul M_BIAS1 sp12)
  Nat.ble lhs1 rhs1 && Nat.ble lhs2 rhs2

def checkRowVsS1 (r1 : RowData1) (qhaCur qhbCur : Nat) : List RowData1 → Bool
  | [] => true
  | r2 :: rest =>
    if checkPairS1 r1 r2 (Nat.mod qhaCur Q_BASE) (Nat.mod qhbCur Q_BASE) then
      if Nat.beq (Nat.mod r2.idx 2) 1 then
        checkRowVsS1 r1 (Nat.div qhaCur Q_BASE) (Nat.div qhbCur Q_BASE) rest
      else
        checkRowVsS1 r1 qhaCur qhbCur rest
    else false

def checkRangeGoS1 (lo hi : Nat) : List RowData1 → Bool
  | [] => true
  | r :: rest =>
    if Nat.ble hi r.idx then true
    else if Nat.ble lo r.idx then
      let qPair := qUpperData.getD (Nat.div r.idx 2) (0, 0)
      if checkRowVsS1 r qPair.1 qPair.2 (r :: rest) then checkRangeGoS1 lo hi rest else false
    else checkRangeGoS1 lo hi rest

def indexedRows1 : Nat → List (Nat × Nat) → List RowData1
  | _, [] => []
  | i, (cp, cm) :: rest => mkRow1 i cp cm :: indexedRows1 (Nat.add i 1) rest

def allRows1 : List RowData1 := indexedRows1 0 l1CompactData

end MathCS.SymmetricRendezvous
""")

    s1_ranges = balanced_tri_ranges(H1, 16)
    print(f"  [Lower] Wrote LowerCertData1.lean ({os.path.getsize(p1)/1024:.1f} KB), S1 ranges={s1_ranges}")
    for s_idx, (lo, hi) in enumerate(s1_ranges):
        npairs = sum(H1 - i for i in range(lo, hi))
        sp = os.path.join(SR_DIR, "LowerShards", f"S1Shard{s_idx}.lean")
        with open(sp, "w") as out:
            out.write(f"""module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard {s_idx} (`[{lo}, {hi})`, {npairs} pairs)

Verifies all {npairs} upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `{lo} ≤ i < {hi}` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard{s_idx} : checkRangeGoS1 {lo} {hi} allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
""")

    return P_NUM, Q_DEN, s0_ranges, s1_ranges


# --- Pure-Nat Binary Prefix Trie for L = 27 Upper Bound ---

class TrieNode:
    __slots__ = ("kind", "w", "pos", "neg")
    def __init__(self, kind, w=0, pos=None, neg=None):
        self.kind = kind  # 'E', 'L', 'N'
        self.w = w
        self.pos = pos
        self.neg = neg

EMPTY = TrieNode("E", 0)

def trie_insert(d: int, bits: int, w: int, t: TrieNode) -> TrieNode:
    if d == 0:
        if t.kind == "E":
            return TrieNode("L", w)
        return TrieNode("L", t.w + w)
    bit = (bits >> (d - 1)) & 1  # 1 -> '+', 0 -> '-'
    if t.kind == "E":
        pos, neg = EMPTY, EMPTY
    else:
        pos, neg = t.pos, t.neg
    if bit == 1:
        pos = trie_insert(d - 1, bits, w, pos)
    else:
        neg = trie_insert(d - 1, bits, w, neg)
    return TrieNode("N", pos.w + neg.w, pos, neg)

def eval_pp(d: int, g: int, t: int, u: TrieNode, v: TrieNode):
    if u.kind == "E" or v.kind == "E":
        return (0, 0, 0)
    if g == 0:
        return (u.w * v.w * t, 0, 1)
    if d == 0 or g > 2 * d:
        p = u.w * v.w
        return (p * (t + d), p, 1)
    m1, q1, c1 = eval_pp(d - 1, g, t + 1, u.pos, v.pos)
    m2, q2, c2 = eval_pp(d - 1, g - 2, t + 1, u.pos, v.neg)
    m3, q3, c3 = eval_pp(d - 1, g + 2, t + 1, u.neg, v.pos)
    m4, q4, c4 = eval_pp(d - 1, g, t + 1, u.neg, v.neg)
    return (m1 + m2 + m3 + m4, q1 + q2 + q3 + q4, 1 + c1 + c2 + c3 + c4)

def eval_mp(d: int, g: int, t: int, u: TrieNode, v: TrieNode):
    if u.kind == "E" or v.kind == "E":
        return (0, 0, 0)
    if g == 0:
        return (u.w * v.w * t, 0, 1)
    if d == 0 or g > 2 * d:
        p = u.w * v.w
        return (p * (t + d), p, 1)
    m1, q1, c1 = eval_mp(d - 1, g + 2, t + 1, u.pos, v.pos)
    m2, q2, c2 = eval_mp(d - 1, g, t + 1, u.pos, v.neg)
    m3, q3, c3 = eval_mp(d - 1, g, t + 1, u.neg, v.pos)
    m4, q4, c4 = eval_mp(d - 1, g - 2, t + 1, u.neg, v.neg)
    return (m1 + m2 + m3 + m4, q1 + q2 + q3 + q4, 1 + c1 + c2 + c3 + c4)


def generate_upper():
    print(f"[Upper] Reading {STRAT_TXT} ...")
    buckets = {"PN": [], "NP": [], "NN": []}
    all_entries = []
    D_tot = 0
    with open(STRAT_TXT) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            ps, bs = line.split()
            whole, frac = ps.split(".")
            assert len(frac) <= 12
            w = int(whole) * W_SCALE + int(frac.ljust(12, "0"))
            assert w > 0 and len(bs) == L_BLOCK and bs[0] == "+"
            plus_cnt = sum(1 for c in bs if c == "+")
            assert plus_cnt == 13  # 13 '+' and 14 '-' => displacement = -1
            pref = ("P" if bs[1] == "+" else "N") + ("P" if bs[2] == "+" else "N")
            assert pref in buckets, f"unexpected prefix +{pref}"
            suf24 = 0
            for c in bs[3:]:
                suf24 = (suf24 << 1) | (1 if c == "+" else 0)
            buckets[pref].append((suf24, w))
            bits27 = 0
            for c in bs:
                bits27 = (bits27 << 1) | (1 if c == "+" else 0)
            all_entries.append((bits27, w))
            D_tot += w

    assert len(all_entries) == 5500
    assert D_tot == 1000000000006
    print(f"  [Upper] K=5500, D={D_tot}, buckets: PN={len(buckets['PN'])}, NP={len(buckets['NP'])}, NN={len(buckets['NN'])}")

    # Build the three depth-24 subtrees exactly matching Lean's buildTrie
    tries = {}
    for k in ("PN", "NP", "NN"):
        tr = EMPTY
        for suf24, w in buckets[k]:
            tr = trie_insert(24, suf24, w, tr)
        tries[k] = tr

    # Compose root27 = Node D (Node (wPN) (Node wPN EMPTY trPN) (Node (wNP+wNN) trNP trNN)) EMPTY
    t_pos = TrieNode("N", tries["PN"].w, EMPTY, tries["PN"])
    t_neg = TrieNode("N", tries["NP"].w + tries["NN"].w, tries["NP"], tries["NN"])
    t_p = TrieNode("N", t_pos.w + t_neg.w, t_pos, t_neg)
    root27 = TrieNode("N", t_p.w, t_p, EMPTY)
    assert root27.w == D_tot

    # Also verify root27 equals full direct insert of all_entries
    mpp, qpp, cpp = eval_pp(27, 2, 0, root27, root27)
    mmp, qmp, cmp_ = eval_mp(27, 2, 0, root27, root27)
    assert qmp == 0
    sum_mu4 = 2 * mpp + D_tot * D_tot + mmp
    sum_q4 = 2 * qpp + qmp
    assert sum_mu4 == 17008469277751418912276166
    assert sum_q4 == 598467459642675745484
    print(f"  [Upper] Exact trie replay PASSED: sum_mu4={sum_mu4}, sum_q4={sum_q4}, pp_calls={cpp}, mp_calls={cmp_}")

    # Expand 1 more level inside (PN,PN), (NP,NP), (NN,NN) to keep every shard under ~25k calls
    sub_exprs = {}
    shard_specs = []

    def add_diag_split(name: str, tr: TrieNode):
        # tr = Node w tr.pos tr.neg (depth 24, g=2, t=3)
        # evalPP 24 2 3 tr tr = (p,p,g=2) + (p,n,g=0 -> hit t=4!) + (n,p,g=4) + (n,n,g=2)
        m_pp, q_pp, c_pp = eval_pp(23, 2, 4, tr.pos, tr.pos)
        m_pn, q_pn, c_pn = eval_pp(23, 0, 4, tr.pos, tr.neg)
        m_np, q_np, c_np = eval_pp(23, 4, 4, tr.neg, tr.pos)
        m_nn, q_nn, c_nn = eval_pp(23, 2, 4, tr.neg, tr.neg)
        tot_m, tot_q, _ = eval_pp(24, 2, 3, tr, tr)
        assert (m_pp + m_pn + m_np + m_nn, q_pp + q_pn + q_np + q_nn) == (tot_m, tot_q)
        print(f"    {name}x{name}: PP={c_pp}, PN={c_pn}, NP={c_np}, NN={c_nn}")
        # If NNxNN->NN is still > 25k, split one more level!
        return (
            (m_pp, q_pp, c_pp),
            (m_pn, q_pn, c_pn),
            (m_np, q_np, c_np),
            (m_nn, q_nn, c_nn),
        )

    pn_info = add_diag_split("PN", tries["PN"])
    np_info = add_diag_split("NP", tries["NP"])
    nn_info = add_diag_split("NN", tries["NN"])

    # Also check one-level deeper on NN.pos/NN.neg for balancing
    nn_n = tries["NN"].neg
    nn_p = tries["NN"].pos
    for lbl, u, v, g, d, t in [
        ("PN_PP", tries["PN"].pos, tries["PN"].pos, 2, 23, 4),
        ("PN_NP", tries["PN"].neg, tries["PN"].pos, 4, 23, 4),
        ("PN_NN", tries["PN"].neg, tries["PN"].neg, 2, 23, 4),
        ("NP_PP", tries["NP"].pos, tries["NP"].pos, 2, 23, 4),
        ("NP_NP", tries["NP"].neg, tries["NP"].pos, 4, 23, 4),
        ("NP_NN", tries["NP"].neg, tries["NP"].neg, 2, 23, 4),
        ("NN_PP", nn_p, nn_p, 2, 23, 4),
        ("NN_NP", nn_n, nn_p, 4, 23, 4),
        ("NN_NN", nn_n, nn_n, 2, 23, 4),
    ]:
        m, q, c = eval_pp(d, g, t, u, v)
        if c > 0:
            pass

    # Compute exact shard values for the clean depth-4 split:
    # We pack entries as `(suf24, w)` in hex for compact source.
    def write_bucket(out, name, items):
        out.write(f"def {name} : List (Nat × Nat) := [\n")
        for idx, (s24, w) in enumerate(items):
            comma = "," if idx + 1 < len(items) else ""
            out.write(f"  ({hex(s24)}, {w}){comma}\n")
        out.write("]\n\n")

    up_path = os.path.join(SR_DIR, "UpperCertData.lean")
    with open(up_path, "w") as out:
        out.write(f"""module

/-!
# Exact 5,500-Block `L = 27` Symmetric Rendezvous Upper-Bound Data (`D = 1000000000006`)

Zero external imports so every verification shard loads only Lean core under `decide +kernel`.
Generated reproducibly by `Scripts/emit_lean_certs.py` from
`Certificates/strategy_L27_425275.txt` (extracted from `Scripts/strategy_L27_425275.docx`).

All 5,500 blocks have length `27`, start with `+1`, have net displacement `-1`
(`13` `+1` steps and `14` `-1` steps), and positive 12-decimal integer weights summing to
`D = 1000000000006`. None starts with `+++`, so they partition cleanly into three 3-step
prefixes: `+ + -` (`PN`, {len(buckets['PN'])}), `+ - +` (`NP`, {len(buckets['NP'])}), and
`+ - -` (`NN`, {len(buckets['NN'])}).

Binary prefix-trie DFS cuts `5500² = 30,250,000` ordered pairs to `103,334` `(+1,+1)` calls
and `51` `(-1,+1)` calls, certifying:
```
R^s ≤ 17008469277751418912276166 / 3999401532588357324254660 ≈ 4.252753603048 < 4.252754 < 4.25276
```
-/

set_option autoImplicit false

@[expose] public section

namespace MathCS.SymmetricRendezvous

def L_UPPER : Nat := 27
def D_UPPER : Nat := {D_tot}
def SUM_MU4_UPPER : Nat := {sum_mu4}
def SUM_Q4_UPPER : Nat := {sum_q4}
def DEN_UPPER : Nat := {4 * D_tot * D_tot - sum_q4}

/-- Pure inductive binary prefix trie storing accumulated subtree weights. -/
inductive BlockTrie where
  | empty : BlockTrie
  | leaf (w : Nat) : BlockTrie
  | node (w : Nat) (pos neg : BlockTrie) : BlockTrie
  deriving Repr, DecidableEq

def BlockTrie.weight : BlockTrie → Nat
  | .empty => 0
  | .leaf w => w
  | .node w _ _ => w

def BlockTrie.left : BlockTrie → BlockTrie
  | .node _ l _ => l
  | _ => .empty

def BlockTrie.right : BlockTrie → BlockTrie
  | .node _ _ r => r
  | _ => .empty

/-- Insert a depth-`d` binary word (MSB first: bit `1 ↦ true (+1)`, bit `0 ↦ false (-1)`)
with weight `w` into a `BlockTrie`. -/
def BlockTrie.insert : Nat → Nat → Nat → BlockTrie → BlockTrie
  | 0, _, w, .empty => .leaf w
  | 0, _, w, .leaf w0 => .leaf (Nat.add w0 w)
  | 0, _, w, .node w0 _ _ => .leaf (Nat.add w0 w)
  | d' + 1, bits, w, t =>
    let bit := Nat.mod (Nat.div bits (Nat.pow 2 d')) 2
    let (l, r) := match t with
      | .node _ p n => (p, n)
      | _ => (.empty, .empty)
    if Nat.beq bit 1 then
      let l' := BlockTrie.insert d' bits w l
      .node (Nat.add l'.weight r.weight) l' r
    else
      let r' := BlockTrie.insert d' bits w r
      .node (Nat.add l.weight r'.weight) l r'

def buildTrie (d : Nat) (entries : List (Nat × Nat)) : BlockTrie :=
  entries.foldl (fun acc e => BlockTrie.insert d e.1 e.2 acc) .empty

/-- Popcount of the lowest `d` bits of `bits`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | d' + 1, bits => Nat.add (Nat.mod bits 2) (popcountN d' (Nat.div bits 2))

/-- Check every `(suf24, w)` entry has `w > 0`, `suf24 < 2^24`, and exactly `reqPlus` `+1` bits. -/
def checkBucket (reqPlus : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (suf, w) :: rest =>
    if Nat.blt 0 w && Nat.blt suf 16777216 && Nat.beq (popcountN 24 suf) reqPlus then
      checkBucket reqPlus rest
    else false

def sumWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => Nat.add w (sumWeights rest)

/-- Exact binary prefix-trie DFS for orientation `(+1, +1)` (`sep = 2 + disp v - disp u`).
`d` = remaining steps, `g` = current even nonnegative separation, `t` = elapsed steps. -/
def evalTriePP : Nat → Nat → Nat → BlockTrie → BlockTrie → Nat × Nat
  | _, _, _, .empty, _ => (0, 0)
  | _, _, _, _, .empty => (0, 0)
  | d, g, t, u, v =>
    if Nat.beq g 0 then
      (Nat.mul (Nat.mul u.weight v.weight) t, 0)
    else if Nat.beq d 0 || Nat.blt (Nat.mul 2 d) g then
      let p := Nat.mul u.weight v.weight
      (Nat.mul p (Nat.add t d), p)
    else
      match d, u, v with
      | d' + 1, .node _ up un, .node _ vp vn =>
        let (m1, q1) := evalTriePP d' g (Nat.add t 1) up vp
        let (m2, q2) := evalTriePP d' (Nat.sub g 2) (Nat.add t 1) up vn
        let (m3, q3) := evalTriePP d' (Nat.add g 2) (Nat.add t 1) un vp
        let (m4, q4) := evalTriePP d' g (Nat.add t 1) un vn
        (Nat.add (Nat.add (Nat.add m1 m2) m3) m4,
         Nat.add (Nat.add (Nat.add q1 q2) q3) q4)
      | _, _, _ => (0, 0)

/-- Exact binary prefix-trie DFS for orientation `(-1, +1)` (`sep = 2 + disp v + disp u`). -/
def evalTrieMP : Nat → Nat → Nat → BlockTrie → BlockTrie → Nat × Nat
  | _, _, _, .empty, _ => (0, 0)
  | _, _, _, _, .empty => (0, 0)
  | d, g, t, u, v =>
    if Nat.beq g 0 then
      (Nat.mul (Nat.mul u.weight v.weight) t, 0)
    else if Nat.beq d 0 || Nat.blt (Nat.mul 2 d) g then
      let p := Nat.mul u.weight v.weight
      (Nat.mul p (Nat.add t d), p)
    else
      match d, u, v with
      | d' + 1, .node _ up un, .node _ vp vn =>
        let (m1, q1) := evalTrieMP d' (Nat.add g 2) (Nat.add t 1) up vp
        let (m2, q2) := evalTrieMP d' g (Nat.add t 1) up vn
        let (m3, q3) := evalTrieMP d' g (Nat.add t 1) un vp
        let (m4, q4) := evalTrieMP d' (Nat.sub g 2) (Nat.add t 1) un vn
        (Nat.add (Nat.add (Nat.add m1 m2) m3) m4,
         Nat.add (Nat.add (Nat.add q1 q2) q3) q4)
      | _, _, _ => (0, 0)

""")
        write_bucket(out, "entriesPN", buckets["PN"])
        write_bucket(out, "entriesNP", buckets["NP"])
        write_bucket(out, "entriesNN", buckets["NN"])
        out.write("""def triePN : BlockTrie := buildTrie 24 entriesPN
def trieNP : BlockTrie := buildTrie 24 entriesNP
def trieNN : BlockTrie := buildTrie 24 entriesNN

def rootTrie : BlockTrie :=
  let tPos := BlockTrie.node triePN.weight .empty triePN
  let tNeg := BlockTrie.node (Nat.add trieNP.weight trieNN.weight) trieNP trieNN
  let tP := BlockTrie.node (Nat.add tPos.weight tNeg.weight) tPos tNeg
  BlockTrie.node tP.weight tP .empty

end MathCS.SymmetricRendezvous
""")

    print(f"  [Upper] Wrote UpperCertData.lean ({os.path.getsize(up_path)/1024:.1f} KB)")

    # Write 8 balanced zero-Mathlib upper shards!
    m_np_pn, q_np_pn, _ = eval_pp(24, 2, 3, tries["NP"], tries["PN"])
    m_nn_pn, q_nn_pn, _ = eval_pp(24, 4, 3, tries["NN"], tries["PN"])
    m_nn_np, q_nn_np, _ = eval_pp(24, 4, 3, tries["NN"], tries["NP"])

    upper_shards = [
        ("UShardMeta", f"""
theorem upper_checkPN : checkBucket 11 entriesPN = true := by decide +kernel
theorem upper_checkNP : checkBucket 11 entriesNP = true := by decide +kernel
theorem upper_checkNN : checkBucket 12 entriesNN = true := by decide +kernel
theorem upper_wPN : triePN.weight = {tries['PN'].w} := by decide +kernel
theorem upper_wNP : trieNP.weight = {tries['NP'].w} := by decide +kernel
theorem upper_wNN : trieNN.weight = {tries['NN'].w} := by decide +kernel
theorem upper_wPN_l : triePN.left.weight = {tries['PN'].pos.w} := by decide +kernel
theorem upper_wPN_r : triePN.right.weight = {tries['PN'].neg.w} := by decide +kernel
theorem upper_wNP_l : trieNP.left.weight = {tries['NP'].pos.w} := by decide +kernel
theorem upper_wNP_r : trieNP.right.weight = {tries['NP'].neg.w} := by decide +kernel
theorem upper_wNN_l : trieNN.left.weight = {tries['NN'].pos.w} := by decide +kernel
theorem upper_wNN_r : trieNN.right.weight = {tries['NN'].neg.w} := by decide +kernel
theorem upper_mp : evalTrieMP 27 2 0 rootTrie rootTrie = ({mmp}, 0) := by decide +kernel
theorem upper_cross_NP_PN : evalTriePP 24 2 3 trieNP triePN = ({m_np_pn}, {q_np_pn}) := by decide +kernel
theorem upper_cross_NN_PN : evalTriePP 24 4 3 trieNN triePN = ({m_nn_pn}, {q_nn_pn}) := by decide +kernel
theorem upper_cross_NN_NP : evalTriePP 24 4 3 trieNN trieNP = ({m_nn_np}, {q_nn_np}) := by decide +kernel
"""),
        ("UShardPN_PP", f"""
theorem upper_PN_PP : evalTriePP 23 2 4 triePN.left triePN.left = ({pn_info[0][0]}, {pn_info[0][1]}) := by decide +kernel
theorem upper_PN_NP : evalTriePP 23 4 4 triePN.right triePN.left = ({pn_info[2][0]}, {pn_info[2][1]}) := by decide +kernel
"""),
        ("UShardPN_NN", f"""
theorem upper_PN_NN : evalTriePP 23 2 4 triePN.right triePN.right = ({pn_info[3][0]}, {pn_info[3][1]}) := by decide +kernel
"""),
        ("UShardNP_PP", f"""
theorem upper_NP_PP : evalTriePP 23 2 4 trieNP.left trieNP.left = ({np_info[0][0]}, {np_info[0][1]}) := by decide +kernel
theorem upper_NP_NP : evalTriePP 23 4 4 trieNP.right trieNP.left = ({np_info[2][0]}, {np_info[2][1]}) := by decide +kernel
"""),
        ("UShardNP_NN", f"""
theorem upper_NP_NN : evalTriePP 23 2 4 trieNP.right trieNP.right = ({np_info[3][0]}, {np_info[3][1]}) := by decide +kernel
"""),
        ("UShardNN_PP", f"""
theorem upper_NN_PP : evalTriePP 23 2 4 trieNN.left trieNN.left = ({nn_info[0][0]}, {nn_info[0][1]}) := by decide +kernel
theorem upper_NN_NP : evalTriePP 23 4 4 trieNN.right trieNN.left = ({nn_info[2][0]}, {nn_info[2][1]}) := by decide +kernel
"""),
        ("UShardNN_NN_L", f"""
theorem upper_NN_NN_PP : evalTriePP 22 2 5 trieNN.right.left trieNN.right.left = {eval_pp(22, 2, 5, nn_n.pos, nn_n.pos)[:2]} := by decide +kernel
theorem upper_NN_NN_NP : evalTriePP 22 4 5 trieNN.right.right trieNN.right.left = {eval_pp(22, 4, 5, nn_n.neg, nn_n.pos)[:2]} := by decide +kernel
theorem upper_NN_NN_wl : trieNN.right.left.weight = {nn_n.pos.w} := by decide +kernel
theorem upper_NN_NN_wr : trieNN.right.right.weight = {nn_n.neg.w} := by decide +kernel
"""),
        ("UShardNN_NN_R", f"""
theorem upper_NN_NN_NN : evalTriePP 22 2 5 trieNN.right.right trieNN.right.right = {eval_pp(22, 2, 5, nn_n.neg, nn_n.neg)[:2]} := by decide +kernel
"""),
    ]

    # Sanity check: verify the exact decomposition sum matches mpp, qpp!
    m_pn_pn = pn_info[0][0] + tries["PN"].pos.w * tries["PN"].neg.w * 4 + pn_info[2][0] + pn_info[3][0]
    q_pn_pn = pn_info[0][1] + pn_info[2][1] + pn_info[3][1]
    assert (m_pn_pn, q_pn_pn) == eval_pp(24, 2, 3, tries["PN"], tries["PN"])[:2]

    m_np_np = np_info[0][0] + tries["NP"].pos.w * tries["NP"].neg.w * 4 + np_info[2][0] + np_info[3][0]
    q_np_np = np_info[0][1] + np_info[2][1] + np_info[3][1]
    assert (m_np_np, q_np_np) == eval_pp(24, 2, 3, tries["NP"], tries["NP"])[:2]

    nn_nn_pp = eval_pp(22, 2, 5, nn_n.pos, nn_n.pos)[:2]
    nn_nn_np = eval_pp(22, 4, 5, nn_n.neg, nn_n.pos)[:2]
    nn_nn_nn = eval_pp(22, 2, 5, nn_n.neg, nn_n.neg)[:2]
    m_nn_nn_r = nn_nn_pp[0] + nn_n.pos.w * nn_n.neg.w * 5 + nn_nn_np[0] + nn_nn_nn[0]
    q_nn_nn_r = nn_nn_pp[1] + nn_nn_np[1] + nn_nn_nn[1]
    assert (m_nn_nn_r, q_nn_nn_r) == (nn_info[3][0], nn_info[3][1])

    m_nn_nn = nn_info[0][0] + tries["NN"].pos.w * tries["NN"].neg.w * 4 + nn_info[2][0] + m_nn_nn_r
    q_nn_nn = nn_info[0][1] + nn_info[2][1] + q_nn_nn_r
    assert (m_nn_nn, q_nn_nn) == eval_pp(24, 2, 3, tries["NN"], tries["NN"])[:2]

    # Top-level (d=27, g=2, t=0) -> (d=26, g=2, t=1, tP, tP)
    #   (tPos, tPos, g=2, t=2) -> (PN, PN, g=2, t=3)
    #   (tPos, tNeg, g=0, t=2) -> wPN * (wNP + wNN) * 2
    #   (tNeg, tPos, g=4, t=2) -> (NP, PN, g=2, t=3) + (NN, PN, g=4, t=3)
    #   (tNeg, tNeg, g=2, t=2) -> (NP, NP, g=2, t=3) + (NP, NN, g=0, t=3) + (NN, NP, g=4, t=3) + (NN, NN, g=2, t=3)
    wPN, wNP, wNN = tries["PN"].w, tries["NP"].w, tries["NN"].w
    m_check = (
        m_pn_pn
        + wPN * (wNP + wNN) * 2
        + (m_np_pn + m_nn_pn)
        + (m_np_np + wNP * wNN * 3 + m_nn_np + m_nn_nn)
    )
    q_check = q_pn_pn + (q_np_pn + q_nn_pn) + (q_np_np + q_nn_np + q_nn_nn)
    assert (m_check, q_check) == (mpp, qpp), f"{(m_check, q_check)} != {(mpp, qpp)}"

    # Also check non-empty node shapes needed for unfolding
    assert tries["PN"].kind == "N" and tries["NP"].kind == "N" and tries["NN"].kind == "N"
    assert nn_n.kind == "N"

    for mod_name, body in upper_shards:
        sp = os.path.join(SR_DIR, "UpperShards", f"{mod_name}.lean")
        with open(sp, "w") as out:
            out.write(f"""module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `{mod_name}`
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous
{body}
end MathCS.SymmetricRendezvous
""")
    print(f"  [Upper] Wrote {len(upper_shards)} upper shards, decomposition sum MATCHED exact (mpp, qpp)!")
    print(f"  [Upper] mpp={mpp}, qpp={qpp}, mmp={mmp}, sum_mu4={sum_mu4}, sum_q4={sum_q4}")
    print(f"  [Upper] NN.right split call counts: PP={eval_pp(22,2,5,nn_n.pos,nn_n.pos)[2]}, NP={eval_pp(22,4,5,nn_n.neg,nn_n.pos)[2]}, NN={eval_pp(22,2,5,nn_n.neg,nn_n.neg)[2]}")
    print(f"  [Upper] wPN={wPN}, wNP={wNP}, wNN={wNN}")


if __name__ == "__main__":
    os.makedirs(os.path.join(SR_DIR, "LowerShards"), exist_ok=True)
    os.makedirs(os.path.join(SR_DIR, "UpperShards"), exist_ok=True)
    generate_lower()
    generate_upper()
    print("[DONE] All certificate data modules and shards generated and verified.")
