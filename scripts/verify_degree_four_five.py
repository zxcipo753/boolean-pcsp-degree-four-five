#!/usr/bin/env python3
"""Exact finite calculations accompanying Boolean promise CSPs in degrees four and five.

Run with Python 3.8 or later. Only the standard library is required.
Counts record executed predicates, including individual rows in exhaustive tests.
"""
import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
from tempfile import NamedTemporaryFile


counts = Counter()


def check(ok, label):
    if not ok:
        raise AssertionError(label)
    counts[label] += 1


def weight(word):
    return bin(word).count("1")


def bit(x, i):
    return (x >> i) & 1


def dot(x, y):
    return weight(x & y) & 1


def table(n, f):
    return sum((f(x) & 1) << x for x in range(1 << n))


def coefficients(n, f):
    a = [f(x) for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if bit(x, i):
                a[x] ^= a[x ^ (1 << i)]
    return {x for x, value in enumerate(a) if value}


def degree(n, f):
    return max((weight(x) for x in coefficients(n, f)), default=-1)


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def polar(q, x, y):
    return q(x ^ y) ^ q(x) ^ q(y) ^ q(0)


def polar_rank(q, basis):
    return rank(sum(polar(q, x, y) << j for j, y in enumerate(basis))
                for x in basis)


def test_minimum_spaces():
    # a is bit 0; the other seven coordinates are t.
    n, one, a, linear = 8, 255, 1, 254

    def q(x):
        return bit(weight(x >> 1), 1)

    def f(x):
        return bit(x, 0) & dot(linear, x) & q(x)

    def tangent(excluded):
        t = [1 << j for j in range(1, n) if j != excluded]
        return [v ^ t[-1] for v in t[:-1]]

    check(degree(n, f) == 4 and f(one) == 1, "gated e3 degree and pins")
    check(polar_rank(q, tangent(None)) == 6, "active quadratic rank")
    spaces = set()
    for i in range(1, n):
        def changed(x):
            return q(x) ^ ((1 ^ bit(x, 0)) & bit(x, i))

        singleton = 1 << i
        for x in range(1 << n):
            check(f(x) == (bit(x, 0) & dot(linear, x) & changed(x)),
                  "all alternative decoders")
            check(polar(changed, one, x) == dot(a ^ singleton, x),
                  "alternative diagonal polar")
        check(polar_rank(changed, tangent(i)) == 4, "rank on alternative kernel")
        spaces.add(frozenset(i1 ^ i2 ^ i3
                             for i1, i2, i3 in product((0, a), (0, linear), (0, singleton))))
    check(len(spaces) == 7, "distinct spaces on the nonminimum level")

    # Exhaust every 2-plane in the eight-dimensional dual. A codimension-two
    # active flat which is a union of its atoms must be one entire atom.
    words = [table(n, lambda x: dot(x, w)) for w in range(1 << n)]
    active = words[a] & words[linear]
    full = (1 << (1 << n)) - 1
    found, count = [], 0
    for u, v in combinations(range(1, 1 << n), 2):
        if v >= u ^ v:
            continue
        count += 1
        cells = ((words[u] ^ iu) & (words[v] ^ iv)
                 for iu, iv in product((0, full), repeat=2))
        if active in cells:
            found.append((u, v, u ^ v))
    check(count == 10795 and found == [(a, linear, a ^ linear)], "unique minimum plane")
    return {"planes": count, "minimum_planes": len(found), "other_spaces": len(spaces)}


def test_cubic_collisions():
    # Effective coordinates s,b,u,v,p,q,h,p0+p0'. Global complement toggles
    # s,b only. The other six readings are independent pair differences.
    one, w = 3, 1

    def lower(x):
        bform = bit(x, 2) & bit(x, 3)
        return bit(x, 0) ^ bit(x, 7), bit(x, 0) ^ bform

    def cubic(x):
        return ((bit(x, 1) & bit(x, 2) & bit(x, 3)) ^
                (bit(x, 4) & bit(x, 5) & bit(x, 6)))

    def scalar(x):
        linear, quadratic = lower(x)
        return quadratic ^ (linear & cubic(x))

    def mixed(x):
        extra_q = bit(x, 1) ^ (bit(x, 4) & bit(x, 6))
        return (lower(x)[1] & extra_q) ^ (bit(x, 8) & cubic(x))

    old = (0, one, w, one ^ w)
    check(all(scalar(u) == bit(u, 0) and cubic(u) == 0 for u in old), "valid parity history")
    check(degree(8, scalar) == 4, "scalar collision has exact degree four")
    check(degree(9, mixed) == 4 and mixed(0) == 0 and mixed(one | 256) == 1, "mixed quartic pins")
    low_solutions, scalar_solutions = [], []
    for x in range(256):
        bform = bit(x, 2) & bit(x, 3)
        check(cubic(x) ^ cubic(x ^ 2) == bform, "derivative exactly B")
        check(cubic(x) ^ cubic(x ^ one) == lower(x)[1] ^ bit(x, 0), "hidden singleton")
        if not bit(x, 0):
            if all(lower(u ^ x) == lower(u ^ one) for u in old):
                low_solutions.append(x)
            if all(scalar(u ^ x) == scalar(u ^ one) for u in old):
                scalar_solutions.append(x)
    check(bool(low_solutions) and not scalar_solutions, "rooted scalar parity fails")

    # Exhaust all possible ternary C tables; (2) determines Q on that minor.
    symmetric = {table(3, lambda x: bit(layers, weight(x))) for layers in range(16)}
    for s in range(3):
        for ctab in range(256):
            qtab = table(3, lambda x: bit(x, s) ^ bit(ctab, x) ^ bit(ctab, 7 ^ x))
            check(ctab not in symmetric or qtab not in symmetric, "no simultaneous symmetry")
    for r in (3, 5, 7):
        for y in range(1 << r):
            last = bit(y, r - 1)
            bvalue = sum((bit(y, i) ^ last) ** 2 for i in range(r - 1)) & 1
            check(last ^ bvalue == dot(y, (1 << r) - 1), "low quadratic parity minor")

    nonsingular = sum(rank(rows) == 3 for rows in product(range(8), repeat=3))
    check(512 - 2 * nonsingular == 176, "one triple has phase mean 11/32")
    quadratic_masks = (1, 2, 4, 3, 5, 6)
    walsh = []
    for coeff in range(64):
        phase = table(3, lambda x: int(x == 7) ^ (
            sum(bit(coeff, i) * int(x & m == m) for i, m in enumerate(quadratic_masks)) & 1))
        walsh.append(abs(8 - 2 * weight(phase)))
    check(max(walsh) == 6, "single triple vs every quadratic")
    return {"invertible_binary_matrices": nonsingular, "binary_matrices": 512,
            "lower_extensions": len(low_solutions), "scalar_extensions": len(scalar_solutions)}


def test_gate_and_repair():
    # One identification across two triples; collapsing the gate onto one
    # of their variables costs one more. Three independent triples survive.
    triples = [(1 + 3*i, 2 + 3*i, 3 + 3*i) for i in range(5)]
    labels = list(range(16))
    labels[4] = labels[1] = labels[0] = 1
    figures = [tuple(labels[k] for k in triple) for triple in triples]
    untouched = [triple for triple in figures if min(triple) >= 7]
    check(len(untouched) == 3, "independent triples after repair")
    for live in range(1 << 9):
        x = (live << 7) | 2
        actual = bit(x, labels[0]) & (sum(prod(bit(x, j) for j in tri) for tri in figures) & 1)
        wanted = sum(int(live & (7 << i) == 7 << i) for i in (0, 3, 6)) & 1
        check(actual == wanted, "affine slice retains the independent triples")
    for d in (4, 5):
        nslots = 2*d + 3
        for gate in (0, nslots - 1):
            block = set(range(d + 1)) if gate == 0 else set(range(d + 1, nslots))
            for size in range(1, d + 1):
                for monomial in combinations(range(nslots), size):
                    if gate in monomial:
                        check(bool(block.difference(monomial)), "a block move can remove the gate")


def test_repeated_index_tensor():
    # Any symmetric three-tensor supported on repetitions is specified by
    # M_ij = E(i,i,j), including its diagonal.
    n = 3
    for mask in range(1 << (n*n)):
        def m(i, j):
            return bit(mask, n*i + j)

        for i, j, k in product(range(n), repeat=3):
            value = m(i, k) if i == j else m(j, i) if j == k else m(k, j) if k == i else 0
            rebuilt = ((int(i == j) & m(i, k)) ^ (int(j == k) & m(j, i)) ^
                       (int(k == i) & m(k, j)))
            check(rebuilt == value, "diagonal tensor decomposition")

    # An unsymmetric extension S gets three cyclic translates; their sum is
    # symmetric and preserves the off-diagonal entries in characteristic two.
    def extension(i, j, k):
        if len({i, j, k}) == 3:
            return 1
        return (i + 2*j + j*k) & 1

    def cyclic(i, j, k):
        return extension(i, j, k) ^ extension(j, k, i) ^ extension(k, i, j)

    def error(i, j, k):
        return cyclic(i, j, k) ^ int(len({i, j, k}) == 3)

    for i, j, k in product(range(n), repeat=3):
        check(cyclic(i, j, k) == cyclic(j, i, k), "cyclic completion is symmetric")
    for x, z in product(range(1 << n), repeat=2):
        diagonal = sum(error(i, j, k)*bit(x, i)*bit(x, j)*bit(z, k)
                       for i, j, k in product(range(n), repeat=3)) & 1
        matrix = sum(error(i, i, j)*bit(x, i)*bit(z, j) for i, j in product(range(n), repeat=2))
        check(diagonal == matrix & 1, "E(x,x,z) is the associated bilinear form")


def test_minor_table_lifting():
    # Four target slots. One source cubic contains a separate product of three
    # fresh pair differences for each of the seven nonconstant monomials on
    # the three independent target differences. Keep the same low table B.
    p, default = 4, 3
    monomials = [s for k in range(1, 4) for s in combinations(range(3), k)]
    observed = set()
    for mask in range(1 << len(monomials)):
        pairs = []
        for index, support in enumerate(monomials):
            labels = support + (support[-1],) * (3 - len(support))
            pairs.append(tuple((j if bit(mask, index) else default, default) for j in labels))
        values = []
        for y in range(1 << p):
            d = [bit(y, i) ^ bit(y, default) for i in range(3)]
            low = d[0] & d[1]
            before = bit(y, default) & low
            after = before ^ (sum(prod(bit(y, a) ^ bit(y, b) for a, b in triple)
                                  for triple in pairs) & 1)
            specified = sum(bit(mask, index) * prod(d[i] for i in support)
                            for index, support in enumerate(monomials)) & 1
            check(after ^ before == specified, "one literal coordinate map realizes the change")
            values.append(after ^ before)
        check(values[0] == 0 and all(v == values[15 ^ i] for i, v in enumerate(values)),
              "pin and complement compatibility")
        observed.add(tuple(values))
    check(len(observed) == 128, "all invariant normalized cubic changes in four slots")

    # With one bit in each of three disjoint switch groups the mixed derivative
    # is the coefficient of the full switch monomial. Include a lower table
    # and two cubic tables in the character; lower terms must cancel.
    for labels in combinations_with_replacement(range(3), 3):
        for chi, psi in ((1, 13), (0x3861, 0x9213), (0x9006, 0), (0xFFFF, 0x8)):
            def phase(switch):
                value = 0
                for y in range(16):
                    z = bit(y, default)
                    u = [z ^ ((z ^ bit(y, lab)) & bit(switch, i)) for i, lab in enumerate(labels)]
                    value ^= bit(chi, y) & (prod(u) ^ u[0])
                    value ^= bit(psi, y) & (prod(u) ^ (u[1] & u[2]))
                return value

            mixed = sum(phase(s) for s in range(8)) & 1
            expected = sum(bit(chi ^ psi, y) * prod(bit(y, lab) ^ bit(y, default)
                                                    for lab in labels) for y in range(16)) & 1
            check(mixed == expected, "character on disjoint switches")

    def g(y):
        size = weight(y)
        return (size + comb(size, 2)) & 1

    def lifted(y):
        return (weight(y) & 1) & g(y)

    for y in range(8):
        check(g(y) == g(7 ^ y) and lifted(y) ^ lifted(7 ^ y) == g(y),
              "symmetric lift with prescribed quadratic derivative")
    return {"distinct_changes": len(observed)}


def test_common_factor_substitution():
    # z is an odd linear coordinate, all others are independent even linears
    # in this basis. Thus o has coordinate vector 1. A zeros b while fixing o.
    one = 1

    def a_map(x):
        return x & ~4

    def readings(x):
        z, a, b, h, u, v, w = (bit(x, i) for i in range(7))
        ref_q, new_q = a & b, b & h
        ref_c = (z & ref_q) ^ (u & v & w)
        extra_c = (z & (ref_q ^ new_q)) ^ (a & b & h)
        return ref_q, new_q, ref_c, extra_c

    def substitute(x):
        q, _, c, _ = readings(x)
        qa, ya, _, za = readings(a_map(x))
        return q, ya, c, za ^ (bit(x, 0) & (q ^ qa))

    saw_correction = False
    for x in range(128):
        q, y, c, z = substitute(x)
        saw_correction |= z != readings(a_map(x))[3]
        check(z ^ substitute(x ^ one)[3] == q ^ y, "private cubic derivative after substitution")
        check(c ^ substitute(x ^ one)[2] == q, "fixed reference derivative")
        if a_map(x) == x:
            check(substitute(x) == readings(x), "pointwise rank-witness preservation")
        target = readings(x)[0] ^ (bit(x, 0) & readings(x)[2])
        check((q ^ y) ^ y ^ (bit(x, 0) & ((c ^ z) ^ z)) == target,
              "second decoder gives fixed reference operation")
    check(saw_correction, "cubic correction is genuinely nonzero")


def test_rank_witness_and_linear_changes():
    # The map replaces coordinate 1 by eta(x). The witness subspace for q
    # has basis e0, e2+e3. Both the original and changed spaces annihilate it.
    n, one = 9, 511
    odd_core, moving, even_core = 1, 2, 12
    dense = sum(1 << j for j in range(4, 9))
    witness = (1, 12)

    def q(x):
        return bit(x, 0) & bit(x, 2)

    for core, eta in ((odd_core, odd_core), (even_core, dense)):
        def a_map(x):
            return (x & ~moving) | (dot(eta, x) << 1)

        # For the odd-core case use a witness annihilating the odd core too.
        directions = (4, 8) if core == odd_core else witness

        def probe(x):
            return bit(x, 2) & bit(x, 3) if core == odd_core else q(x)

        check(a_map(one) == one and all(a_map(x) == x for x in directions), "fixed rank witnesses")
        check(all(dot(core, x) == dot(moving, x) == 0 for x in directions), "witness in old kernel")
        check(all(dot(core, x) == dot(eta, x) == 0 for x in directions), "witness in new kernel")
        check(polar_rank(probe, directions) == polar_rank(lambda x: probe(a_map(x)), directions) == 2,
              "actual restricted rank is preserved")
        for x in range(1 << n):
            check(dot(core, a_map(x)) == dot(core, x) and dot(moving, a_map(x)) == dot(eta, x),
                  "prescribed dual map")
        if core == odd_core:
            check(rank((core, eta)) < rank((core, moving)), "collapse onto odd intersection")
        else:
            check(min(weight(w) for w in (eta, eta ^ core)) == 5,
                  "all odd covectors far from even intersection")


def test_coordinate_transport():
    # All three-slot arrows, including non-surjections. Pick the short odd
    # source mark and a separate target pin witness for each possible image.
    for pi in product(range(3), repeat=3):
        def lift(x):
            return sum(bit(x, pi[i]) << i for i in range(3))

        for w1, w2 in combinations(range(1, 8), 2):
            span = {0, w1, w2, w1 ^ w2}
            odd = [w for w in span if dot(w, 7)]
            if not odd:
                continue
            alpha = min(odd, key=weight)
            pushed = {sum(dot(w, lift(1 << j)) << j for j in range(3)) for w in span}
            candidates = [x for x in range(8) if all(dot(w, x ^ 7) == 0 for w in pushed)]
            v = min(candidates, key=weight)
            check(weight(v) <= rank(pushed) and dot(alpha, lift(v)) == 1,
                  "odd mark meets transported target vector")
            check(any(bit(alpha, i) and bit(v, pi[i]) for i in range(3)), "actual list overlap")

    for r in (3, 5, 7, 9):
        copies = 1 if r % 4 == 1 else 3
        for u, cross in product(range(8), repeat=2):
            def reading(i):
                return (u if i & 1 else 0) ^ (cross if comb(i, 2) & 1 else 0)

            for i in range(r + 1):
                check(reading(copies*i) == u ^ reading(copies*(r - i)),
                      "quadratic Ramsey reflection at the slack bucket")


def test_quartic_probe_obstruction():
    def e4(weight):
        return bit(weight, 2)

    for n in (7, 15, 23):
        check(all(e4(w) ^ e4(n - w) == 1 for w in range(n + 1)), "e4 complement derivative")
    for buckets in product(range(4), repeat=4):
        coeff = sum(e4(sum(k for i, k in enumerate(buckets) if bit(y, i))) for y in range(16)) & 1
        check(coeff == prod(buckets) & 1, "quartic coefficient of an actual minor")
    for i, j, k, l in product(range(5), repeat=4):
        pfaff = (int(i != j and k != l) ^ int(i != k and j != l) ^ int(i != l and j != k))
        check(pfaff == int(len({i, j, k, l}) == 4), "three-pairing fourth derivative")

    def target(y):
        b = bit(y, 8)
        return b ^ prod(bit(y, i) ^ b for i in range(4)) ^ prod(bit(y, i) ^ b for i in range(4, 8))

    terms = coefficients(9, target)
    check(15 in terms and 240 in terms and 51 not in terms, "forbidden mixed quadruple")
    check(all(target(x) ^ target(511 ^ x) == 1 for x in range(512)), "prescribed complement data")
    # Bucket coefficients only depend on the nine size parities, so this
    # exhausts the obstruction for all source arities at once.
    for sizes in range(512):
        check(any((quad in terms) != (sizes & quad == quad) for quad in (15, 240, 51)),
              "no bucket parity pattern realizes the prescribed table")


def test_symmetric_quartic_target():
    full = (1 << 9) - 1

    def target(word):
        w = weight(word)
        return (w + comb(w, 3) + comb(w, 4)) % 2

    terms = coefficients(9, target)
    four_sets = [sum(1 << i for i in indices) for indices in combinations(range(9), 4)]
    for word in range(full + 1):
        check(target(word) ^ target(full ^ word) == 1, "symmetric target complement")
    for odd in range(full + 1):
        matches = all((odd & mask == mask) == (mask in terms) for mask in four_sets)
        check(matches == (odd == full), "quartic coefficients force nine odd buckets")
    candidates = [i for i in range(1, 8, 2) if bit(i, 2) == target(1)]
    check(candidates == [5, 7], "singleton values restrict each bucket")
    survivors = []
    for row in product(candidates, repeat=9):
        if all(bit(a+b, 2) == target(3) for a, b in combinations(row, 2)):
            survivors.append(row)
            check(sum(row) % 8 != 7, "pair-compatible buckets violate total")
    check(survivors == [(5,) * 9], "unique pair-compatible multiset")
    return {"parity_patterns": full + 1, "four_sets": len(four_sets),
            "singleton_compatible_vectors": len(candidates)**9, "pair_survivors": len(survivors)}


def phi(s):
    return bit(s, 1) ^ (bit(s, 0) & bit(s, 2))


def psi(s):
    return bit(s, 0) & (bit(s, 1) ^ bit(s, 2))


def test_five_slot_clock():
    def signature(s):
        return 2 * phi(s) + phi(7-s)

    check([phi(s) for s in range(8)] == [0, 0, 1, 1, 0, 1, 1, 0], "quintic residues")
    surviving = {}
    candidates = 0
    for gate in range(8):
        a, b = [s for s in range(8) if signature(s) == signature(gate) ^ 3]
        for copies in range(5):
            candidates += 1
            weights = [gate] + [a] * (4-copies) + [b] * copies
            for size in range(6):
                readings = {signature(sum(weights[i] for i in subset)) ^ (3 * (0 in subset))
                            for subset in combinations(range(5), size)}
                if len(readings) > 1:
                    break
            else:
                surviving[gate] = surviving.get(gate, []) + [weights[1:]]
    check(surviving == {2: [[0]*4], 5: [[0]*4], 6: [[4]*4]}, "five-slot table")
    outside = {}
    for gate, a, expected in ((2, 0, {0, 1, 4, 5}), (5, 0, {0, 1, 2}), (6, 4, {0, 1, 4, 5})):
        allowed = {t for t in range(8) if all(signature(t+j*a+gate) ^ signature(t+j*a+a) == 3
                                              for j in range(4))}
        check(allowed == expected, "outside residue set")
        outside[gate] = sorted(allowed)
        # Five positions of the second block can be chosen arbitrarily.
        outside_fives = []
        for row in combinations_with_replacement(sorted(allowed), 5):
            for size in range(6):
                sums = {sum(subset) % 8 for subset in combinations(row, size)}
                if not sums <= allowed or len({signature(s) for s in sums}) != 1:
                    break
            else:
                outside_fives.append(row)
        expected_fives = [(0,)*5] if gate == 5 else [(0,)*5, (4,)*5]
        check(outside_fives == expected_fives, "outside five-position multisets")
    for weights, layers in (((1, 6), (0, 1, 1)), ((0, 2, 5), (0, 1, 0, 1)),
                            ((2, 7, 7, 7), (0, 0, 1, 1, 1))):
        for word in product(range(2), repeat=len(weights)):
            check(word[0] ^ phi(sum(a*x for a, x in zip(weights, word))) == layers[sum(word)],
                  "smaller width layers")
    for u, a, b in product(range(2), repeat=3):
        check(u ^ phi(2*u+a+4*b) == a*b, "AND minor including its dummy")
    return {"candidate_multisets": candidates, "surviving_companions": surviving,
            "outside_residues": outside}


def test_three_slot_clock():
    def signature(s):
        return 2 * psi(s) + psi(4-s)

    check([psi(i) for i in range(8)] == [0, 0, 0, 1, 0, 1, 0, 0], "ternary clock residues")
    check([signature(i) for i in range(8)] == [0, 1, 0, 2, 0, 2, 0, 1], "ternary signatures")
    candidates = 0
    for h, a, b in product(range(8), repeat=3):
        if signature(a) == signature(b) == (signature(h) ^ 3):
            candidates += 1
            check(signature(a+b) != (signature(h+a) ^ 3), "interchangeable triple excluded")
    for x, y, u in product(range(2), repeat=3):
        check(x ^ psi(x+3*y) == (x | y), "OR minor")
        check(u ^ phi(2*u+x+4*y) == x*y, "AND and OR clocks on common rows")
    # Equal residues off the gate are interchangeable in every outside context.
    types = [(0, s) for s in range(8)] + [(1, 0)]
    for residue, outside, gate, x, y in product(range(8), range(8), range(2), range(2), range(2)):
        left = gate ^ psi(outside + residue*x + residue*y)
        right = gate ^ psi(outside + residue*y + residue*x)
        check(left == right, "equal ordinary types are interchangeable")
    check(len(set(types)) == 9, "eight ordinary classes and at most one gate class")
    # A realizable residue vector attains all nine classes. Dynamic programming
    # on outside inputs tests each transposition on every possible outside sum.
    labels = [(1, 4)] + [(0, s) for s in range(8)] * 2
    check(sum(s for _, s in labels) % 8 == 4, "realizable seventeen-position minor")
    for i, j in combinations(range(len(labels)), 2):
        contexts = {(0, 0)}
        for k, (flag, s) in enumerate(labels):
            if k not in (i, j):
                contexts |= {(b ^ flag, (t+s) % 8) for b, t in contexts}
        gi, si = labels[i]
        gj, sj = labels[j]
        exchangeable = all((b ^ gi ^ psi(t+si)) == (b ^ gj ^ psi(t+sj))
                           for b, t in contexts)
        check(exchangeable == (labels[i] == labels[j]), "nine actual interchangeability classes")
    return {"gate_triples": 8**3, "singleton_compatible_triples": candidates,
            "fully_interchangeable_gate_triples": 0, "class_upper_bound": len(types), "attained_classes": len(set(labels)),
            "gate_class_upper_bound": 2, "one_arrow_list_bound": 2*len(types)}


def test_integer_carry():
    pairs = list(combinations(range(5), 2))
    wedges = [(19, 22), (27, 13), (19, 22)]
    terms = [sum(bit(u, i)*bit(v, j) + bit(v, i)*bit(u, j) for u, v in wedges)
             for i, j in pairs]
    coeff = [(t % 2) + 2*((i+2*j) % 2) for t, (i, j) in zip(terms, pairs)]
    check(max(terms) > 1, "overlap between symplectic pairs")
    for x in range(32):
        on = [bit(x, i)*bit(x, j) for i, j in pairs]
        lifted = sum(weight(x & u)*weight(x & v) - weight(x & u & v) for u, v in wedges)
        check(lifted == sum(t*b for t, b in zip(terms, on)), "integer overlap subtraction")
        error = sum(((c-t)//2)*b for c, t, b in zip(coeff, terms, on))
        check((-2*sum(c*b for c, b in zip(coeff, on)) + 2*lifted - 4*error) % 8 == 0,
              "mod-eight coefficient carries")
    for u, v, x in product(range(16), repeat=3):
        lhs = weight(x & u)*weight(x & v) - weight(x & u & v)
        rhs = sum((bit(u,i)*bit(v,j) + bit(v,i)*bit(u,j))*bit(x,i)*bit(x,j)
                  for i, j in combinations(range(4), 2))
        check(lhs == rhs, "all four-position integer carry identities")


def test_mixed_cubic_clock():
    for r, a, b in product((3, 5, 7), range(2), range(2)):
        choices = 0
        for e in range(1, 8, 2):
            if (r*e-7) % 4:
                continue
            single = (e*a + comb(e, 2)*b) % 2
            extra = single ^ (comb(r-1, 2)*b % 2)
            if (7-r*e)//4 % 2 != extra:
                continue
            choices += 1
            for word in product(range(2), repeat=r):
                w, last = sum(word), word[-1]
                total = e*w + (7-r*e)*last
                check(phi(total) ^ phi(e*w) == (extra & (w % 2) & last), "mixed cubic carry bit")
                def error(size, final):
                    return final ^ (extra*(size % 2)*final)
                delta = error(w, last) ^ error(r-w, 1-last)
                check(delta ^ (extra*last) == 1 ^ (extra*((w+1) % 2)), "mixed complement difference")
        check(choices == 1, "one compatible odd bucket size")


def test_anchors():
    def rotate(x):
        return ((x << 1) & 7) | (x >> 2)
    for delta in range(8):
        diff = []
        for x in range(8):
            orbit = (x, rotate(x), rotate(rotate(x)))
            diff.append(3*orbit.count(delta) - int(x == delta))
        check(sum((-1)**(3-weight(x))*diff[x] for x in range(8)) % 4 == 0,
              "cyclic ternary average cancels the cubic coefficient")
    for r in (5, 7):
        for first in product(range(2), repeat=(r+1)//2):
            t = first + tuple(1-i for i in reversed(first))
            check(all(any((a+b*j) % 4 != t[j+1] for j in range(r-1))
                      for a, b in product(range(4), repeat=2)), "odd symmetric anchor obstruction")
        for triple in combinations(range(r), 3):
            coeff = sum((-1)**(3-k)*(k % 2)*(0 in subset)
                        for k in range(4) for subset in combinations(triple, k))
            check(coeff % 4 == 2*(0 in triple), "anchor triple coefficients")
    results = {}
    for m, n in ((3, 4), (4, 2), (4, 5), (5, 4), (5, 6), (6, 5)):
        compatible = 0
        for c, d, e in product(range(4), repeat=3):
            def val(j, h):
                return (c + d*(j-1) + e*h) % 4
            if all(val(j, h) < 2 and val(j, h) + val(m-j, n-h) == 1
                   for j in range(1, m) for h in range(n+1)):
                compatible += 1
        results["%d,%d" % (m, n)] = compatible
        check(bool(compatible) == (m == 3), "two-block compatible affine grids")
    def complete(x):
        return x ^ (255 if weight(x) % 2 else 0)
    check(len({complete(x) for x in range(256)}) == 256, "full alternating rank in even dimension")
    check(complete(3) & 12 == 0, "disjoint even vectors")
    for u, gate, y in product(range(2), range(2), range(256)):
        matching = sum(bit(y, 2*i)*bit(y, 2*i+1) for i in range(4))
        check(bit(matching, 1) ^ bit(matching + 2*gate, 1) == gate, "hidden gate in two readings")
        check(bit(matching + u*gate, 1) ^ (u*gate*bit(matching, 0)) == bit(matching, 1),
              "anchor-independent quartic correction")
        check((gate ^ ((1-gate)*bit(matching + u*gate, 1))) ==
              (gate ^ ((1-gate)*bit(matching, 1))), "anchor-independent gated scalar")
    return {"compatible_affine_grids": results}


def test_twenty_block_projection():
    base = [j for j in range(5) for _ in range(4)]
    base += [j for j in range(5) for _ in range(3)] + list(range(5, 11))
    def allocate(a, b):
        slots = base.copy()
        for block in (range(20), range(20, 41)):
            used = {index for index in (a, b) if index in block}
            spares = [index for index in block if slots[index] == 0 and index not in used]
            for index in sorted(used):
                if slots[index] != 0:
                    other = spares.pop()
                    slots[index], slots[other] = slots[other], slots[index]
        return slots
    for a, b in product(range(41), repeat=2):
        slots = allocate(a, b)
        check(slots[a] == slots[b] == 0, "gate images coincide")
        check(sorted(slots[:20]) == base[:20] and sorted(slots[20:]) == base[20:],
              "two original block multiplicities")
    # Representatives of distinct placements up to permutations of the old blocks.
    # Evaluate an actual B with N=23 and four terms in every perturbing sum.
    representatives = [(19, 19), (40, 40), (18, 19), (39, 40), (19, 40), (40, 19)]
    for a, b in representatives:
        slots = allocate(a, b)
        for word in range(1 << 11):
            old = [bit(word, j) for j in slots]
            i, j = weight(word & 31), weight(word >> 5)
            check((sum(old[:20]), sum(old[20:])) == (4*i, 3*i+j), "projected block weights")
            # Source readings use overlapping old positions after this first minor.
            base_value = old[40] ^ phi(sum(old[(7*h+3) % 41] for h in range(23)))
            edge_sum = sum(old[2*h]*old[2*h+1] for h in range(4))
            cubic = sum(prod(old[3*h+s+8] for s in range(3)) for h in range(4)) % 2
            quartic = sum(prod(old[4*h+s+20] for s in range(4)) for h in range(4)) % 2
            mixed = base_value ^ ((old[a] ^ old[b]) & (bit(edge_sum, 1) ^ cubic ^ quartic))
            check(mixed == base_value, "mixed quintic projects to the pure clock")
    return {"ordered_gate_placements": 41**2, "placement_representatives": len(representatives),
            "new_words_per_representative": 1 << 11}


def test_quartic_single_arrow():
    def quartic(z, u, v):
        x, y, q, r = bit(u, 0), bit(v, 0), bit(u, 1), bit(v, 1)
        return x ^ (x*y) ^ (q*r) ^ (z*(1 ^ q ^ x*q))
    for n in (8, 16, 24):
        for singleton in range(n):
            for live, dummy in product(range(2), repeat=2):
                u = sum(live if j == singleton else dummy for j in range(n))
                check(quartic(dummy, u, n*dummy) == live, "unmarked singleton gives projection")
    return {"population_sizes": [8, 16, 24]}


TESTS = (test_minimum_spaces, test_cubic_collisions, test_gate_and_repair,
         test_repeated_index_tensor, test_minor_table_lifting, test_common_factor_substitution,
         test_rank_witness_and_linear_changes, test_coordinate_transport,
         test_quartic_probe_obstruction, test_symmetric_quartic_target, test_five_slot_clock,
         test_three_slot_clock, test_integer_carry, test_mixed_cubic_clock, test_anchors,
         test_twenty_block_projection, test_quartic_single_arrow)


def main():
    default = Path(__file__).resolve().with_name("verification_summary.json")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", type=Path, default=default, help="destination for the JSON report")
    output = parser.parse_args().json_out
    groups = {}
    for test in TESTS:
        counts.clear()
        details = test() or {}
        groups[test.__name__[5:]] = {"passed": True, "checks": sum(counts.values()),
                                     "predicates": dict(counts), "results": details}
    digest = hashlib.sha256(json.dumps(groups, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    total = sum(group["checks"] for group in groups.values())
    report = {"schema_version": 1, "all_passed": True, "groups": groups, "group_count": len(groups),
              "total_checks": total, "results_sha256": digest,
              "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    data = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("utf-8")
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = NamedTemporaryFile(dir=str(output.parent), delete=False)
    temporary_path = Path(temporary.name)
    try:
        with temporary:
            temporary.write(data)
        temporary_path.replace(output)
    finally:
        temporary_path.unlink(missing_ok=True)
    print("%d groups, %d predicates passed. Results SHA-256 %s" % (len(groups), total, digest))


if __name__ == "__main__":
    main()
