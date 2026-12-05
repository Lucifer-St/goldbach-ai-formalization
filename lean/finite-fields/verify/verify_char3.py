"""Exhaustive, standard-library check of the characteristic-three identity.

Run with Python 3: python verify_char3.py
Field elements are encoded by the base-three digits of their coefficients,
constant coefficient first. No proof data or expected counts are imported.
"""

from itertools import product


class Field:
    def __init__(self, modulus):
        # modulus contains the lower coefficients of a monic polynomial.
        self.degree = len(modulus)
        self.q = 3 ** self.degree
        self.elements = range(self.q)
        digits = [tuple((x // 3**i) % 3 for i in range(self.degree))
                  for x in self.elements]

        def encode(coefficients):
            return sum((c % 3) * 3**i for i, c in enumerate(coefficients))

        def multiply(left, right):
            coefficients = [0] * (2 * self.degree - 1)
            for i, a in enumerate(left):
                for j, b in enumerate(right):
                    coefficients[i + j] += a * b
            for i in reversed(range(self.degree, len(coefficients))):
                for j, c in enumerate(modulus):
                    coefficients[i - self.degree + j] -= coefficients[i] * c
            return encode(coefficients[:self.degree])

        self.add = [[encode(a+b for a, b in zip(x, y)) for y in digits] for x in digits]
        self.mul = [[multiply(x, y) for y in digits] for x in digits]
        self.neg = [encode(-a for a in x) for x in digits]
        self.inv = {u: self.mul[u].index(1) for u in range(1, self.q)}
        self.square = [self.mul[x][x] for x in self.elements]
        self.cube = [self.mul[x][self.square[x]] for x in self.elements]

    def trace_weight(self, x):
        total = 0
        for _ in range(self.degree):
            total = self.add[total][x]
            x = self.cube[x]
        if total not in (0, 1, 2):
            raise ArithmeticError("absolute trace outside the prime field")
        return 2 if total == 0 else -1


def check(field):
    elements = field.elements
    add, mul, neg = field.add, field.mul, field.neg
    sq, cube = field.square, field.cube
    # g has a root exactly when b = -(x^2 + ax) for some x.
    quadratics = []
    for a in elements:
        reducible = {neg[add[sq[x]][mul[a][x]]] for x in elements}
        quadratics.extend((a, b) for b in elements if b not in reducible)

    weights = [field.trace_weight(x) for x in elements]
    seen = set()
    j_values = set()
    for c, e in product(elements, repeat=2):
        d = add[sq[c]][neg[cube[e]]]
        seen.add((c, d))
        # H-g is cubic, hence reducible iff b = x^3+(c-a)x+d for some x.
        bad = [{add[add[cube[x]][mul[add[c][neg[a]]][x]]][d] for x in elements}
               for a in elements]
        count = sum(b not in bad[a] for a, b in quadratics)
        v = add[e][neg[c]]
        k = sum(weights[add[u][mul[v][inverse]]] for u, inverse in field.inv.items())
        j = sum(weights[y] for y in elements if sq[y] == v)
        j_values.add(j)
        rhs = 2 * (field.q - 1)**2 + k + field.q * j
        if 12 * count != rhs:
            raise ValueError(f"q={field.q} c={c} d={d} e={e} R={count} K={k} J={j}")
    if len(seen) != field.q**2:
        raise ValueError("incomplete (c,d) coverage")
    print(f"q={field.q}: {len(seen)} pairs, 0 mismatches, J={sorted(j_values)}")
    return len(seen)


if __name__ == "__main__":
    # T, T^2+1, T^3+2T+1, respectively.
    total = sum(check(Field(modulus)) for modulus in [(0,), (1, 0), (1, 2, 0)])
    print(f"Theorem 2: {total} pairs checked.")
