"""One exact budget test for the published fixed-width signed-zero estimate.

Usage:
    python endpoint_probe.py [path/to/goldbach-proofs-checkout]

Without an argument the pinned source of Task7beeddf299b6c1a134d9ee3f is
downloaded from the URL in public-sources.json. Either way its SHA-256 is
checked before use. Only the input lookup differs from the script that
produced endpoint-receipt.json; the arithmetic is unchanged.
"""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import urllib.request


HERE = Path(__file__).resolve().parent
HEIGHT_SCALE = 10**9
UNIT = 10**9
REL = "lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean"


def unpack(source, stem, bits, count):
    match = re.search(r"^def " + stem + r"TLit : ℕ := 0x([a-f0-9]+)$", source, re.M)
    assert match, stem
    packed = int(match[1], 16)
    mask = (1 << bits) - 1
    assert f"Nat.shiftRight {stem}TLit (Nat.mul {bits} k)) {mask}" in source
    return [(packed >> (bits * k)) & mask for k in range(count)]


def rational(value):
    return {"fraction": str(value), "decimal": float(value)}


def load_source(entry):
    if len(sys.argv) > 1:
        raw = (Path(sys.argv[1]) / REL).read_bytes()
    else:
        with urllib.request.urlopen(entry["url"]) as response:
            raw = response.read()
    return raw.replace(b"\r\n", b"\n")


def main():
    modules = json.loads((HERE / "public-sources.json").read_text(encoding="utf-8"))["modules"]
    entry = modules["Task7beeddf299b6c1a134d9ee3f"]
    raw = load_source(entry)
    assert sha256(raw).hexdigest() == entry["sha256"]
    source = raw.decode("utf-8")
    assert "nZ := 10142" in source and "((d.rad j : ℝ) + 1) / H" in source
    assert "def H : ℕ := 1000000000" in source
    centers = unpack(source, "ord", 44, 10142)
    radii = unpack(source, "rad", 24, 10142)
    lower_heights = [center - radius - 1 for center, radius in zip(centers, radii)]
    assert min(lower_heights) > 0

    # For each certified positive zero and its conjugate, allowing one copy
    # of each, the gain is at most 4/height, even at the best possible phase.
    gains = [(4 * HEIGHT_SCALE * UNIT + t - 1) // t for t in lower_heights]
    gain_cap = Fraction(sum(gains), UNIT)

    r, split = 1_100_000, 10_000
    x = r*r
    assert 10**12 < x <= 10**13 and r % 2 == 0
    # e > 2.718 from its positive Taylor series. Hence log(x) < 28.
    exp_one_lower = sum(Fraction(1, f) for f in (1, 1, 2, 6, 24, 120, 720, 5040))
    assert x < exp_one_lower**28
    # The sum over odd square bases is bounded by half the decreasing
    # integral from r-1. For higher powers split the bases at 10,000.
    square = Fraction(1, 4*(r-1))
    higher_small = Fraction(2*split, 3*x)
    higher_large = Fraction(1, 3*split**2)
    power_cap = 28*r*(square + higher_small + higher_large)
    fixed_cost = Fraction(2991, 100) + Fraction(r, 2_500_000)
    allowance = Fraction(2964, 10**9)*r
    favorable_integral = Fraction(525, 10_000)
    gap = fixed_cost - gain_cap - power_cap - favorable_integral - allowance
    assert gap > Fraction(253, 100)
    result = {
        "point": x, "sqrt": r, "strict_endpoint_is_composite": True,
        "normalization": "multiply prime-sum error by sqrt(x)*log(x)",
        "source_sha256": entry["sha256"], "distinct_positive_boxes": len(centers),
        "multiplicities_used": "one guaranteed occurrence per box and its conjugate",
        "range_of_fixed_method": "G6 fixed lambda 2500001, published coefficient 29.91",
        "fixed_cost_before_gain_optimistically_dropping_34": rational(fixed_cost),
        "phase_independent_gain_cap": rational(gain_cap),
        "all_prime_power_credit_cap": rational(power_cap),
        "favorable_absolute_integral_credit": rational(favorable_integral),
        "frozen_allowance": rational(allowance),
        "positive_excess_lower_bound": rational(gap),
    }
    (HERE / "endpoint-receipt.json").write_text(
        json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"{x=}  boxes={len(centers)}  guaranteed excess > 2.53 (normalized)")


if __name__ == "__main__":
    main()
