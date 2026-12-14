"""Check the signed scalar grid independently of the circuit search budget."""

from fractions import Fraction as F
from math import ceil

from . import check
from .compiler import values


def resolution(spec):
    """Enclose the best worst-case error over all signed tables on the requested grid."""
    if isinstance(spec, dict) and type(spec.get("bits")) is int and spec["bits"] > 10:
        raise ValueError("resolution supports 3–10 bits. Check wider bundles with --error-only")
    inputs = check.specification(spec)
    targets = values(spec)
    check.need(targets.keys() == set(inputs), "incomplete scalar proposals")
    bits = spec["bits"]
    scale = 1 << (bits - 2)
    tolerance = check.frac(spec["tolerance"])
    table = [0] * (1 << bits)
    report = dict(
        format="qforge/resolution/1",
        scope="Signed scalar increments only. Circuit, workspace and costs are unchecked.",
        spec_sha256=check.digest(spec),
        function=spec["function"],
        bits=bits,
        scale=scale,
        valid_inputs=len(targets),
        tolerance=spec["tolerance"],
        status="unresolved",
        lower=None,
        upper=None,
        checked_tolerance=None,
        next_step="The enclosure is inconclusive. Keep the original request for the full checker.",
    )
    lower, upper = F(-1), F(0)
    for u in inputs:
        x = F(u, scale)
        # The host math library proposes a center. Only the independent
        # rational checker can establish a target enclosure.
        center = F(targets[u]) / scale
        radius = F(0) if check.contains(spec, x, center, F(0)) else F(1, 2**32)
        if radius and not check.contains(spec, x, center, radius):
            return dict(report, witness={"input": str(x), "signed_input": u})

        # Distance to the finite signed grid is 1-Lipschitz. The nearest
        # word to the center gives a candidate, even beyond the two rails.
        word = min(2 * scale - 1, max(-2 * scale, round(center * scale)))
        table[u % len(table)] = word % len(table)
        distance = abs(center - F(word, scale))
        gap = max(F(0), distance - radius)
        if gap > lower:
            lower = gap
            report["witness"] = dict(
                input=str(x), signed_input=u, center=str(center), radius=str(radius),
                nearest_signed_word=word, increment=str(F(word, scale)),
            )
        upper = max(upper, distance + radius)

    report.update(lower=str(lower), upper=str(upper))
    if lower > tolerance:
        report.update(
            status="blocked",
            next_step="No signed table meets this tolerance. Reconsider the width or tolerance.",
        )
    else:
        try:
            check.numerical(spec, table, spec["tolerance"])
        except check.Rejected:
            # A failed proof at the rounding boundary is not an obstruction.
            pass
        else:
            return dict(
                report,
                status="fits",
                upper=str(min(upper, tolerance)),
                checked_tolerance=spec["tolerance"],
                next_step="The scalar grid fits. Compile and check the circuit separately.",
            )

    if upper <= 2:
        # Supply a short, outward-rounded candidate for a separate request.
        candidate = str(F(ceil(upper * 10**9), 10**9))
        try:
            check.numerical(dict(spec, tolerance=candidate), table, candidate)
        except check.Rejected:
            pass
        else:
            report["checked_tolerance"] = candidate
    return report
